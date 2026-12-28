package main

import (
	"cmp"
	"container/heap"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"log"
	"math"
	"net/http"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

type Guardian struct {
	ID       string `json:"id"`
	Name     string `json:"name"`
	Phone    string `json:"phone"`
	Relation string `json:"relation"`
}

type User struct {
	Name      string     `json:"name"`
	Email     string     `json:"email"`
	Password  string     `json:"password"`
	Guardians []Guardian `json:"guardians"`
}

type Session struct {
	Email     string `json:"email"`
	ExpiresAt string `json:"expires_at"`
}

type SOSEvent struct {
	Email    string  `json:"email"`
	User     string  `json:"user"`
	Severity int     `json:"severity"`
	Lat      float64 `json:"lat"`
	Lng      float64 `json:"lng"`
	Time     string  `json:"time"`
}

type SafeZone struct {
	Name       string  `json:"name"`
	Type       string  `json:"type"`
	Lat        float64 `json:"lat"`
	Lng        float64 `json:"lng"`
	SafetyRank int     `json:"safety_rank"`
	DistanceKm float64 `json:"distance_km"`
}

type Database struct {
	Users    map[string]User    `json:"users"`
	Sessions map[string]Session `json:"sessions"`
	SOSLogs  []SOSEvent         `json:"sos_logs"`
}

const (
	pbkdf2Iterations = 100000
	pbkdf2KeyLen     = 32
	sessionTTL       = 30 * 24 * time.Hour
	maxSOSLogs       = 500
	maxGuardians     = 20
	maxBodyBytes     = 1 << 20
)

var (
	dbFile    = "sakhi_db.json"
	db        = Database{Users: map[string]User{}, Sessions: map[string]Session{}, SOSLogs: []SOSEvent{}}
	sosQueue  = &SOSHeap{}
	sosNotify = make(chan struct{}, 1)
	mu        sync.Mutex
)

func initDBPath() {
	if p := strings.TrimSpace(os.Getenv("DB_PATH")); p != "" {
		dbFile = p
	}
}

func newID() string {
	b := make([]byte, 8)
	if _, err := rand.Read(b); err != nil {
		return fmt.Sprintf("%d", time.Now().UnixNano())
	}
	return hex.EncodeToString(b)
}

func hashToken(token string) string {
	sum := sha256.Sum256([]byte(token))
	return hex.EncodeToString(sum[:])
}

func generateToken() (string, error) {
	b := make([]byte, 32)
	if _, err := rand.Read(b); err != nil {
		return "", err
	}
	return base64.RawURLEncoding.EncodeToString(b), nil
}

func pbkdf2SHA256(password, salt []byte, iter, keyLen int) []byte {
	hashLen := sha256.Size
	numBlocks := (keyLen + hashLen - 1) / hashLen
	dk := make([]byte, 0, numBlocks*hashLen)
	u := make([]byte, hashLen)
	t := make([]byte, hashLen)
	blockBuf := make([]byte, 4)

	for block := 1; block <= numBlocks; block++ {
		mac := hmac.New(sha256.New, password)
		mac.Write(salt)
		binary.BigEndian.PutUint32(blockBuf, uint32(block))
		mac.Write(blockBuf)
		first := mac.Sum(nil)
		copy(u, first)
		copy(t, first)

		for n := 2; n <= iter; n++ {
			mac.Reset()
			mac.Write(u)
			sum := mac.Sum(nil)
			copy(u, sum)
			for i := range t {
				t[i] ^= u[i]
			}
		}
		dk = append(dk, t...)
	}
	return dk[:keyLen]
}

func hashPassword(password string) (string, error) {
	salt := make([]byte, 16)
	if _, err := rand.Read(salt); err != nil {
		return "", err
	}
	key := pbkdf2SHA256([]byte(password), salt, pbkdf2Iterations, pbkdf2KeyLen)
	return fmt.Sprintf("pbkdf2$%d$%s$%s", pbkdf2Iterations, hex.EncodeToString(salt), hex.EncodeToString(key)), nil
}

func verifyPassword(password, stored string) (bool, bool) {
	if strings.HasPrefix(stored, "pbkdf2$") {
		parts := strings.Split(stored, "$")
		if len(parts) != 4 {
			return false, false
		}
		iter, err := strconv.Atoi(parts[1])
		if err != nil || iter <= 0 || iter > 1000000 {
			return false, false
		}
		salt, err := hex.DecodeString(parts[2])
		if err != nil || len(salt) == 0 {
			return false, false
		}
		expected, err := hex.DecodeString(parts[3])
		if err != nil || len(expected) == 0 {
			return false, false
		}
		actual := pbkdf2SHA256([]byte(password), salt, iter, len(expected))
		return subtle.ConstantTimeCompare(actual, expected) == 1, false
	}
	if stored == "" {
		return false, false
	}
	ok := subtle.ConstantTimeCompare([]byte(password), []byte(stored)) == 1
	return ok, ok
}

func loadDB() {
	data, err := os.ReadFile(dbFile)
	if err != nil {
		if !errors.Is(err, os.ErrNotExist) {
			log.Printf("db read warning: %v", err)
		}
	} else if err := json.Unmarshal(data, &db); err != nil {
		log.Printf("db unmarshal warning: %v", err)
	}
	if db.Users == nil {
		db.Users = map[string]User{}
	}
	if db.Sessions == nil {
		db.Sessions = map[string]Session{}
	}
	if db.SOSLogs == nil {
		db.SOSLogs = []SOSEvent{}
	}
	migrated := false
	for email, user := range db.Users {
		changed := false
		for i := range user.Guardians {
			if user.Guardians[i].ID == "" {
				user.Guardians[i].ID = newID()
				changed = true
			}
		}
		if changed {
			db.Users[email] = user
			migrated = true
		}
	}
	if migrated {
		saveDB()
	}
}

func saveDB() {
	data, err := json.MarshalIndent(db, "", "  ")
	if err != nil {
		log.Printf("db marshal error: %v", err)
		return
	}
	dir := filepath.Dir(dbFile)
	tmp, err := os.CreateTemp(dir, "sakhi_db_*.tmp")
	if err != nil {
		log.Printf("db temp create error: %v", err)
		return
	}
	tmpName := tmp.Name()
	if _, err := tmp.Write(data); err != nil {
		tmp.Close()
		os.Remove(tmpName)
		log.Printf("db write error: %v", err)
		return
	}
	if err := tmp.Close(); err != nil {
		os.Remove(tmpName)
		log.Printf("db close error: %v", err)
		return
	}
	if err := os.Rename(tmpName, dbFile); err != nil {
		os.Remove(tmpName)
		log.Printf("db rename error: %v", err)
	}
}

type SOSHeap []SOSEvent

func (h SOSHeap) Len() int           { return len(h) }
func (h SOSHeap) Less(i, j int) bool { return h[i].Severity > h[j].Severity }
func (h SOSHeap) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *SOSHeap) Push(x any)        { *h = append(*h, x.(SOSEvent)) }
func (h *SOSHeap) Pop() any {
	old := *h
	n := len(old)
	item := old[n-1]
	*h = old[:n-1]
	return item
}

func startSOSWorker() {
	go func() {
		for {
			mu.Lock()
			if sosQueue.Len() == 0 {
				mu.Unlock()
				<-sosNotify
				continue
			}
			event := heap.Pop(sosQueue).(SOSEvent)
			db.SOSLogs = append(db.SOSLogs, event)
			if len(db.SOSLogs) > maxSOSLogs {
				db.SOSLogs = db.SOSLogs[len(db.SOSLogs)-maxSOSLogs:]
			}
			saveDB()
			mu.Unlock()
			log.Printf("[SOS LOGGED] Priority=%d | Email=%s | User=%s | Loc=(%.4f, %.4f)",
				event.Severity, event.Email, event.User, event.Lat, event.Lng)
		}
	}()
}

func haversineKm(lat1, lng1, lat2, lng2 float64) float64 {
	const R = 6371.0
	dLat := (lat2 - lat1) * math.Pi / 180
	dLng := (lng2 - lng1) * math.Pi / 180
	a := math.Sin(dLat/2)*math.Sin(dLat/2) +
		math.Cos(lat1*math.Pi/180)*math.Cos(lat2*math.Pi/180)*
			math.Sin(dLng/2)*math.Sin(dLng/2)
	return math.Round(R*2*math.Atan2(math.Sqrt(a), math.Sqrt(1-a))*100) / 100
}

func parseCoord(raw string, min, max, fallback float64) float64 {
	if raw == "" {
		return fallback
	}
	v, err := strconv.ParseFloat(raw, 64)
	if err != nil || math.IsNaN(v) || math.IsInf(v, 0) || v < min || v > max {
		return fallback
	}
	return v
}

func normalizeEmail(raw string) string {
	return strings.ToLower(strings.TrimSpace(raw))
}

func isValidEmail(email string) bool {
	at := strings.IndexByte(email, '@')
	dot := strings.LastIndexByte(email, '.')
	return at > 0 && dot > at+1 && dot < len(email)-1 && !strings.ContainsAny(email, " \t\r\n")
}

func nonNilGuardians(g []Guardian) []Guardian {
	if g == nil {
		return []Guardian{}
	}
	return g
}

func writeJSON(w http.ResponseWriter, code int, data any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(code)
	json.NewEncoder(w).Encode(data)
}

func decodeJSON(w http.ResponseWriter, r *http.Request, dst any) bool {
	r.Body = http.MaxBytesReader(w, r.Body, maxBodyBytes)
	dec := json.NewDecoder(r.Body)
	if err := dec.Decode(dst); err != nil {
		writeJSON(w, http.StatusBadRequest, map[string]string{"error": "invalid request body"})
		return false
	}
	return true
}

func withCORS(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Access-Control-Allow-Origin", "*")
		w.Header().Set("Access-Control-Allow-Methods", "GET, POST, DELETE, OPTIONS")
		w.Header().Set("Access-Control-Allow-Headers", "Content-Type, Authorization")
		if r.Method == http.MethodOptions {
			w.WriteHeader(http.StatusNoContent)
			return
		}
		next.ServeHTTP(w, r)
	})
}

func authenticate(w http.ResponseWriter, r *http.Request) (string, string, bool) {
	fields := strings.Fields(r.Header.Get("Authorization"))
	if len(fields) != 2 || !strings.EqualFold(fields[0], "Bearer") {
		writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "missing or invalid authorization token"})
		return "", "", false
	}
	tokenHash := hashToken(fields[1])
	mu.Lock()
	sess, ok := db.Sessions[tokenHash]
	if !ok {
		mu.Unlock()
		writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "session expired or invalid"})
		return "", "", false
	}
	exp, err := time.Parse(time.RFC3339, sess.ExpiresAt)
	if err != nil || time.Now().UTC().After(exp) {
		delete(db.Sessions, tokenHash)
		saveDB()
		mu.Unlock()
		writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "session expired"})
		return "", "", false
	}
	mu.Unlock()
	return sess.Email, tokenHash, true
}

func main() {
	initDBPath()
	loadDB()
	heap.Init(sosQueue)
	startSOSWorker()

	mux := http.NewServeMux()

	mux.HandleFunc("GET /healthz", func(w http.ResponseWriter, r *http.Request) {
		writeJSON(w, http.StatusOK, map[string]string{"status": "ok"})
	})

	mux.HandleFunc("POST /v1/auth/register", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Name          string `json:"name"`
			Email         string `json:"email"`
			Password      string `json:"password"`
			GuardianName  string `json:"guardian_name"`
			GuardianPhone string `json:"guardian_phone"`
		}
		if !decodeJSON(w, r, &req) {
			return
		}
		email := normalizeEmail(req.Email)
		name := strings.TrimSpace(req.Name)
		if name == "" {
			name = "Sakhi"
		}
		if !isValidEmail(email) {
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "please enter a valid email address"})
			return
		}
		if len(req.Password) < 6 {
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "password must be at least 6 characters"})
			return
		}
		hashed, err := hashPassword(req.Password)
		if err != nil {
			writeJSON(w, http.StatusInternalServerError, map[string]string{"error": "could not secure password"})
			return
		}
		token, err := generateToken()
		if err != nil {
			writeJSON(w, http.StatusInternalServerError, map[string]string{"error": "could not create session"})
			return
		}

		guardians := []Guardian{}
		gPhone := strings.TrimSpace(req.GuardianPhone)
		if gPhone != "" {
			gName := strings.TrimSpace(req.GuardianName)
			if gName == "" {
				gName = "Primary Guardian"
			}
			guardians = append(guardians, Guardian{
				ID:       newID(),
				Name:     gName,
				Phone:    gPhone,
				Relation: "Primary Guardian",
			})
		}

		mu.Lock()
		if _, exists := db.Users[email]; exists {
			mu.Unlock()
			writeJSON(w, http.StatusConflict, map[string]string{"error": "account already exists, please log in"})
			return
		}
		user := User{
			Name:      name,
			Email:     email,
			Password:  hashed,
			Guardians: guardians,
		}
		db.Users[email] = user
		db.Sessions[hashToken(token)] = Session{
			Email:     email,
			ExpiresAt: time.Now().UTC().Add(sessionTTL).Format(time.RFC3339),
		}
		saveDB()
		mu.Unlock()

		writeJSON(w, http.StatusCreated, map[string]any{
			"status":    "authenticated",
			"token":     token,
			"user":      user.Email,
			"name":      user.Name,
			"guardians": nonNilGuardians(user.Guardians),
		})
	})

	mux.HandleFunc("POST /v1/auth/login", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Email    string `json:"email"`
			Password string `json:"password"`
		}
		if !decodeJSON(w, r, &req) {
			return
		}
		email := normalizeEmail(req.Email)
		if !isValidEmail(email) || req.Password == "" {
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "email and password are required"})
			return
		}

		mu.Lock()
		user, exists := db.Users[email]
		mu.Unlock()
		if !exists {
			writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "account not found, please sign up first"})
			return
		}
		ok, needsUpgrade := verifyPassword(req.Password, user.Password)
		if !ok {
			writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "invalid email or password"})
			return
		}
		token, err := generateToken()
		if err != nil {
			writeJSON(w, http.StatusInternalServerError, map[string]string{"error": "could not create session"})
			return
		}

		var upgradedHash string
		if needsUpgrade {
			if h, err := hashPassword(req.Password); err == nil {
				upgradedHash = h
			}
		}

		mu.Lock()
		u := db.Users[email]
		if upgradedHash != "" {
			u.Password = upgradedHash
			db.Users[email] = u
		}
		db.Sessions[hashToken(token)] = Session{
			Email:     email,
			ExpiresAt: time.Now().UTC().Add(sessionTTL).Format(time.RFC3339),
		}
		saveDB()
		mu.Unlock()

		writeJSON(w, http.StatusOK, map[string]any{
			"status":    "authenticated",
			"token":     token,
			"user":      u.Email,
			"name":      u.Name,
			"guardians": nonNilGuardians(u.Guardians),
		})
	})

	mux.HandleFunc("GET /v1/auth/me", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		mu.Lock()
		user, exists := db.Users[email]
		mu.Unlock()
		if !exists {
			writeJSON(w, http.StatusUnauthorized, map[string]string{"error": "account not found"})
			return
		}
		writeJSON(w, http.StatusOK, map[string]any{
			"user":      user.Email,
			"name":      user.Name,
			"guardians": nonNilGuardians(user.Guardians),
		})
	})

	mux.HandleFunc("POST /v1/auth/logout", func(w http.ResponseWriter, r *http.Request) {
		_, tokenHash, ok := authenticate(w, r)
		if !ok {
			return
		}
		mu.Lock()
		delete(db.Sessions, tokenHash)
		saveDB()
		mu.Unlock()
		writeJSON(w, http.StatusOK, map[string]string{"status": "logged_out"})
	})

	mux.HandleFunc("GET /v1/guardians", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		mu.Lock()
		user := db.Users[email]
		mu.Unlock()
		writeJSON(w, http.StatusOK, nonNilGuardians(user.Guardians))
	})

	mux.HandleFunc("POST /v1/guardians", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		var req struct {
			Name     string `json:"name"`
			Phone    string `json:"phone"`
			Relation string `json:"relation"`
		}
		if !decodeJSON(w, r, &req) {
			return
		}
		name := strings.TrimSpace(req.Name)
		phone := strings.TrimSpace(req.Phone)
		relation := strings.TrimSpace(req.Relation)
		if name == "" || phone == "" {
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "name and phone are required"})
			return
		}
		if relation == "" {
			relation = "Family"
		}

		mu.Lock()
		user := db.Users[email]
		if len(user.Guardians) >= maxGuardians {
			mu.Unlock()
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "maximum guardian limit reached"})
			return
		}
		user.Guardians = append(user.Guardians, Guardian{
			ID:       newID(),
			Name:     name,
			Phone:    phone,
			Relation: relation,
		})
		db.Users[email] = user
		saveDB()
		mu.Unlock()
		writeJSON(w, http.StatusCreated, nonNilGuardians(user.Guardians))
	})

	mux.HandleFunc("DELETE /v1/guardians/{id}", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		targetID := strings.TrimSpace(r.PathValue("id"))
		if targetID == "" {
			writeJSON(w, http.StatusBadRequest, map[string]string{"error": "guardian id is required"})
			return
		}
		mu.Lock()
		user := db.Users[email]
		filtered := make([]Guardian, 0, len(user.Guardians))
		found := false
		for _, g := range user.Guardians {
			if g.ID == targetID {
				found = true
				continue
			}
			filtered = append(filtered, g)
		}
		if !found {
			mu.Unlock()
			writeJSON(w, http.StatusNotFound, map[string]string{"error": "guardian not found"})
			return
		}
		user.Guardians = filtered
		db.Users[email] = user
		saveDB()
		mu.Unlock()
		writeJSON(w, http.StatusOK, nonNilGuardians(user.Guardians))
	})

	mux.HandleFunc("POST /v1/sos", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		var ev SOSEvent
		if !decodeJSON(w, r, &ev) {
			return
		}
		ev.Email = email
		ev.User = strings.TrimSpace(ev.User)
		if ev.User == "" {
			ev.User = email
		}
		ev.Time = time.Now().UTC().Format(time.RFC3339)
		if ev.Severity < 1 || ev.Severity > 3 {
			ev.Severity = 3
		}
		ev.Lat = parseCoord(fmt.Sprintf("%v", ev.Lat), -90, 90, 23.0225)
		ev.Lng = parseCoord(fmt.Sprintf("%v", ev.Lng), -180, 180, 72.5714)

		mu.Lock()
		heap.Push(sosQueue, ev)
		mu.Unlock()
		select {
		case sosNotify <- struct{}{}:
		default:
		}
		writeJSON(w, http.StatusAccepted, map[string]any{
			"status":  "queued_high_priority",
			"message": "SOS logged on server. Use Call 112, SMS, or WhatsApp to alert directly.",
		})
	})

	mux.HandleFunc("GET /v1/sos", func(w http.ResponseWriter, r *http.Request) {
		email, _, ok := authenticate(w, r)
		if !ok {
			return
		}
		mu.Lock()
		logs := []SOSEvent{}
		for i := len(db.SOSLogs) - 1; i >= 0 && len(logs) < 50; i-- {
			if db.SOSLogs[i].Email == email {
				logs = append(logs, db.SOSLogs[i])
			}
		}
		mu.Unlock()
		writeJSON(w, http.StatusOK, logs)
	})

	mux.HandleFunc("GET /v1/safe-zones", func(w http.ResponseWriter, r *http.Request) {
		q := r.URL.Query()
		userLat := parseCoord(q.Get("lat"), -90, 90, 23.0225)
		userLng := parseCoord(q.Get("lng"), -180, 180, 72.5714)
		zones := []SafeZone{
			{Name: "Navrangpura Police Station", Type: "Police", Lat: 23.0365, Lng: 72.5611, SafetyRank: 10},
			{Name: "City Women Help Desk", Type: "HelpDesk", Lat: 23.0258, Lng: 72.5873, SafetyRank: 9},
			{Name: "Civil 24x7 Hospital", Type: "Hospital", Lat: 23.0525, Lng: 72.6028, SafetyRank: 9},
			{Name: "SG Highway Patrol Point", Type: "Police", Lat: 23.0300, Lng: 72.5070, SafetyRank: 8},
		}
		for i := range zones {
			zones[i].DistanceKm = haversineKm(userLat, userLng, zones[i].Lat, zones[i].Lng)
		}
		slices.SortFunc(zones, func(a, b SafeZone) int {
			if c := cmp.Compare(a.DistanceKm, b.DistanceKm); c != 0 {
				return c
			}
			return cmp.Compare(b.SafetyRank, a.SafetyRank)
		})
		writeJSON(w, http.StatusOK, zones)
	})

	port := strings.TrimSpace(os.Getenv("PORT"))
	if port == "" {
		port = "8080"
	}
	srv := &http.Server{
		Addr:              ":" + port,
		Handler:           withCORS(mux),
		ReadHeaderTimeout: 5 * time.Second,
		ReadTimeout:       15 * time.Second,
		WriteTimeout:      15 * time.Second,
		IdleTimeout:       60 * time.Second,
	}
	log.Printf("Sakhi-Suraksha Backend v3 running on :%s (db=%s)", port, dbFile)
	log.Fatal(srv.ListenAndServe())
}
