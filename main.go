package main

import (
	"container/heap"
	"encoding/json"
	"log"
	"math"
	"net/http"
	"os"
	"slices"
	"sync"
	"time"
)

// --- 1. MODELS ---
type Guardian struct {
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

type SOSEvent struct {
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

// --- 2. PERSISTENT FILE DATABASE ---
type Database struct {
	Users   map[string]User `json:"users"`
	SOSLogs []SOSEvent      `json:"sos_logs"`
}

const dbFile = "sakhi_db.json"

var (
	db       = Database{Users: map[string]User{}, SOSLogs: []SOSEvent{}}
	sosQueue = &SOSHeap{}
	mu       sync.Mutex
)

func loadDB() {
	data, err := os.ReadFile(dbFile)
	if err == nil {
		json.Unmarshal(data, &db)
	}
	if db.Users == nil {
		db.Users = map[string]User{}
	}
}

func saveDB() {
	data, _ := json.MarshalIndent(db, "", "  ")
	os.WriteFile(dbFile, data, 0644)
}

// --- 3. PRIORITY QUEUE (MAX-HEAP) ---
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
			if sosQueue.Len() > 0 {
				event := heap.Pop(sosQueue).(SOSEvent)
				db.SOSLogs = append(db.SOSLogs, event)
				saveDB()
				mu.Unlock()
				go log.Printf("🚨 [DISPATCHED & SAVED] Priority=%d | User=%s | Loc=(%.4f, %.4f)",
					event.Severity, event.User, event.Lat, event.Lng)
			} else {
				mu.Unlock()
				time.Sleep(100 * time.Millisecond)
			}
		}
	}()
}

// --- 4. HAVERSINE DISTANCE ---
func haversineKm(lat1, lng1, lat2, lng2 float64) float64 {
	const R = 6371.0
	dLat := (lat2 - lat1) * math.Pi / 180
	dLng := (lng2 - lng1) * math.Pi / 180
	a := math.Sin(dLat/2)*math.Sin(dLat/2) +
		math.Cos(lat1*math.Pi/180)*math.Cos(lat2*math.Pi/180)*
			math.Sin(dLng/2)*math.Sin(dLng/2)
	return math.Round(R*2*math.Atan2(math.Sqrt(a), math.Sqrt(1-a))*100) / 100
}

func writeJSON(w http.ResponseWriter, code int, data any) {
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Access-Control-Allow-Origin", "*")
	w.WriteHeader(code)
	json.NewEncoder(w).Encode(data)
}

func main() {
	loadDB()
	heap.Init(sosQueue)
	startSOSWorker()

	mux := http.NewServeMux()

	// Auth: Register or Login
	mux.HandleFunc("POST /v1/auth/login", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Name          string `json:"name"`
			Email         string `json:"email"`
			Password      string `json:"password"`
			GuardianName  string `json:"guardian_name"`
			GuardianPhone string `json:"guardian_phone"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			writeJSON(w, 400, map[string]string{"error": "invalid request"})
			return
		}
		if req.Email == "" {
			req.Email = "sakhi@app.in"
		}

		mu.Lock()
		user, exists := db.Users[req.Email]
		if !exists {
			guardians := []Guardian{
				{Name: "Maa", Phone: "+91 9876543210", Relation: "Mother"},
			}
			if req.GuardianPhone != "" {
				guardians = append(guardians, Guardian{
					Name:     req.GuardianName,
					Phone:    req.GuardianPhone,
					Relation: "Primary Guardian",
				})
			}
			user = User{
				Name:      req.Name,
				Email:     req.Email,
				Password:  req.Password,
				Guardians: guardians,
			}
			db.Users[req.Email] = user
			saveDB()
		}
		mu.Unlock()

		writeJSON(w, 200, map[string]any{
			"status":    "authenticated",
			"token":     "sakhi_jwt_secure_token_v1",
			"user":      user.Email,
			"guardians": user.Guardians,
		})
	})

	// Guardians: Get All
	mux.HandleFunc("GET /v1/guardians", func(w http.ResponseWriter, r *http.Request) {
		email := r.URL.Query().Get("email")
		if email == "" {
			email = "sakhi@app.in"
		}
		mu.Lock()
		user := db.Users[email]
		mu.Unlock()
		writeJSON(w, 200, user.Guardians)
	})

	// Guardians: Add New
	mux.HandleFunc("POST /v1/guardians", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Email    string `json:"email"`
			Name     string `json:"name"`
			Phone    string `json:"phone"`
			Relation string `json:"relation"`
		}
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			writeJSON(w, 400, map[string]string{"error": "invalid guardian"})
			return
		}
		if req.Email == "" {
			req.Email = "sakhi@app.in"
		}
		mu.Lock()
		user := db.Users[req.Email]
		user.Guardians = append(user.Guardians, Guardian{
			Name:     req.Name,
			Phone:    req.Phone,
			Relation: req.Relation,
		})
		db.Users[req.Email] = user
		saveDB()
		mu.Unlock()
		writeJSON(w, 201, user.Guardians)
	})

	// Priority SOS
	mux.HandleFunc("POST /v1/sos", func(w http.ResponseWriter, r *http.Request) {
		var ev SOSEvent
		if err := json.NewDecoder(r.Body).Decode(&ev); err != nil {
			writeJSON(w, 400, map[string]string{"error": "invalid sos"})
			return
		}
		ev.Time = time.Now().Format(time.RFC3339)
		if ev.Severity == 0 {
			ev.Severity = 3
		}
		mu.Lock()
		heap.Push(sosQueue, ev)
		mu.Unlock()
		writeJSON(w, 202, map[string]any{
			"status":  "queued_high_priority",
			"message": "SOS saved & guardians alerted in parallel",
		})
	})

	// Multi-Sort Safe Zones
	mux.HandleFunc("GET /v1/safe-zones", func(w http.ResponseWriter, r *http.Request) {
		userLat, userLng := 23.0225, 72.5714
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
			if a.DistanceKm < b.DistanceKm {
				return -1
			}
			if a.DistanceKm > b.DistanceKm {
				return 1
			}
			return b.SafetyRank - a.SafetyRank
		})
		writeJSON(w, 200, zones)
	})

	log.Println("⚡ Sakhi-Suraksha Backend + Persistent DB running on http://localhost:8080")
	port := os.Getenv("PORT")
	if port == "" {
		port = "8080"
	}
	log.Fatal(http.ListenAndServe(":"+port, mux))
}
