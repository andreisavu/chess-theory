import Chess.RetrogradeDistance

namespace Chess.Retrograde

/-- Ordered legal choices at each key. Distinct moves may have the same target. -/
structure Graph where
  /-- Rows indexed by position key. -/
  edges : Array (List (Move × Nat))
  /-- True at keys where the side pursuing the objective moves. -/
  attacking : Nat → Bool

/-- Local correspondence for a closed graph of playable and terminal boards. -/
structure Represents (g : Graph) (side : Color) (atKey : Nat → Position → Prop) : Prop where
  /-- Represented keys have a row. -/
  bounded : ∀ i p, atKey i p → i < g.edges.size
  /-- Choice ownership agrees with the board. -/
  turn : ∀ i p, atKey i p → g.attacking i = (p.turn == side)
  /-- Exactly playable boards have outgoing edges. -/
  live : ∀ i p, atKey i p → (!g.edges[i]!.isEmpty) = (p.status == .playable)
  /-- Every stored move replays. -/
  sound : ∀ i p, atKey i p → ∀ m j, (m,j) ∈ g.edges[i]! → ∃ q, p.play m = .ok q ∧ atKey j q
  /-- Every legal reply occurs. -/
  complete : ∀ i p, atKey i p → ∀ m q, p.play m = .ok q → ∃ j, (m,j) ∈ g.edges[i]! ∧ atKey j q

/-- Bounded successor indices for the layer theorem. -/
def Graph.successors (g : Graph) (i : Fin g.edges.size) : List (Fin g.edges.size) :=
  g.edges[i].filterMap fun (_,j) => if h : j < g.edges.size then some ⟨j,h⟩ else none

theorem Graph.mem_successors {g : Graph} {i j : Fin g.edges.size} :
    j ∈ g.successors i ↔ ∃ m, (m,j.val) ∈ g.edges[i] := by
  simp only [Graph.successors, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨m,k,mem,h⟩
    split at h <;> simp_all
    cases h
    exact ⟨m,mem⟩
  · rintro ⟨m,mem⟩
    exact ⟨m,j.val,mem,by simp [j.isLt]⟩

/-- A domain correspondence plus a seed agreement suffices for exact
bounded reachability, for every index and every ply budget. -/
theorem Represents.layers {g : Graph} {side : Color} {rep : Nat → Position → Prop}
    (model : Represents g side rep) (seed : Nat → Bool) (goal : Position → Bool)
    (agrees : ∀ i p, rep i p → seed i = goal p) (n : Nat) (i : Fin g.edges.size)
    (p : Position) (h : rep i.val p) :
    (tabulateLayers (fun j => seed j.val)
      (graphUpdate (fun j => seed j.val) (fun j => !g.edges[j.val]!.isEmpty)
        (fun j => g.attacking j.val) g.successors) n)[i] = true ↔
      ForcesWithin side (fun q => goal q = true) n p := by
  apply tabulateLayers_correct (represents := fun j q => rep j.val q) _ _ _ _ _ n i p h
  · exact fun j => agrees j.val
  · exact fun j => model.live j.val
  · exact fun j => model.turn j.val
  · intro j q represented k member
    obtain ⟨m,edge⟩ := Graph.mem_successors.mp member
    obtain ⟨r,played,next⟩ := model.sound _ _ represented m k.val (by simpa using edge)
    exact ⟨m,r,played,next⟩
  · intro j q represented m r played
    obtain ⟨k,edge,next⟩ := model.complete _ _ represented m r played
    exact ⟨⟨k,model.bounded _ _ next⟩,Graph.mem_successors.mpr ⟨m,by simpa using edge⟩,next⟩

/-- Stabilized distances, encoded as zero for unreachable and one plus ply depth otherwise. -/
structure Solved where
  private mk ::
  /-- Graph used for the solve. -/
  graph : Graph
  /-- First-entry depths in graph order. -/
  encoded : Array Nat

/-- Indexed cumulative reachability for this objective. -/
def Graph.layer (g : Graph) (seed : Nat → Bool) (n : Nat) :=
  tabulateLayers (fun j : Fin g.edges.size => seed j.val)
    (graphUpdate (fun j => seed j.val) (fun j => !g.edges[j.val]!.isEmpty)
      (fun j => g.attacking j.val) g.successors) n

private def Graph.checkedDistances (g : Graph) (goal : Nat → Bool) :
    Except String {depth : Vector Nat g.edges.size // ∀ i : Fin g.edges.size,
      FirstEntry (fun n => (g.layer goal n)[i] = true) depth[i]} := do
  unless g.edges.all (fun es => es.all fun (_,j) => j < g.edges.size) do
    throw "successor outside graph"
  let rows := Vector.ofFn g.successors
  let update := graphUpdate (fun i : Fin g.edges.size => goal i.val) (fun i => !g.edges[i.val]!.isEmpty)
    (fun i => g.attacking i.val) (fun i => rows[i])
  let result := firstEntries (fun i => goal i.val) update (graphLayers_increasing _ _ _ _)
  return ⟨result.val,by simpa [Graph.layer,update,rows] using result.property⟩

/-- Solve through stabilization and store the certified first-entry vector. -/
def Graph.solve (g : Graph) (goal : Nat → Bool) : Except String Solved :=
  (g.checkedDistances goal).map fun d => ⟨g,d.val.toArray⟩

/-- A finite graph with in-bounds edges solves successfully for every seed. -/
theorem Graph.solve_exists (g : Graph) (goal : Nat → Bool)
    (bounded : g.edges.all (fun es => es.all fun (_,j) => j < g.edges.size) = true) :
    ∃ s, g.solve goal = .ok s := by
  simp [Graph.solve,Graph.checkedDistances,bounded,Except.map,pure,Except.pure]

/-- Successful solves retain their input graph and key space. -/
theorem Graph.solve_graph {g : Graph} {goal : Nat → Bool} {s : Solved}
    (ok : g.solve goal = .ok s) : s.graph = g := by
  unfold Graph.solve at ok
  cases h : g.checkedDistances goal with
  | error e => simp [h,Except.map] at ok
  | ok d => simp [h,Except.map] at ok; subst s; rfl

/-- Every stored entry in a successful solve denotes the first layer or permanent absence. -/
theorem Graph.solve_firstEntry {g : Graph} {goal : Nat → Bool} {s : Solved}
    (ok : g.solve goal = .ok s) (i : Fin g.edges.size) :
    FirstEntry (fun n => (g.layer goal n)[i] = true) s.encoded[i.val]! := by
  unfold Graph.solve at ok
  cases h : g.checkedDistances goal with
  | error e => simp [h,Except.map] at ok
  | ok d =>
    simp [h,Except.map] at ok
    subst s
    simpa using d.property i

/-- Least sufficient budget, or none outside the stabilized winning set. -/
def Solved.distance (s : Solved) (i : Fin s.graph.edges.size) : Option Nat :=
  match s.encoded[i.val]! with
  | 0 => none
  | n + 1 => some n

/-- Every minimax-optimal edge, in domain order. At unreachable nodes retain
choices that preserve unreachability. Goal nodes require no continuation. -/
def Solved.optimal (s : Solved) (i : Fin s.graph.edges.size) : List (Move × Nat) :=
  let d := s.encoded[i.val]!
  if d == 1 then [] else s.graph.edges[i.val]!.filter fun (_,j) =>
    if d == 0 then s.encoded[j]! == 0 else s.encoded[j]! + 1 == d

/-- First reachable-goal key where the supplied predicate rejects the full set of optimal choices. -/
def Solved.counterexample (s : Solved) (accept : Nat → List (Move × Nat) → Bool) :
    Option (Fin s.graph.edges.size) :=
  (List.finRange s.graph.edges.size).find? fun i =>
    s.encoded[i.val]! > 1 && !accept i.val (s.optimal i)

/-- Follow one tied optimal choice per ply and replay the resulting line on the concrete board. -/
def Solved.replay (s : Solved) (start : Fin s.graph.edges.size) (p : Position)
    (goal : Position → Bool) (accept : Position → Move → Bool := fun _ _ => true) : Except String (List Move) := do
  let some n := s.distance start | throw "unreachable objective"
  let mut key := start
  let mut board := p
  let mut line := #[]
  for _ in [:n] do
    let some (m,j) := (s.optimal key).head? | throw "missing optimal move"
    if h : j < s.graph.edges.size then key := ⟨j,h⟩ else throw "invalid successor"
    unless accept board m do throw "move rejected by replay policy"
    let q ← board.play m
    let cells := Vector.ofFn (n := 8) fun r => Vector.ofFn (n := 8) fun f => q.board ⟨f,r⟩
    board := { q with board := fun x => cells[x.rank][x.file] }
    line := line.push m
  unless goal board do throw "line ended outside objective"
  return line.toList

end Chess.Retrograde
