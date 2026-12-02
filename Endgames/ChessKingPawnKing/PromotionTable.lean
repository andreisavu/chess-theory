import Chess.AnalysisMoves
import Chess.RetrogradeTable
import Chess.Square

namespace Chess.KPK.PromotionTable

-- Until the b7 pawn promotes or is captured, only the kings and turn vary.
/-- Fixed seventh-rank pawn. -/
def pawn := square "b7"
/-- Decode a rank-major square. -/
def sq (n : Nat) : Square := ⟨Fin.ofNat 8 n, Fin.ofNat 8 (n / 8)⟩
/-- Rank-major square number. -/
def number (s : Square) := 8 * s.rank.val + s.file.val
/-- Encode the kings and side to move. -/
def key (w k : Square) (black : Bool) := (number w * 64 + number k) * 2 + black.toNat
/-- Successful promotion boundary. -/
def promoted := 8192
/-- Permanent pawn-loss boundary. -/
def captured := 8193

/-- Occupants of an ordinary KPK board. -/
def pieces (w k : Square) : Board := fun s =>
  if s = w then some ⟨.white,.king⟩ else if s = k then some ⟨.black,.king⟩
  else if s = pawn then some ⟨.white,.pawn⟩ else none

/-- Canonical board and clocks of an ordinary key. -/
def boardAt (i : Nat) : Position :=
  { board := pieces (sq (i / 128)) (sq (i / 2))
    turn := if i % 2 == 0 then .white else .black }

/-- Classify a legal move by the material and turn of its successor. -/
def nextKey (i : Nat) (m : Move) :=
  if m.promotion.isSome then promoted else if m.to == pawn then captured
  else if i % 2 == 0 then key m.to (sq (i / 2)) true else key (sq (i / 128)) m.to false

/-- Move-labelled edges, including promotion and capture exits. -/
def moves (i : Nat) : List (Move × Nat) := Id.run do
  let w := sq (i / 128)
  let k := sq (i / 2)
  if i ≥ promoted || w == k || w == pawn || k == pawn then return []
  return (boardAt i).analysisMoves.map fun (m,_) => (m,nextKey i m)

/-- Board objective reached by any of the four promotions. -/
def goal (p : Position) : Bool := (p.board (square "b8")).any fun pc =>
  pc.color == .white && pc.kind != .king && pc.kind != .pawn

/-- Solve promotion for all king placements with the white pawn on b7.
Promotion and permanent pawn loss are terminal objective boundaries. -/
def graph : Retrograde.Graph :=
  ⟨Array.ofFn (n := 8194) (fun i => moves i), fun i => i % 2 == 0⟩

/-- Find a forced promotion where every optimal first king move fails to
approach b8, then replay a longest defense through promotion. -/
def demonstrate : IO Unit := do
  let s ← IO.ofExcept (graph.solve (· == promoted))
  let some i := s.counterexample (fun i opts =>
    let w := sq (i / 128)
    let target := square "b8"
    i % 2 == 1 || opts.any fun (m,_) =>
      m.promotion.isSome || m.to.kingDistance target < w.kingDistance target) |
    throw (IO.userError "no counterexample")
  let showMove := fun (m : Move) => m.source.algebraic ++ m.to.algebraic ++
    (m.promotion.map (fun x => s!"({repr x})")).getD ""
  let p := boardAt i
  let some depth := s.distance i | throw (IO.userError "missing depth")
  let won := retrogradeLayer .white goal
  let reference := p.analysisMoves.filterMap fun (m,q) =>
    if won (depth - 1) q then some m else none
  unless !won (depth - 1) p && reference == (s.optimal i).map Prod.fst do
    throw (IO.userError "concrete board depth or optimal moves disagree")
  let line ← IO.ofExcept (s.replay i p goal)
  IO.println s!"White king {(sq (i.val / 128)).algebraic}, pawn b7, Black king {(sq (i.val / 2)).algebraic}; depth {s.distance i}; all optimal {(s.optimal i).map fun e => showMove e.1}; replay {line.map showMove}"

end Chess.KPK.PromotionTable
