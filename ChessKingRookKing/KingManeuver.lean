import ChessKingRookKing.SelectSqueeze
import ChessKingRookKing.ApproachGeometry

/-! Approach and KeepRoom in the Bratko-style KRK strategy. The descriptions in
[the authors' expanded paper, §2](https://lmcs.episciences.org/5328/pdf#page=6)
use Manhattan distance for approach and king distance for keeping the room. -/
namespace Chess.KRK

/-- Published priority order of the four White king maneuvers. -/
inductive KingRule where
  /-- Diagonal approach to the critical square. -/
  | approachDiagonal
  /-- Orthogonal approach to the critical square. -/
  | approachStraight
  /-- Diagonal waiting move preserving the room. -/
  | keepDiagonal
  /-- Orthogonal waiting move preserving the room. -/
  | keepStraight
  deriving DecidableEq, Repr

/-- Smaller priorities are tried first. -/
def KingRule.priority : KingRule → Nat
  | .approachDiagonal => 0
  | .approachStraight => 1
  | .keepDiagonal => 2
  | .keepStraight => 3

/-- File steps plus rank steps. -/
def manhattanDistance (a b : Square) : Nat := fileGap a b + rankGap a b

/-- The kings are two apart on one line and White's rook is one step away
from its king on the perpendicular line. -/
def lPattern (w r k : Square) : Bool :=
  (w.file == k.file && rankGap w k == 2 && w.rank == r.rank && fileGap w r == 1) ||
  (w.rank == k.rank && fileGap w k == 2 && w.file == r.file && rankGap w r == 1)

private def towardEdge (w dst k : Fin 8) : Bool :=
  (k == 0 && dst < w) || (k == 7 && w < dst)

/-- In a room of score three or less, keep White's king off the edge. A king
landing adjacent to its rook must also avoid advancing toward Black's edge. -/
def smallRoomKingStep (w dst r k : Square) : Bool :=
  room r k > 3 ||
    (dst.file != 0 && dst.file != 7 && dst.rank != 0 && dst.rank != 7 &&
      (dst.kingDistance r != 1 ||
        !(towardEdge w.file dst.file k.file || towardEdge w.rank dst.rank k.rank)))

/-- Classify a legal White move using the resulting placement. Where both
maneuvers qualify, approach has priority. -/
def kingRule? (w r k : Square) (m : Move) (q : Position) : Option KingRule := do
  guard (m.source == w && !decide (rookExposed .black m.to r k) &&
    smallRoomKingStep w m.to r k && q.status == .playable)
  let diagonal := w.file != m.to.file && w.rank != m.to.rank
  let divides := rookDivides m.to r k
  let corner := criticalSquare r k
  if (divides || lPattern m.to r k) && manhattanDistance m.to corner < manhattanDistance w corner then
    return if diagonal then .approachDiagonal else .approachStraight
  guard (divides && m.to.kingDistance r ≤ w.kingDistance r)
  return if diagonal then .keepDiagonal else .keepStraight

private def kingCandidates (p : Position) (w r k : Square) : List (KingRule × Move × Position) :=
  p.legalMoves.filterMap fun (m,q) => (kingRule? w r k m q).map fun rule => (rule,m,q)

/-- Select the first legal move in the highest available king-rule class. -/
def selectKingManeuver? (p : Position) : Option (KingRule × Move × Position) := do
  guard (p.turn == .white)
  let (w,r,k) ← pieceSquares? p.board
  (kingCandidates p w r k).minOn? (fun entry => entry.1.priority)

private theorem select_eq {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectKingManeuver? p =
    (kingCandidates p w r k).minOn? (fun entry => entry.1.priority) := by
  simp [selectKingManeuver?, turn, h.pieceSquares]
  rfl

private theorem mem_kingCandidates {p w r k rule m q} :
    (rule,m,q) ∈ kingCandidates p w r k ↔ p.play m = .ok q ∧ kingRule? w r k m q = some rule := by
  simp only [kingCandidates, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨n,s⟩, mem, chosen, matchRule, eq⟩
    cases eq
    exact ⟨Position.mem_legalMoves_iff.mp mem, matchRule⟩
  · rintro ⟨played, classified⟩
    exact ⟨(m,q), Position.mem_legalMoves_iff.mpr played, rule, classified, rfl⟩

/-- The selection is legal, satisfies its rule, and no legal move qualifies
for an earlier king maneuver. -/
theorem selectKingManeuver_priority {p : Position} {w r k rule m q}
    (h : Placement p.board w r k) (turn : p.turn = .white)
    (found : selectKingManeuver? p = some (rule,m,q)) :
    p.play m = .ok q ∧ kingRule? w r k m q = some rule ∧
      ∀ n s other, p.play n = .ok s → kingRule? w r k n s = some other →
        rule.priority ≤ other.priority := by
  rw [select_eq h turn] at found
  obtain ⟨play, classified⟩ := mem_kingCandidates.mp (List.minOn?_mem found)
  refine ⟨play, classified, ?_⟩
  intro n s other played eligible
  have mem := mem_kingCandidates.mpr ⟨played, eligible⟩
  have bound := List.apply_get_minOn?_le_of_mem
    (f := fun e : KingRule × Move × Position => e.1.priority) mem
  simpa [found] using bound

/-- The later rook rules are needed exactly when every legal move fails the
king-maneuver conditions, assuming the earlier strategy branches declined. -/
theorem selectKingManeuver_none_iff {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectKingManeuver? p = none ↔
      ∀ m q, p.play m = .ok q → kingRule? w r k m q = none := by
  rw [select_eq h turn]
  constructor
  · intro missing m q played
    cases result : kingRule? w r k m q with
    | none => rfl
    | some rule =>
      have available := List.isSome_minOn?_of_mem (f := fun e : KingRule × Move × Position => e.1.priority)
        (mem_kingCandidates.mpr ⟨played, result⟩)
      simp [missing] at available
  · intro absent
    cases found : (kingCandidates p w r k).minOn? (fun e => e.1.priority) with
    | none => rfl
    | some entry =>
      obtain ⟨rule,m,q⟩ := entry
      obtain ⟨played, classified⟩ := mem_kingCandidates.mp (List.minOn?_mem found)
      simp [absent m q played] at classified

/-- Try the king maneuvers after mating and squeezing, before the rook fallback. -/
def kingManeuverFirst (fallback : Position → Move) : Position → Move :=
  squeezeFirst fun p => match selectKingManeuver? p with
    | some (_,m,_) => m
    | none => fallback p

end Chess.KRK
