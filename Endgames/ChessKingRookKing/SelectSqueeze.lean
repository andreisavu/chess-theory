import ChessKingRookKing.Room
import ChessKingRookKing.RookSafety
import ChessKingRookKing.ReadyToMate

/-! The Bratko-style squeeze branch: among legal, safe squeezes choose the one
leaving least room (§3, [Marić, Janičić and Maliković](https://poincare.matf.bg.ac.rs/~janicic/papers/2015-cade-krk.pdf)).
Immediate and prepared mates have priority. -/
namespace Chess.KRK

private def pieceSquare? (b : Board) (pc : Piece) : Option Square :=
  Square.all.find? (fun s => b s == some pc)

private theorem pieceSquare_eq {b : Board} {pc : Piece} {s : Square} (atSquare : b s = some pc)
    (unique : ∀ t, b t = some pc → t = s) : pieceSquare? b pc = some s := by
  unfold pieceSquare?
  cases found : Square.all.find? (fun t => b t == some pc) with
  | none =>
    have missing := List.find?_eq_none.mp found s (Square.mem_all _)
    simp [atSquare] at missing
  | some t =>
    have occ := List.find?_some found
    exact congrArg some (unique t (by simpa using occ))

/-- Locations read from a position, in white king, white rook, black king order. -/
def pieceSquares? (b : Board) : Option (Square × Square × Square) := do
  return (← pieceSquare? b ⟨.white,.king⟩, ← pieceSquare? b ⟨.white,.rook⟩,
    ← pieceSquare? b ⟨.black,.king⟩)

theorem Placement.pieceSquares {b w r k} (h : Placement b w r k) :
    pieceSquares? b = some (w,r,k) := by
  have empty := h.empty
  unfold pieceSquares?
  rw [pieceSquare_eq h.whiteKing, pieceSquare_eq h.whiteRook, pieceSquare_eq h.blackKing]
  · rfl
  all_goals intro t seen; by_cases hw : t = w <;> by_cases hr : t = r <;> by_cases hk : t = k <;>
    simp_all [h.whiteKing, h.whiteRook, h.blackKing]

/-- The rook's file or rank is strictly between the two kings. -/
def rookDivides (w r k : Square) : Bool :=
  let between (a b c : Fin 8) := (a < b && b < c) || (c < b && b < a)
  between w.file r.file k.file || between w.rank r.rank k.rank

/-- Position and geometry tests for a quiet squeeze. The mating branches already
handle a terminal win. A playable successor positively excludes stalemate. -/
def squeezeConditionForStatus (w r k : Square) (m : Move) (status : BoardStatus) : Bool :=
  m.source == r && decide (room m.to k < room r k) && rookDivides w m.to k &&
    !decide (rookExposed .black w m.to k) && status == .playable

/-- Classify the move using the status of its actual successor. -/
def squeezeCondition (w r k : Square) (m : Move) (q : Position) : Bool :=
  squeezeConditionForStatus w r k m q.status

private def candidates (p : Position) (w r k : Square) :=
  p.legalMoves.filter fun entry => squeezeCondition w r k entry.1 entry.2

/-- Select the first minimum-room candidate in legal move order. -/
def selectSqueeze? (p : Position) : Option (Move × Position) := do
  guard (p.turn == .white)
  let (w,r,k) ← pieceSquares? p.board
  (candidates p w r k).minOn? (fun entry => room entry.1.to k)

private theorem select_eq {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectSqueeze? p =
    (candidates p w r k).minOn? (fun entry => room entry.1.to k) := by
  simp [selectSqueeze?, turn, h.pieceSquares]
  rfl

private theorem mem_candidates {p w r k m q} :
    (m,q) ∈ candidates p w r k ↔ p.play m = .ok q ∧ squeezeCondition w r k m q = true := by
  simp [candidates, Position.mem_legalMoves_iff]

/-- Every qualifying legal rook move competes. The chosen move qualifies and
leaves at most as much room as any other qualifying legal move. -/
theorem selectSqueeze_optimal {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) {m q} (found : selectSqueeze? p = some (m,q)) :
    p.play m = .ok q ∧ squeezeCondition w r k m q = true ∧
    ∀ n s, p.play n = .ok s → squeezeCondition w r k n s = true → room m.to k ≤ room n.to k := by
  rw [select_eq h turn] at found
  obtain ⟨played, cond⟩ := mem_candidates.mp (List.minOn?_mem found)
  refine ⟨played, cond, ?_⟩
  intro n s play qualifies
  have mem := mem_candidates.mpr ⟨play, qualifies⟩
  have bound := List.apply_get_minOn?_le_of_mem (f := fun e : Move × Position => room e.1.to k) mem
  simpa [found] using bound

theorem selectSqueeze_none_iff {p : Position} {w r k} (h : Placement p.board w r k)
    (turn : p.turn = .white) : selectSqueeze? p = none ↔
    ∀ m q, p.play m = .ok q → squeezeCondition w r k m q = false := by
  rw [select_eq h turn]
  constructor
  · intro missing m q played
    cases cond : squeezeCondition w r k m q with
    | false => rfl
    | true =>
      have someMove := List.isSome_minOn?_of_mem (f := fun e : Move × Position => room e.1.to k)
        (mem_candidates.mpr ⟨played, cond⟩)
      simp [missing] at someMove
  · intro absent
    cases found : (candidates p w r k).minOn? (fun e => room e.1.to k) with
    | none => rfl
    | some entry =>
      obtain ⟨m,q⟩ := entry
      obtain ⟨played,cond⟩ := mem_candidates.mp (List.minOn?_mem found)
      simp [absent m q played] at cond

/-- The first three strategy priorities, with later rules supplied by the caller. -/
def squeezeFirst (fallback : Position → Move) : Position → Move :=
  mateInTwoFirst fun p => match selectSqueeze? p with
    | some (m, _) => m
    | none => fallback p

/-- Once both mating rules decline, the strategy plays the selected squeeze. -/
theorem squeezeFirst_plays_selected {p : Position} {m q} (fallback : Position → Move)
    (noMate : immediateMate? p = none) (noPreparation : prepareMate? p = none)
    (selected : selectSqueeze? p = some (m,q)) : squeezeFirst fallback p = m := by
  simp [squeezeFirst, mateInTwoFirst, mateFirst, noMate, noPreparation, selected]

end Chess.KRK
