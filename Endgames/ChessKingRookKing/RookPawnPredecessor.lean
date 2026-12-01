import ChessKingRookKing.Conversion

namespace Chess.KRK.RookPawn

/-- Black to move with Ka8 and Ph7 against White's Kc7 and Rh2. -/
def predecessor : Position :=
  let p := startPosition (square "c7") (square "h2") (square "a8") 0 1
  {p with turn := .black, board := p.board.place (square "h7") (some ⟨.black,.pawn⟩)}

private def targets := [square "h5",square "h6",square "h7"]

/-- Capture the h-pawn where it stands after Black's move, then use the
ordinary KRK strategy. Only the reachable White turns matter to the theorem. -/
def choose (fallback : Position → Move) (p : Position) : Move :=
  match targets.find? (fun s => p.board s == some ⟨.black,.pawn⟩) with
  | some dest => ⟨square "h2",dest,none⟩
  | none => strategy fallback p

private theorem agrees (fallback : Position → Move) (p : Position) (s : Start p) :
    choose fallback p = strategy fallback p := by
  obtain ⟨_,_,_,place⟩ := s.pieces
  have absent (sq) : p.board sq ≠ some ⟨.black,.pawn⟩ := by
    intro occ
    have kind := (place.onlyBlack occ rfl).2
    contradiction
  simp [choose,targets,absent]

private def ka7 : Move := ⟨square "a8",square "a7",none⟩
private def h6 : Move := ⟨square "h7",square "h6",none⟩
private def h5 : Move := ⟨square "h7",square "h5",none⟩

-- Check the entire legal move list once at the predecessor.
private theorem replies {m q} (legal : predecessor.play m = .ok q) :
    m = ka7 ∨ m = h6 ∨ m = h5 := by
  have mem := List.mem_map_of_mem (f := Prod.fst) (Position.mem_legalMoves_iff.mpr legal)
  have covered : (predecessor.legalMoves.map Prod.fst).all
      (fun move => move == ka7 || move == h6 || move == h5) = true := by decide +kernel
  simpa [or_assoc] using List.all_eq_true.mp covered m mem

private def after (p : Position) (m : Move) := (p.play m).toOption.getD p

private theorem finish {q : Position} (dest king : Square) (fallback : Position → Move)
    (turn : q.turn = .white)
    (capture : q.play (choose fallback q) = .ok (after q ⟨square "h2",dest,none⟩))
    (place : Placement (after q ⟨square "h2",dest,none⟩).board (square "c7") dest king)
    (black : (after q ⟨square "h2",dest,none⟩).turn = .black)
    (rights : (after q ⟨square "h2",dest,none⟩).castling = {})
    (live : (after q ⟨square "h2",dest,none⟩).status = .playable)
    (safe : ((after q ⟨square "h2",dest,none⟩).play ⟨king,dest,none⟩).isOk = false) :
    ForcesMate .white (choose fallback) q :=
  .attack turn capture (place.forcesMate_afterConversion black rights live safe fallback (agrees fallback))

local macro "verify_capture" : tactic => `(tactic|
  (case turn => rfl
   case capture => rfl
   case place =>
     refine ⟨rfl,rfl,rfl,?_⟩
     intro ⟨x,y⟩
     revert x y
     decide +kernel
   case black => rfl
   case rights => rfl
   case live => decide +kernel
   case safe => decide +kernel))

set_option maxHeartbeats 800000 in
/-- Black has three choices. After ...Ka7 White takes on h7, after ...h6
on h6, and after ...h5 on h5. Every branch enters a winning KRK. -/
theorem predecessor_forcesMate (fallback : Position → Move) :
    ForcesMate .white (choose fallback) predecessor := by
  apply ForcesMate.defend rfl (by decide +kernel)
  intro m q legal
  have actual : q = after predecessor m := by rw [after,legal]; rfl
  subst q
  rcases replies legal with rfl | rfl | rfl
  · apply finish (square "h7") (square "a7") fallback
    verify_capture
  · apply finish (square "h6") (square "a8") fallback
    verify_capture
  · apply finish (square "h5") (square "a8") fallback
    verify_capture

end Chess.KRK.RookPawn
