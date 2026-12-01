import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.winsAfterLastPawnCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.winsAfterLastPawnCapture

private def pawnBoard (wk : Square) : Position :=
  let p := KRK.startPosition wk (square "a4") (square "e5") 0 1
  { p with board := p.board.place (square "d4") (some ⟨.black,.pawn⟩) }

private def takePawn : Move := ⟨square "a4", square "d4", none⟩
private def takeRook : Move := ⟨square "e5", square "d4", none⟩
private def guardedBoard := pawnBoard (square "c3")
private def afterCapture := (guardedBoard.play takePawn).toOption.getD guardedBoard

-- Kc3 guards d4. After Rxd4, every legal king reply leads to a winning KRK.
example (fallback : Position → Move) : ∃ next,
    guardedBoard.turn = .white ∧ guardedBoard.board takePawn.to = some ⟨.black,.pawn⟩ ∧
    guardedBoard.play takePawn = .ok next ∧ ForcesMate .white (KRK.strategy fallback) next := by
  apply KRK.winsAfterLastPawnCapture (q := afterCapture) (w := square "c3")
    (r := square "d4") (k := square "e5")
  · rfl
  · rfl
  · rfl
  · refine ⟨rfl, rfl, rfl, ?_⟩
    intro ⟨x,y⟩
    revert x y
    decide +kernel
  · rfl
  · rfl
  · exact Or.inr (by decide +kernel)
  · decide +kernel

-- One square farther away, Kb3 no longer guards d4. Rxd4 Kxd4 leaves bare kings.
#guard ((pawnBoard (square "b3")).play takePawn).toOption.any fun q =>
  (q.play takeRook).toOption.any fun next => next.deadByMaterial

end Chess.Tests
