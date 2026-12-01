import Chess
import ChessKingKnightKing

namespace Chess.Tests

/-- info: 'Chess.KNK.neverMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KNK.neverMate

/-- info: 'Chess.KNK.afterLastPawnCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KNK.afterLastPawnCapture

private def start : Position := {
  board := (KNK.board .white (square "c2") (square "a1") (some (square "d4"))).place
    (square "b3") (some ⟨.black,.pawn⟩) }
private def takePawn : Move := ⟨square "d4",square "b3",none⟩
private def nextBoard := (start.play takePawn).toOption.getD start

-- Nxb3+ removes the last pawn. This covers every continuation of the actual capture.
example {last : Position} (line : KNK.Line nextBoard last) (winner : Color) :
    ∃ next, start.play takePawn = .ok next ∧ KNK.Line next last ∧ last.status ≠ .checkmate winner := by
  apply KNK.afterLastPawnCapture (a := square "c2") (b := square "a1") (n := square "b3")
    (q := nextBoard) (line := line)
  · exact ⟨rfl,rfl⟩
  · rfl
  · decide
  · decide
  · decide
  · funext ⟨x,y⟩
    revert x y
    decide +kernel

#guard nextBoard.inCheck .black && nextBoard.deadByMaterial &&
  (nextBoard.play ⟨square "a1",square "a2",none⟩).isOk

-- One extra black pawn on a2 blocks the only escape. The same Nxb3 is now mate.
#guard (FEN.parse "8/8/8/8/3N4/1p6/p1K5/k7 w - - 0 1").toOption.any fun p =>
  (p.play takePawn).toOption.any fun q => q.status == .checkmate .white

end Chess.Tests
