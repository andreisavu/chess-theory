import Chess
import ChessKingBishopKing

namespace Chess.Tests

/-- info: 'Chess.KBK.neverMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KBK.neverMate

/-- info: 'Chess.KBK.afterLastPawnCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KBK.afterLastPawnCapture

private def start : Position := {
  board := (KBK.board .white (square "c2") (square "a1") (some (square "e5"))).place
    (square "b2") (some ⟨.black,.pawn⟩) }
private def takePawn : Move := ⟨square "e5",square "b2",none⟩
private def nextBoard := (start.play takePawn).toOption.getD start

-- Bxb2+ removes the last pawn. This covers every continuation of the actual capture.
example {last : Position} (line : KBK.Line nextBoard last) (winner : Color) :
    ∃ next, start.play takePawn = .ok next ∧ KBK.Line next last ∧ last.status ≠ .checkmate winner := by
  apply KBK.afterLastPawnCapture (a := square "c2") (b := square "a1") (n := square "b2")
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

-- One extra black pawn on a2 blocks the only escape. The same Bxb2 is now mate.
#guard (FEN.parse "8/8/8/4B3/8/8/ppK5/k7 w - - 0 1").toOption.any fun p =>
  (p.play takePawn).toOption.any fun q => q.status == .checkmate .white

end Chess.Tests
