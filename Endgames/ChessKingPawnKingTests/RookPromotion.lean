import Chess
import ChessKingPawnKing

namespace Chess.Tests

/-- info: 'Chess.KPK.forcesMate_of_rookPromotion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KPK.forcesMate_of_rookPromotion

private def position (w pawn k : Square) : Position := {
  board := ((Board.empty.place w (some ⟨.white,.king⟩)).place pawn (some ⟨.white,.pawn⟩)).place k (some ⟨.black,.king⟩) }

private def guarded := position (square "c7") (square "b7") (square "a7")
private def promote := KPK.rookPromotion (square "b7").file
private def next := (guarded.play promote).toOption.getD guarded

-- Kc7 guards the promotion square. The theorem starts before White moves.
example (fallback : Position → Move) :
    ForcesMate .white (KPK.choose (square "b7").file fallback) guarded := by
  apply KPK.forcesMate_of_rookPromotion (q := next) (w := square "c7") (k := square "a7")
  · refine ⟨rfl,rfl,rfl,?_⟩
    intro ⟨x,y⟩
    revert x y
    decide +kernel
  · rfl
  · rfl
  · rfl
  · rfl
  · exact .inr ⟨by decide +kernel, by decide +kernel⟩

-- Kc6 no longer protects b8. Black can take the rook and leave bare kings.
#guard ((position (square "c6") (square "b7") (square "a7")).play promote).toOption.any fun q =>
  (q.play ⟨square "a7",square "b8",none⟩).toOption.any fun last => last.deadByMaterial

-- Even an untouchable rook can stalemate. Ka3 covers a2 and b2, Rb8 covers b1.
#guard ((position (square "a3") (square "b7") (square "a1")).play promote).toOption.any fun q =>
  q.status == .stalemate && !(q.play ⟨square "a1",square "b8",none⟩).isOk

-- Immediate mate is also a successful conversion.
#guard ((position (square "b6") (square "h7") (square "a8")).play (KPK.rookPromotion 7)).toOption.any
  fun q => q.status == .checkmate .white

end Chess.Tests
