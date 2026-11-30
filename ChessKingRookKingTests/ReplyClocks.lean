import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Placement.blackReply_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Placement.blackReply_withClocks

/-- info: 'Chess.KRK.Placement.blackStatus_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Placement.blackStatus_withClocks

private def statusAtBothClocks (fen : String) (expected : BoardStatus) : Bool :=
  (FEN.parse fen).toOption.any fun p =>
    p.status == expected && {p with halfmove := 149, fullmove := 75 : Position}.status == expected

#guard statusAtBothClocks "7k/R7/5K2/8/8/8/8/8 b - - 0 1" .playable
#guard statusAtBothClocks "7k/6R1/5K2/8/8/8/8/8 b - - 0 1" .stalemate
#guard statusAtBothClocks "R6k/8/6K1/8/8/8/8/8 b - - 0 1" (.checkmate .white)

-- From the same board, ...Kxd4 resets the clock and ...Kf6 increments it.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 b - - 149 75").toOption.any fun p =>
  let reply := fun t => (p.play ⟨square "e5", t, none⟩).toOption
  (reply (square "d4")).any (fun q => q.halfmove == 0 && q.fullmove == 76) &&
  (reply (square "f6")).any (fun q => q.halfmove == 150 && q.fullmove == 76) &&
  {p with halfmove := 150 : Position}.status == .invalid

end Chess.Tests
