import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.immediateMate_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.immediateMate_withClocks

-- Ra8 mates Kh8 with Kg6 covering both exits on the seventh rank. At
-- either clock setting, the chosen move gives mate and increments halfmove.
#guard (FEN.parse "7k/R7/6K1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  [0,150].all fun half =>
    (KRK.immediateMate? {p with halfmove := half, fullmove := 76}).any fun (m,q) =>
      m.source == square "a7" && m.to == square "a8" && q.halfmove == half + 1 &&
      q.fullmove == 76 && q.status == .checkmate .white

-- With Kf6 instead, ...Kh7 is available after Ra8. Neither clock setting
-- makes any White move an immediate mate.
#guard (FEN.parse "7k/R7/5K2/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.immediateMate? p).isNone && (KRK.immediateMate? {p with halfmove := 150, fullmove := 76}).isNone

end Chess.Tests
