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

/-- info: 'Chess.KRK.Start.prepareMate_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.prepareMate_withClocks

/-- info: 'Chess.KRK.Placement.not_readyToMate_of_rookCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Placement.not_readyToMate_of_rookCapture

-- The preparation Kb6 leaves ...Kb8 and Rh8 mate, even at a high halfmove count.
#guard (FEN.parse "k7/8/2K5/8/8/8/8/7R w - - 150 76").toOption.any fun p =>
  (KRK.prepareMate? p).any fun (m,q) => m.source == square "c6" && m.to == square "b6" &&
    q.halfmove == 151 && q.fullmove == 76

-- Black can capture the unprotected rook on d4 and rule out mate on White's next turn.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 b - - 149 75").toOption.any fun p =>
  !KRK.readyToMate p && (p.play ⟨square "e5", square "d4", none⟩).toOption.any fun q =>
    q.halfmove == 0 && (KRK.immediateMate? q).isNone

end Chess.Tests
