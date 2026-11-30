import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.hasStrategyMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.hasStrategyMove

/-- info: 'Chess.KRK.Start.strategyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.strategyStep

-- The white king blocks the rook's path from h1 to a1; h8 is too close
-- to Black. Rb1 instead reaches the neighboring b-file and Black can play Ke6.
#guard (FEN.parse "8/8/5k2/8/8/8/8/K6R w - - 0 1").toOption.any fun p =>
  let w := square "a1"
  let r := square "h1"
  let k := square "f6"
  let m : Move := ⟨r,square "b1",none⟩
  !KRK.hasFarEdgeEscape w r k && KRK.hasRookHome w r k &&
    (p.play m).toOption.any fun q => KRK.rookRule? w r k m q == some .home &&
      (q.play ⟨k,square "e6",none⟩).isOk

-- Rg7 against Kf6 can escape but the two home squares e7 and g5 are attacked.
#guard !KRK.hasRookHome (square "d4") (square "g7") (square "f6") &&
  KRK.hasFarEdgeEscape (square "d4") (square "g7") (square "f6")

end Chess.Tests
