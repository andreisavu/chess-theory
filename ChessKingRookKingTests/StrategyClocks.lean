import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.strategy_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.strategy_withClocks

/-- info: 'Chess.KRK.coverage_iff_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.coverage_iff_coordinates

-- Both Rg1 and Ra7 are eligible safe-edge escapes with equal priority.
-- The ordered selector chooses Rg1 and advances the actual halfmove clock.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  [0,150].all fun half =>
    let late := {p with halfmove := half, fullmove := 76}
    let w := square "d4"
    let r := square "g7"
    let k := square "f6"
    ([square "g1",square "a7"].all fun dst =>
      let m : Move := ⟨r,dst,none⟩
      (late.play m).toOption.any fun q => KRK.rookRule? w r k m q == some .safe) &&
    (KRK.selectRookManeuver? late).any fun (rule,m,q) =>
      rule == .safe && m.to == square "g1" && q.halfmove == half + 1 && q.fullmove == 76

end Chess.Tests
