import Chess
import ChessKingPawnKing

namespace Chess.Tests

/-- info: 'Chess.KPK.PromotionTable.placement_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KPK.PromotionTable.placement_layers

/-- info: 'Chess.KPK.PromotionTable.distance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KPK.PromotionTable.distance_spec

/-- info: 'Chess.KPK.PromotionTable.solve_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KPK.PromotionTable.solve_exists

-- Both boards admit further play. Only the promoted board meets the goal.
#guard (FEN.parse "1R6/3k4/1K6/8/8/8/8/8 b - - 0 1").toOption.any fun p =>
  p.status == .playable && KPK.PromotionTable.goal p
#guard (FEN.parse "8/1k6/8/K7/8/8/8/8 w - - 0 2").toOption.any fun p =>
  p.status == .playable && !KPK.PromotionTable.goal p

end Chess.Tests
