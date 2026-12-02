import Chess

namespace Chess.Tests

/-- info: 'Chess.retrogradeLayer_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.retrogradeLayer_correct

/-- info: 'Chess.tabulateLayers_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.tabulateLayers_correct

/-- info: 'Chess.retrogradeLayer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.retrogradeLayer_exact

private def mate := fun (p : Position) => p.status == .checkmate .white

-- Black has no reply in either position. Only the checked king seeds the layer.
#guard (FEN.parse "7k/6R1/5K2/8/8/8/8/8 b - - 0 1").toOption.any fun p =>
  p.status == .stalemate && !retrogradeLayer .white mate 1 p
#guard (FEN.parse "7k/5K2/7R/8/8/8/8/8 b - - 0 1").toOption.any fun p =>
  retrogradeLayer .white mate 0 p

-- Rh6 is mate in one. The current position does not belong to the seed.
#guard (FEN.parse "7k/5K2/6R1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  !retrogradeLayer .white mate 0 p && retrogradeLayer .white mate 1 p

end Chess.Tests
