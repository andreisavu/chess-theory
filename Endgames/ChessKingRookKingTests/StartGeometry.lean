import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.start_iff_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.start_iff_coordinates

-- Black may attack the rook. The aligned case needs White's king strictly
-- inside the rook segment, rather than beyond Black or off the line.
#guard KRK.admissible (square "a3") (square "d4") (square "e5")
#guard KRK.admissible (square "a4") (square "a1") (square "a8")
#guard !KRK.admissible (square "a8") (square "a1") (square "a6")
#guard !KRK.admissible (square "b4") (square "a1") (square "a8")
#guard !KRK.admissible (square "d5") (square "a1") (square "e5")
#guard !KRK.admissible (square "a1") (square "a1") (square "e5")

-- The published 8×8 count concerns distinct White-to-move placements.
-- Count each triple once, independently of how many clocks realize it.
#guard (Square.all.map fun w => (Square.all.map fun r =>
  Square.all.countP (KRK.admissible w r)).sum).sum == 175168

end Chess.Tests
