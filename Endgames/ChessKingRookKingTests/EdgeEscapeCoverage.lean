import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.coverage_of_remaining_triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.coverage_of_remaining_triples

-- With Rg7 under attack from Kf6, Rg1 allows Black to step to e6.
#guard KRK.hasFarEdgeEscape (square "d4") (square "g7") (square "f6")
#guard KRK.admissible (square "d4") (square "g1") (square "e6")

-- From h1 the only new edge destinations are a1 (occupied by White's king)
-- and h8 (two king steps from f6). A different coverage argument is needed.
#guard KRK.admissible (square "a1") (square "h1") (square "f6") &&
  !KRK.hasFarEdgeEscape (square "a1") (square "h1") (square "f6")

-- Count the residual coordinate obligation, without exploring a game tree.
#guard (Square.all.map fun w => (Square.all.map fun r => Square.all.countP
  (fun k => KRK.admissible w r k && !KRK.hasFarEdgeEscape w r k)).sum).sum == 336

end Chess.Tests
