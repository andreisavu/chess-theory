import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.smallSqueeze_mate_in_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.smallSqueeze_mate_in_six

/-- info: 'Chess.KRK.mate_of_small_squeeze_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.mate_of_small_squeeze_candidate

-- With Kh4 and Black on h8, Rg6 cuts the box to two squares.
-- After ...Kh7 White's king is still on the edge, outside the fourteen
-- placements obtained when White's previous move was a king maneuver.
#guard (FEN.parse "7k/8/8/8/7K/6R1/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectSqueeze? p).any fun (m,q) =>
    m == ⟨square "g3",square "g6",none⟩ &&
      (q.play ⟨square "h8",square "h7",none⟩).isOk

-- From h7 Black can instead take an undefended rook on g6.
#guard (FEN.parse "8/7k/8/8/7K/6R1/8/8 w - - 0 1").toOption.any fun p =>
  let squeeze : Move := ⟨square "g3",square "g6",none⟩
  (p.play squeeze).toOption.any fun q =>
    !KRK.squeezeCondition (square "h4") (square "g3") (square "h7") squeeze q &&
      (q.play ⟨square "h7",square "g6",none⟩).isOk

end Chess.Tests
