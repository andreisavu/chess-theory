import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.squeeze_or_approach_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.squeeze_or_approach_progress

-- Rc6 shrinks Black's room; any Black king step leaves a smaller rank.
#guard (FEN.parse "8/5k2/8/8/3K4/2R5/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectSqueeze? p).any fun (m,q) =>
    m.to == square "c6" && q.hasLegalMove &&
      q.legalMoves.all fun (_,next) => KRK.progressRank next < KRK.progressRank p

-- Kb4 cuts two steps off the approach while the rook stays on c4.
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (rule,m,q) =>
    rule == .approachDiagonal && m.to == square "b4" && q.hasLegalMove &&
      q.legalMoves.all fun (_,next) => KRK.progressRank next + 2 == KRK.progressRank p

-- Kc4 is a waiting move. The same rank can increase, even while Black
-- remains confined. This case needs a several-round argument.
#guard (FEN.parse "8/8/8/2K1k3/3R4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (rule,m,q) =>
    rule == .keepStraight && m.to == square "c4" &&
      q.legalMoves.any fun (_,next) => KRK.progressRank p < KRK.progressRank next

end Chess.Tests
