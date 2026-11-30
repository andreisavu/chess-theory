import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.BasicRound.large_landing_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.large_landing_available

-- Kb3 forces ...Kc1. In that large room the squeeze Rb2 is available.
-- After each legal reply to Rb2, White again has a basic move.
#guard (FEN.parse "8/8/8/8/8/K7/R7/1k6 w - - 0 1").toOption.any fun p =>
  (KRK.immediateMate? p).isNone && (KRK.prepareMate? p).isNone && (KRK.selectSqueeze? p).isNone &&
    (KRK.selectKingManeuver? p).any fun (_,m,q) =>
      m.to == square "b3" && q.forcedMove.any fun (reply,next) =>
        reply.to == square "c1" && 3 < KRK.progressRank next / 15 &&
          (KRK.immediateMate? next).isNone && (KRK.prepareMate? next).isNone &&
            (KRK.selectSqueeze? next).any fun (slide,after) =>
              slide.to == square "b2" && after.hasLegalMove &&
                after.legalMoves.all fun (_,last) =>
                  3 < KRK.progressRank last / 15 &&
                    ((KRK.selectSqueeze? last).isSome || (KRK.selectKingManeuver? last).isSome)

-- The room score and a defended rook alone do not suffice. Ka3 protects
-- Rb4, but the rook does not divide the kings and no prior L-pattern fits.
#guard (FEN.parse "8/8/8/8/1R6/K7/8/k7 w - - 0 1").toOption.any fun p =>
  let w := square "a3"
  let r := square "b4"
  let k := square "a1"
  KRK.room r k == 4 && KRK.admissible w r k && !decide (KRK.rookExposed .white w r k) &&
    !KRK.rookDivides w r k && !(k.neighbors.any (KRK.lPattern w r)) &&
    (KRK.selectSqueeze? p).isNone && (KRK.selectKingManeuver? p).isNone &&
      (KRK.selectRookManeuver? p).any fun (rule,_,_) => rule == .safe

end Chess.Tests
