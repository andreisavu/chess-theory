import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.exposed_escape_then_home' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.exposed_escape_then_home

/-- info: 'Chess.KRK.RecoveryRound.home_after_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.RecoveryRound.home_after_escape

/-- info: 'Chess.KRK.selectSafe_landing_options' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSafe_landing_options

/-- info: 'Chess.KRK.Start.forcesMate_of_no_escape_home_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.forcesMate_of_no_escape_home_escape

-- Rg1 escapes from g7. For each Black reply the coordinate test
-- itself supplies a home candidate, independent of the choice of clocks.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  let w := square "d4"
  let r := square "g7"
  let k := square "f6"
  decide (KRK.rookExposed .white w r k) && !KRK.hasRookHome w r k &&
    (KRK.selectRookManeuver? p).any fun (rule,m,q) =>
      rule == .safe && m.to == square "g1" && q.hasLegalMove &&
        q.legalMoves.all fun (reply,_) => KRK.hasRookHome w m.to reply.to

-- An edge slide alone does not guarantee a home candidate. Starting
-- with the rook protected on b2, Rh2 is a safe-rule candidate, but after
-- ...Ka4 the geometric home test fails. White can squeeze or move its king in that case.
#guard (FEN.parse "8/8/8/8/8/k7/1R6/K7 w - - 0 1").toOption.any fun p =>
  let w := square "a1"
  let r := square "b2"
  let k := square "a3"
  let slide : Move := ⟨r,square "h2",none⟩
  !decide (KRK.rookExposed .white w r k) && !KRK.hasRookHome w r k &&
    (p.play slide).toOption.any fun q =>
      KRK.rookRule? w r k slide q == some .safe &&
        (q.play ⟨k,square "a4",none⟩).toOption.any fun next =>
          !KRK.hasRookHome w slide.to (square "a4") &&
          ((KRK.selectSqueeze? next).isSome || (KRK.selectKingManeuver? next).isSome)

-- Even a defended rook can need an escape. The actual strategy checks
-- with Ra2; the sole reply Kb1 allows Kb3, a basic king maneuver.
#guard (FEN.parse "8/8/8/8/8/K7/1R6/k7 w - - 0 1").toOption.any fun p =>
  let choose := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩)
  !decide (KRK.rookExposed .white (square "a3") (square "b2") (square "a1")) &&
    (KRK.selectRookManeuver? p).any fun (rule,m,q) =>
      rule == .safe && m == choose p && m.to == square "a2" &&
        q.forcedMove.any fun (reply,next) =>
          reply.to == square "b1" && (KRK.selectKingManeuver? next).any fun (_,n,_) =>
            n == choose next && n.to == square "b3"

end Chess.Tests
