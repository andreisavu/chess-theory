import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.exposed_escape_then_home' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.exposed_escape_then_home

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
-- ...Ka4 the geometric home test fails. The exposure hypothesis matters.
#guard (FEN.parse "8/8/8/8/8/k7/1R6/K7 w - - 0 1").toOption.any fun p =>
  let w := square "a1"
  let r := square "b2"
  let k := square "a3"
  let slide : Move := ⟨r,square "h2",none⟩
  !decide (KRK.rookExposed .white w r k) && !KRK.hasRookHome w r k &&
    (p.play slide).toOption.any fun q =>
      KRK.rookRule? w r k slide q == some .safe &&
        (q.play ⟨k,square "a4",none⟩).isOk && !KRK.hasRookHome w slide.to (square "a4")

end Chess.Tests
