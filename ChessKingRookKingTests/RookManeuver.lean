import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.selectRookManeuver_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectRookManeuver_priority

/-- info: 'Chess.KRK.selectRookManeuver_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectRookManeuver_none_iff

/-- info: 'Chess.KRK.selectRookManeuver_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectRookManeuver_survival

/-- info: 'Chess.KRK.selectSafe_noHome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSafe_noHome

/-- info: 'Chess.KRK.selectSafe_after_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSafe_after_reply

-- Ka3 cannot defend Rd4. Rb4 puts the rook on the neighboring file toward Ke5.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectRookManeuver? p).any fun (rule,m,_) => rule == .home && m.to == square "b4"

-- With Kd4 and Rg7 against Kf6, Re7 and Rg5 lose the rook. The complete
-- strategy escapes to g1. Every legal reply leaves the rook in place.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectRookManeuver? p).any fun (rule,m,q) =>
    rule == .safe && m.to == square "g1" &&
    KRK.strategy (fun _ => ⟨square "a1", square "a1", none⟩) p == m &&
    q.hasLegalMove && q.legalMoves.all fun (reply,next) =>
      next.board m.to == some ⟨.white,.rook⟩ && 1 < reply.to.kingDistance m.to &&
        (KRK.selectRookManeuver? next).any fun (nextRule,_,_) => nextRule == .home

-- Rc7 is on the neighboring file away from Black. Re7 is on the correct
-- file but undefended. Neither move qualifies as a home move or an edge escape.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  [square "c7", square "e7"].all fun dst =>
    let m : Move := ⟨square "g7", dst, none⟩
    (p.play m).toOption.any fun q => (KRK.rookRule? (square "d4") m.source (square "f6") m q).isNone

-- Ra4 only gets two steps from Kc6. After ...Kb5 the rook is attacked
-- and Ke3 cannot defend it, so the legal edge slide fails the escape rule.
#guard (FEN.parse "8/8/2k5/8/1R6/4K3/8/8 w - - 0 1").toOption.any fun p =>
  let w := square "e3"
  let r := square "b4"
  let k := square "c6"
  let m : Move := ⟨r,square "a4",none⟩
  (p.play m).toOption.any fun q =>
    KRK.newEdge r m.to && k.kingDistance m.to == 2 && (KRK.rookRule? w r k m q).isNone &&
      (q.play ⟨k,square "b5",none⟩).isOk &&
      (square "b5").kingDistance m.to == 1 && 1 < w.kingDistance m.to

end Chess.Tests
