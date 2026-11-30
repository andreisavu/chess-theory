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

-- Ka3 cannot defend Rd4. Rb4 puts the rook on the neighboring file toward Ke5.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectRookManeuver? p).any fun (rule,m,_) => rule == .home && m.to == square "b4"

-- With Kd4 and Rg7 against Kf6, Re7 and Rg5 lose the rook. The complete
-- strategy escapes to g1. Every legal reply leaves the rook in place.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectRookManeuver? p).any fun (rule,m,q) =>
    rule == .safe && m.to == square "g1" &&
    KRK.strategy (fun _ => ⟨square "a1", square "a1", none⟩) p == m &&
    q.legalMoves.all fun (_,next) => next.board m.to == some ⟨.white,.rook⟩

-- Rc7 is on the neighboring file away from Black. Re7 is on the correct
-- file but undefended. Neither move qualifies as a home move or an edge escape.
#guard (FEN.parse "8/6R1/5k2/8/3K4/8/8/8 w - - 0 1").toOption.any fun p =>
  [square "c7", square "e7"].all fun dst =>
    let m : Move := ⟨square "g7", dst, none⟩
    (p.play m).toOption.any fun q => (KRK.rookRule? (square "d4") m.source (square "f6") m q).isNone

end Chess.Tests
