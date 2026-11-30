import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.selectKingManeuver_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_priority

/-- info: 'Chess.KRK.selectKingManeuver_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_none_iff

-- All four rules have candidates. Kb4 approaches diagonally.
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  let rules := p.legalMoves.filterMap fun (m,q) =>
    KRK.kingRule? (square "a3") (square "c4") (square "f6") m q
  rules.eraseDups.length == 4 && (KRK.selectKingManeuver? p).any fun (rule,m,_) =>
    rule == .approachDiagonal && m.to == square "b4"

-- Kc4 waits while defending Rd4. Black's king on e5 prevents a closer approach.
#guard (FEN.parse "8/8/8/2K1k3/3R4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (rule,m,_) => rule == .keepStraight && m.to == square "c4"

-- The rook is attacked and no king step from a3 can defend it.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).isNone

#guard KRK.lPattern (square "c5") (square "c4") (square "e5")
#guard !KRK.lPattern (square "c5") (square "b5") (square "e5")

-- With Black confined near h8, stepping onto the edge is disallowed.
#guard !KRK.smallRoomKingStep (square "g6") (square "h6") (square "g7") (square "h8")

end Chess.Tests
