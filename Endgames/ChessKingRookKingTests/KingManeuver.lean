import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.selectKingManeuver_priority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_priority

/-- info: 'Chess.KRK.selectKingManeuver_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_none_iff

/-- info: 'Chess.KRK.selectKingManeuver_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_survival

/-- info: 'Chess.KRK.selectKingManeuver_approachProgress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_approachProgress

/-- info: 'Chess.KRK.selectKingManeuver_replyGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_replyGeometry

/-- info: 'Chess.KRK.selectKingManeuver_approachProgress_of_offLines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_approachProgress_of_offLines

-- In the L formation Kc5 screens the rook's file, but Ke5 cannot reach
-- that file in one step. All replies stay on the same side of both walls.
#guard (FEN.parse "8/8/8/2K1k3/2R5/8/8/8 b - - 0 1").toOption.any fun p =>
  let w := square "c5"
  let r := square "c4"
  let k := square "e5"
  KRK.lPattern w r k && !KRK.rookDivides w r k && p.hasLegalMove &&
    p.legalMoves.all fun (reply,_) => (KRK.criticalSquare r reply.to == KRK.criticalSquare r k && KRK.room r reply.to == KRK.room r k)

-- All four rules have candidates. Kb4 approaches diagonally.
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  let rules := p.legalMoves.filterMap fun (m,q) =>
    KRK.kingRule? (square "a3") (square "c4") (square "f6") m q
  rules.eraseDups.length == 4 && (KRK.selectKingManeuver? p).any fun (rule,m,_) =>
    rule == .approachDiagonal && m.to == square "b4"

-- After Kb4 every reply keeps the critical square d5 and the gain from
-- five Manhattan steps (a3 to d5) to three (b4 to d5).
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (_,m,q) =>
    let r := square "c4"
    q.hasLegalMove && q.legalMoves.all fun (reply,next) =>
      let corner := KRK.criticalSquare r reply.to
      corner == square "d5" && KRK.manhattanDistance m.source corner == 5 &&
        KRK.manhattanDistance m.to corner == 3 &&
        KRK.pieceSquares? next.board == some (m.to,r,reply.to)

-- Kc4 waits while defending Rd4. Black's king on e5 prevents a closer approach.
#guard (FEN.parse "8/8/8/2K1k3/3R4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (rule,m,q) =>
    rule == .keepStraight && m.to == square "c4" && q.hasLegalMove &&
      !(q.play ⟨square "e5",square "d4",none⟩).isOk && q.legalMoves.all fun (reply,next) =>
        KRK.pieceSquares? next.board == some (m.to,square "d4",reply.to)

-- The rook is attacked and no king step from a3 can defend it.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).isNone

#guard KRK.lPattern (square "c5") (square "c4") (square "e5")
#guard !KRK.lPattern (square "c5") (square "b5") (square "e5")

-- White cannot join Black on the h-file edge.
#guard !KRK.smallRoomKingStep (square "g6") (square "h6") (square "g7") (square "h8")

-- The reference back-move test uses the starting king distance and the
-- rook's distance from the particular edge toward which White steps.
#guard KRK.smallRoomKingStep (square "e4") (square "f5") (square "g6") (square "h7")
#guard KRK.smallRoomKingStep (square "f6") (square "f7") (square "g6") (square "h8")
#guard !KRK.smallRoomKingStep (square "f6") (square "g5") (square "g6") (square "h7")
-- White can reach the eighth rank when Black is on a different edge.
#guard KRK.smallRoomKingStep (square "e7") (square "f8") (square "g6") (square "h7")

end Chess.Tests
