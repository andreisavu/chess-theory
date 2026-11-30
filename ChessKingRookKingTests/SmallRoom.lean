import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.selectSqueeze_none_of_smallRoom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSqueeze_none_of_smallRoom

/-- info: 'Chess.KRK.smallRoom_two_king_rounds_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.smallRoom_two_king_rounds_return

/-- info: 'Chess.KRK.smallRoom_mate_in_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.smallRoom_mate_in_two

-- Kf7 leaves only ...Kh8. The rook can then deliver Rh6#.
#guard (FEN.parse "8/7k/5KR1/8/8/8/8/8 w - - 0 1").toOption.any fun p =>
  KRK.room (square "g6") (square "h7") == 3 && (KRK.selectSqueeze? p).isNone &&
    (KRK.selectKingManeuver? p).any fun (_,m,q) =>
      m.to == square "f7" && q.forcedMove.any fun (reply,next) =>
        reply.to == square "h8" && (next.play ⟨square "g6",square "h6",none⟩).toOption.any
          fun finish => finish.status == .checkmate .white

-- One corner square leaves no flight. A nonmating king maneuver must give
-- Black a move, so neither basic selector qualifies in this starting position.
#guard (FEN.parse "7k/6R1/8/8/8/8/8/K7 w - - 0 1").toOption.any fun p =>
  KRK.room (square "g7") (square "h8") == 2 &&
    (KRK.selectSqueeze? p).isNone && (KRK.selectKingManeuver? p).isNone

/-- info: 'Chess.KRK.selectKingManeuver_corner_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_corner_reply

-- A quarter-turn of the corner box puts the two flight squares on rank one.
example : KRK.SameRoom (square "c2") (square "a1") (square "b1") := by
  unfold KRK.SameRoom KRK.SameSide
  decide

-- Increasing the room by one admits a third square in the same strip.
example : KRK.room (square "d2") (square "a1") = 4 ∧
    KRK.SameRoom (square "d2") (square "a1") (square "c1") := by
  unfold KRK.SameRoom KRK.SameSide
  decide

/-- info: 'Chess.KRK.selectKingManeuver_corner_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_corner_placement

-- e4 is close enough when Black has just left h8. When Black starts on h7
-- it is one step closer to the rook, ruling out that same White king square.
example : square "e4" ∈ KRK.cornerKingSquares false ∧
    square "e4" ∉ KRK.cornerKingSquares true ∧
    ¬KRK.rookExposed .black (square "e4") (square "g6") (square "h8") ∧
    KRK.rookExposed .black (square "e4") (square "g6") (square "h7") := by decide

/-- info: 'Chess.KRK.smallRoom_king_mate_in_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.smallRoom_king_mate_in_five

/-- info: 'Chess.KRK.cornerPlacements_mate_in_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.cornerPlacements_mate_in_four

-- In this corner, Kf5 is the unique best king step. Ke5 is legal and
-- preserves the rook, but has lower priority. A stationary Black king
-- cannot witness the required legal reply to Kf5.
#guard (FEN.parse "8/7k/6R1/8/4K3/8/8/8 w - - 0 1").toOption.any fun p =>
  let check := KRK.uniqueKingDestination p (square "e4") (square "g6") (square "h7")
  let flight : Move := ⟨square "h7",square "h8",none⟩
  check (square "f5") flight && !check (square "e5") flight &&
    !check (square "f5") ⟨square "h7",square "h7",none⟩ &&
    (p.play ⟨square "e4",square "e5",none⟩).toOption.any fun q =>
      (q.play flight).isOk

end Chess.Tests
