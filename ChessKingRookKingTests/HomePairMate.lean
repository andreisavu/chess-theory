import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.two_home_rounds_large_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.two_home_rounds_large_mate

/-- info: 'Chess.KRK.RecoveryRound.two_home_mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.RecoveryRound.two_home_mate

-- One home move does not suffice: after Rb4 Kc3 the room is large
-- and the full strategy still plays Rb2. All replies now allow basic play.
#guard (FEN.parse "8/8/8/8/R7/3k4/8/K7 w - - 0 1").toOption.any fun p =>
  let choose := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩)
  (KRK.selectSqueeze? p).isNone && (KRK.selectKingManeuver? p).isNone &&
    (KRK.selectRookManeuver? p).any fun (first,m,q) =>
      first == .home && m == choose p && m.to == square "b4" &&
      (q.play ⟨square "d3",square "c3",none⟩).toOption.any fun mid =>
        3 < KRK.progressRank mid / 15 && (KRK.selectSqueeze? mid).isNone &&
          (KRK.selectKingManeuver? mid).isNone && (KRK.selectRookManeuver? mid).any fun (second,n,after) =>
            second == .home && n == choose mid && n.to == square "b2" && after.hasLegalMove &&
              after.legalMoves.all fun (_,last) =>
                3 < KRK.progressRank last / 15 &&
                  ((KRK.selectSqueeze? last).isSome || (KRK.selectKingManeuver? last).isSome)

-- Removing the room cutoff fails for the rook selector. Two selected
-- home slides can leave Ka3 and Rb2 against Ka1, where recovery is needed.
-- The full strategy chooses the king instead on both turns (Ka2 and Kb3).
#guard (FEN.parse "8/8/8/8/8/K7/2k5/R7 w - - 0 1").toOption.any fun p =>
  let choose := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩)
  choose p == ⟨square "a3",square "a2",none⟩ && (KRK.selectRookManeuver? p).any fun (first,m,q) =>
    first == .home && m.to == square "a2" &&
      (q.play ⟨square "c2",square "b1",none⟩).toOption.any fun mid =>
        choose mid == ⟨square "a3",square "b3",none⟩ && (KRK.selectRookManeuver? mid).any fun (second,n,after) =>
          second == .home && n.to == square "b2" &&
            (after.play ⟨square "b1",square "a1",none⟩).toOption.any fun last =>
              KRK.progressRank last / 15 == 2 && (KRK.selectSqueeze? last).isNone &&
                (KRK.selectKingManeuver? last).isNone

end Chess.Tests
