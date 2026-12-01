import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.three_king_rounds_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.three_king_rounds_rank_lt

/-- info: 'Chess.KRK.three_basic_rounds_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.three_basic_rounds_rank_lt

/-- info: 'Chess.KRK.BasicRound.forcesMate_from_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.forcesMate_from_landing

/-- info: 'Chess.KRK.Start.forcesMate_of_basic_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.forcesMate_of_basic_available

private def kingRound (p : Position) (white black : Move) : Option Position := do
  guard ((KRK.immediateMate? p).isNone && (KRK.prepareMate? p).isNone && (KRK.selectSqueeze? p).isNone)
  let (_,chosen,q) ← KRK.selectKingManeuver? p
  guard (chosen == white)
  (q.play black).toOption

-- The room score stays six throughout. Two rounds tie the start;
-- White's third king step leaves it two squares closer to the critical square.
#guard (FEN.parse "8/8/8/k7/8/1R6/8/K7 w - - 0 1").toOption.any fun p =>
  KRK.progressRank p == 93 &&
    (kingRound p ⟨square "a1",square "a2",none⟩ ⟨square "a5",square "a4",none⟩).any fun mid =>
      KRK.progressRank mid == 92 &&
        (kingRound mid ⟨square "a2",square "b2",none⟩ ⟨square "a4",square "a5",none⟩).any fun next =>
          KRK.progressRank next == 93 &&
            (kingRound next ⟨square "b2",square "a3",none⟩ ⟨square "a5",square "a6",none⟩).any fun last =>
              KRK.progressRank last == 91

end Chess.Tests
