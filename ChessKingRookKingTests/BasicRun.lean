import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.BasicRun.rank_lt_of_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRun.rank_lt_of_progress

/-- info: 'Chess.KRK.BasicRound.strategy_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.strategy_round

-- Even two diagonal waits cannot undo a squeeze between them.
example {p last : Position} (run : KRK.BasicRun p
    [.king .keepDiagonal,.squeeze,.king .keepDiagonal] last) :
    KRK.progressRank last < KRK.progressRank p :=
  run.rank_lt_of_progress (.inl (by decide))

-- From this position Kc4 waits; after ...Kf5, Kd5 takes two steps toward
-- the critical square. On this branch the second move recovers the first
-- move's cost. A straight approach would cover only that cost.
#guard (FEN.parse "8/8/8/2K1k3/3R4/8/8/8 w - - 0 1").toOption.any fun p =>
  (KRK.selectKingManeuver? p).any fun (rule,m,q) =>
    rule == .keepStraight && m.to == square "c4" &&
      (q.play ⟨square "e5",square "f5",none⟩).toOption.any fun next =>
        (KRK.selectKingManeuver? next).any fun (second,n,_) =>
          second == .approachDiagonal && n.to == square "d5"

example {p last : Position} (run : KRK.BasicRun p [.king .keepStraight,.king .approachDiagonal] last) :
    KRK.progressRank last < KRK.progressRank p :=
  run.rank_lt_of_progress (.inr (by decide))

example : ([.king .keepStraight,.king .approachStraight].map KRK.BasicKind.distanceGain).sum = 0 := by decide

end Chess.Tests
