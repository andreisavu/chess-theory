import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.BasicRound.room_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.room_floor

/-- info: 'Chess.KRK.BasicRound.mate_of_small_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.mate_of_small_landing

/-- info: 'Chess.KRK.BasicRound.mate_from_small_landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRound.mate_from_small_landing

-- A guarded rook on b2 can start in a singleton room, but no completed
-- basic round lands there. The actual edge check opens a larger room;
-- Black's sole flight to b1 lets White resume king play with Kb3.
#guard (FEN.parse "8/8/8/8/8/K7/1R6/k7 w - - 0 1").toOption.any fun p =>
  let choose := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩)
  KRK.progressRank p / 15 == 2 && choose p == ⟨square "b2",square "a2",none⟩ &&
    (p.play (choose p)).toOption.any fun q => q.forcedMove.any fun (reply,next) =>
      reply.to == square "b1" && KRK.progressRank next / 15 == 8 &&
        choose next == ⟨square "a3",square "b3",none⟩

-- Score four is just outside the alignment lemma. The king on b3
-- screens Rb4 from Kb1. After Ka3+ Black can legally reach a1.
#guard (FEN.parse "8/8/8/8/1R6/1K6/8/1k6 w - - 0 1").toOption.any fun p =>
  KRK.progressRank p / 15 == 15 &&
    (p.play ⟨square "b3",square "a3",none⟩).toOption.any fun q =>
      (q.play ⟨square "b1",square "a1",none⟩).toOption.any fun next => KRK.progressRank next / 15 == 4

end Chess.Tests
