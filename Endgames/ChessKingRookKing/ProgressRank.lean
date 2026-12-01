import ChessKingRookKing.StrategyStep

namespace Chess.KRK

/-- The room is the primary measure and White's distance to the critical
square is the secondary measure. That distance is at most fourteen. -/
def progressRank (p : Position) : Nat :=
  match pieceSquares? p.board with
  | some (w,r,k) => 15 * room r k + manhattanDistance w (criticalSquare r k)
  | none => 0

private theorem distance_bound (a b : Square) : manhattanDistance a b ≤ 14 := by
  unfold manhattanDistance fileGap rankGap
  omega

/-- Dividing the rank by fifteen recovers the room exactly. -/
theorem Placement.progressRank_div {p : Position} {w r k : Square} (place : Placement p.board w r k) :
    progressRank p / 15 = room r k := by
  simp only [progressRank, place.pieceSquares]
  have bound := distance_bound w (criticalSquare r k)
  omega

private theorem smaller_room {p next : Position} {w r k w' r' k' : Square}
    (before : Placement p.board w r k) (afterMove : Placement next.board w' r' k')
    (smaller : room r' k' < room r k) : progressRank next < progressRank p := by
  simp only [progressRank, before.pieceSquares, afterMove.pieceSquares]
  have bound := distance_bound w' (criticalSquare r' k')
  omega

/-- Leaving an aligned position replaces its score of fifteen by the score of a strict rectangle. -/
theorem room_lt_of_aligned_to_offLines {r k t : Square} (aligned : r.file = k.file ∨ r.rank = k.rank)
    (file : t.file ≠ r.file) (rank : t.rank ≠ r.rank) : room r t < room r k := by
  simp only [room,aligned,ite_true,ne_comm.mp file,ne_comm.mp rank,or_self,ite_false]
  change (if t.file < r.file then r.file.val else 7 - r.file.val) +
    (if t.rank < r.rank then r.rank.val else 7 - r.rank.val) < 15
  split <;> split <;> omega

/-- Every accepted reply to a selected squeeze lowers the common strategy rank. -/
theorem selectSqueeze_rank_lt {p q : Position} {w r k m} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (found : selectSqueeze? p = some (m,q)) :
    ∀ reply next, q.play reply = .ok next → progressRank next < progressRank p := by
  intro reply next accepted
  have result := (selectSqueeze_progress place turn rights found).2.2.2 reply next accepted
  exact smaller_room place result.placement result.smaller

/-- Every accepted reply to a selected king approach lowers the same rank.
When Black starts on a rook line its room score falls from fifteen; otherwise
the room stays fixed and the distance to the critical square decreases. -/
theorem selectApproach_rank_lt {p q : Position} {w r k rule m} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (found : selectKingManeuver? p = some (rule,m,q))
    (approach : rule = .approachDiagonal ∨ rule = .approachStraight) :
    ∀ reply next, q.play reply = .ok next → progressRank next < progressRank p := by
  intro reply next accepted
  have kept := ((selectKingManeuver_survival place turn rights found).2.2 reply next accepted).2
  by_cases aligned : r.file = k.file ∨ r.rank = k.rank
  · obtain ⟨file,rank⟩ := selectKingManeuver_offLines_after_reply place turn rights found reply next accepted
    exact smaller_room place kept (room_lt_of_aligned_to_offLines aligned file rank)
  obtain ⟨_,inside,closer⟩ := selectKingManeuver_approachProgress_of_offLines place turn rights found
    approach (fun eq => aligned (.inl eq.symm)) (fun eq => aligned (.inr eq.symm)) reply next accepted
  simpa [progressRank,place.pieceSquares,kept.pieceSquares,room_eq_of_sameRoom inside] using closer

/-- With the two mating rules exhausted, a squeeze or approach takes the
full strategy to a lower-ranked admissible checkpoint in one round. -/
theorem Start.squeeze_or_approach_progress {p : Position} (start : Start p) (fallback : Position → Move)
    (noMate : immediateMate? p = none) (noPrep : prepareMate? p = none)
    (available : (selectSqueeze? p).isSome = true ∨
      ∃ rule m q, selectKingManeuver? p = some (rule,m,q) ∧
        (rule = .approachDiagonal ∨ rule = .approachStraight)) :
    RoundProgress .white (strategy fallback) (fun next => Start next ∧ progressRank next < progressRank p) 1 p := by
  obtain ⟨w,r,k,place⟩ := start.pieces
  obtain ⟨m,q,played,choice,ending⟩ := start.strategyRound
  have chosen := choice fallback
  rcases ending with mate | ⟨black,live,continues⟩
  · exact .mate start.whiteTurn (chosen ▸ played) mate
  apply RoundProgress.step start.whiteTurn (chosen ▸ played) black live
  intro reply next accepted
  apply RoundProgress.reached
  refine ⟨continues reply next accepted,?_⟩
  cases squeeze : selectSqueeze? p with
  | some entry =>
    obtain ⟨move,afterMove⟩ := entry
    simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,noMate,noPrep,squeeze] at chosen
    subst move
    have same := (selectSqueeze_optimal place start.whiteTurn squeeze).1
    rw [played] at same
    cases same
    exact selectSqueeze_rank_lt place start.whiteTurn start.noCastling squeeze reply next accepted
  | none =>
    rcases available with present | ⟨rule,move,afterMove,found,approach⟩
    · simp [squeeze] at present
    simp [strategy,kingManeuverFirst,squeezeFirst,mateInTwoFirst,mateFirst,noMate,noPrep,squeeze,found] at chosen
    subst move
    have same := (selectKingManeuver_priority place start.whiteTurn found).1
    rw [played] at same
    cases same
    exact selectApproach_rank_lt place start.whiteTurn start.noCastling found approach reply next accepted

end Chess.KRK
