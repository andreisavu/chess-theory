import ChessKingRookKing.KingBlockSound
import ChessKingRookKing.KingBlockCheck

/-! The three-round decrease follows the statement of `basic_moves_3` in
[the authors' Isabelle development](https://argo.matf.bg.ac.rs/downloads/formalizations/krk-strategy.zip).
Here a round includes one selected White move and one legal Black reply.
The finite geometry check covers king-only blocks; a squeeze anywhere in
the block already gives a strict room decrease. -/

namespace Chess.KRK

/-- Every three consecutive king rounds in large rooms strictly lower the
rank, including sequences whose individual waiting estimates allow a tie. -/
theorem three_king_rounds_rank_lt {p mid next last a b c}
    (one : BasicRound p (.king a) mid) (two : BasicRound mid (.king b) next)
    (three : BasicRound next (.king c) last)
    (large : 3 < progressRank p / 15) (large' : 3 < progressRank mid / 15)
    (large'' : 3 < progressRank next / 15) : progressRank last < progressRank p := by
  obtain ⟨w,r,k,h⟩ := one.start.pieces
  by_cases aligned : r.file = k.file ∨ r.rank = k.rank
  · obtain ⟨m,q,reply,choice,legal⟩ := one.moves
    cases choice with
    | king _ selected =>
      have turn := one.start.whiteTurn
      have rights := one.start.noCastling
      have kept := ((selectKingManeuver_survival h turn rights selected).2.2 reply mid legal).2
      obtain ⟨f,t⟩ := selectKingManeuver_offLines_after_reply h turn rights selected reply mid legal
      have drop := room_lt_of_aligned_to_offLines aligned f t
      have small : progressRank mid / 15 < progressRank p / 15 := by
        simpa only [kept.progressRank_div,h.progressRank_div] using drop
      have bnd := two.room_bound.1
      have final := three.room_bound.1
      omega
  obtain ⟨file,rank⟩ := not_or.mp aligned
  have s := one.start
  have ok := ((start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  have checked := List.all_eq_true.mp (kingTriples_checked r w) k (Square.mem_all k)
  have test : kingBlockBelow (progressRank p) r 3 w k = true := by
    simpa [file,rank,ok,progressRank,h.pieceSquares] using checked
  obtain ⟨_,_,h',f',r',test'⟩ := one.kingBlock_step h large file rank test
  obtain ⟨_,_,h'',f'',r'',test''⟩ := two.kingBlock_step h' large' f' r' test'
  obtain ⟨_,_,endPlace,_,_,finish⟩ := three.kingBlock_step h'' large'' f'' r'' test''
  simpa only [progressRank,endPlace.pieceSquares] using of_decide_eq_true finish

/-- A squeeze or three consecutive king rounds suffice for a strict
drop over a three-round block that stays in large-room play. -/
theorem three_basic_rounds_rank_lt {p mid next last a b c}
    (one : BasicRound p a mid) (two : BasicRound mid b next) (three : BasicRound next c last)
    (large : 3 < progressRank p / 15) (large' : 3 < progressRank mid / 15)
    (large'' : 3 < progressRank next / 15) : progressRank last < progressRank p := by
  have run : BasicRun p [a,b,c] last := .cons one (.cons two (.cons three (.nil last)))
  cases a <;> cases b <;> cases c <;>
    first | exact three_king_rounds_rank_lt one two three large large' large'' | exact run.rank_lt_of_squeeze (by simp)

end Chess.KRK
