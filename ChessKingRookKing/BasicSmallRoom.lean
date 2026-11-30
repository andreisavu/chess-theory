import ChessKingRookKing.BasicRun
import ChessKingRookKing.SmallSqueezeMate

namespace Chess.KRK

private theorem aligned_flight_geometry (r t : Square) (small : room r t ≤ 3) (k : Square)
    (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (aligned : r.file = k.file ∨ r.rank = k.rank) :
    r = k ∨ (r.between k).all (fun w => (Piece.mk .white .king).attacksOnEmptyBoard w k) = true := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := t
  obtain ⟨a,b⟩ := k
  revert a b
  revert x y u v
  decide +kernel

/-- A legal Black flight into a small box with an unchanged rook cannot
start on a rook line that was screened on White's preceding turn. Every
potential screen on such a short line would put the kings next to each other. -/
theorem off_lines_before_small_flight {w r k t : Square} (ok : admissible w r k = true)
    (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true) (small : room r t ≤ 3) :
    k.file ≠ r.file ∧ k.rank ≠ r.rank := by
  simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true',
    List.contains_iff_mem] at ok
  rcases ok.2 with off | screen
  · exact ⟨off.1.symm,off.2.symm⟩
  have impossible (aligned : r.file = k.file ∨ r.rank = k.rank) : False := by
    rcases aligned_flight_geometry r t small k step aligned with same | short
    · exact ok.1.1.2 same
    · have adjacent := List.all_eq_true.mp short w screen
      exact Bool.noConfusion (ok.1.2.symm.trans adjacent)
  exact ⟨fun eq => impossible (.inl eq.symm),fun eq => impossible (.inr eq.symm)⟩

/-- If a selected king round ends in a small room, the room already had
that same score at its beginning. The screening exception cannot shrink
a larger room directly into the corner finish. -/
theorem king_small_landing_room {p q next : Position} {w r k rule m reply}
    (s : Start p) (h : Placement p.board w r k) (found : selectKingManeuver? p = some (rule,m,q))
    (legal : q.play reply = .ok next) (small : room r reply.to ≤ 3) : room r reply.to = room r k := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority h s.whiteTurn found
  have origin := (kingRule_guards classified).1
  obtain ⟨post,black,rights⟩ := h.after_whiteKing s.whiteTurn s.noCastling origin played
  have replyStep := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
    (fun wing => by cases wing <;> simp [black,rights,CastlingRights.has]) legal
  have ok := ((start_iff_admissible h s.whiteTurn s.noCastling s.noEnPassant).mp s).1
  obtain ⟨file,rank⟩ := off_lines_before_small_flight ok (black ▸ replyStep.step) small
  exact room_eq_of_sameRoom (selectKingManeuver_sameRoom h s.whiteTurn s.noCastling found file rank reply next legal)

/-- Every completed basic round leaves at least a one-by-two room, including
king moves from positions where the white king initially screened the rook. -/
theorem BasicRound.room_floor {p next kind} (round : BasicRound p kind next) :
    3 ≤ progressRank next / 15 := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  have turn := round.start.whiteTurn
  have rights := round.start.noCastling
  cases choice with
  | squeeze found =>
    have result := (selectSqueeze_progress h turn rights found).2.2.2 reply next legal
    rw [result.placement.progressRank_div,room_eq_of_sameRoom result.sameRoom]
    exact (selectSqueeze_room_lower_bound h turn rights found).1
  | king _ found =>
    have kept := ((selectKingManeuver_survival h turn rights found).2.2 reply next legal).2
    rw [kept.progressRank_div]
    by_cases small : room r reply.to ≤ 3
    · have eq := king_small_landing_room round.start h found legal small
      have three := (selectKingManeuver_smallRoom_reply h turn rights (eq ▸ small) found).1
      omega
    · omega

/-- Any basic round whose endpoint has room score at most three guarantees
mate within six White moves from the round's start, against every defense.
The observed reply witnesses the box size; White need not count on Black
actually choosing that reply. -/
theorem BasicRound.mate_of_small_landing {p next kind} (round : BasicRound p kind next)
    (small : progressRank next / 15 ≤ 3) (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 6 p := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  have turn := round.start.whiteTurn
  have rights := round.start.noCastling
  cases choice with
  | squeeze found =>
    have result := (selectSqueeze_progress h turn rights found).2.2.2 reply next legal
    rw [result.placement.progressRank_div,room_eq_of_sameRoom result.sameRoom] at small
    exact smallSqueeze_mate_in_six round.start h found small fallback
  | king _ found =>
    have kept := ((selectKingManeuver_survival h turn rights found).2.2 reply next legal).2
    rw [kept.progressRank_div] at small
    have eq := king_small_landing_room round.start h found legal small
    exact extend_budget 1 (smallRoom_king_mate_in_five round.start h (eq ▸ small) found fallback)

/-- Once a basic round has actually reached the small-room checkpoint,
the remaining budget is at most five White moves. -/
theorem BasicRound.mate_from_small_landing {p next kind} (round : BasicRound p kind next)
    (small : progressRank next / 15 ≤ 3) (fallback : Position → Move) :
    RoundProgress .white (strategy fallback) (fun _ => False) 5 next := by
  have win := round.mate_of_small_landing small fallback
  obtain ⟨_,q,reply,played,_,live,legal⟩ := round.strategy_round fallback
  cases win with
  | reached done => contradiction
  | mate _ first ending =>
    rw [played] at first
    cases first
    simp [live] at ending
  | step _ first _ _ all =>
    rw [played] at first
    cases first
    exact all reply next legal

end Chess.KRK
