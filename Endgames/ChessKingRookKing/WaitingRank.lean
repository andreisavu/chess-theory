import ChessKingRookKing.ProgressRank
namespace Chess.KRK
/-- Every selected king maneuver starts at the White king and moves one king step. -/
theorem selected_king_step {p q : Position} {w r k rule m} (h : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (found : selectKingManeuver? p = some (rule,m,q)) :
    m.source = w ∧ (Piece.mk .white .king).attacksOnEmptyBoard w m.to = true := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority h turn found
  have origin : m.source = w := by
    by_cases atKing : m.source = w
    · exact atKing
    · simp [kingRule?, kingRuleForStatus?,guard,atKing] at classified; contradiction
  refine ⟨origin,?_⟩
  have core := Position.moveCore_of_play played
  have castle : p.castleBoard m = .error "castling unavailable or obstructed" := by
    have denied (wing : CastlingSide) : p.castling.has p.turn wing = false := by
      cases wing <;> simp [turn,rights,CastlingRights.has]
    simp [Position.castleBoard,denied]
    rfl
  cases step : (Piece.mk .white .king).attacksOnEmptyBoard w m.to
  · cases target : (p.board m.to).any (fun pc => pc.color == .white || pc.kind == .king) <;>
      cases promo : m.promotion <;> by_cases castling : fileGap w m.to = 2 <;>
      simp [Position.moveCore,turn,target,promo,castling,step,castle,origin,
        h.whiteKing,bind,Except.bind,pure,Except.pure] at core <;> contradiction
  · rfl
/-- The projected room never increases on a selected king maneuver. The full
rank can increase by at most two, the cost of one diagonal king step. -/
theorem selectKingManeuver_waitBound {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q)) :
    ∀ reply next, q.play reply = .ok next →
      progressRank next / 15 ≤ progressRank p / 15 ∧ progressRank next ≤ progressRank p + 2 := by
  intro reply next accepted
  have kept := ((selectKingManeuver_survival place turn rights found).2.2 reply next accepted).2
  rw [place.progressRank_div,kept.progressRank_div]
  by_cases aligned : r.file = k.file ∨ r.rank = k.rank
  · obtain ⟨file,rank⟩ := selectKingManeuver_offLines_after_reply place turn rights found reply next accepted
    have shrunk := room_lt_of_aligned_to_offLines aligned file rank
    have oldRoom := place.progressRank_div
    have newRoom := kept.progressRank_div
    exact ⟨Nat.le_of_lt shrunk,by omega⟩
  have inside := selectKingManeuver_sameRoom place turn rights found
    (fun e => aligned (.inl e.symm)) (fun e => aligned (.inr e.symm)) reply next accepted
  have step := (selected_king_step place turn rights found).2
  simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨dx,dy⟩,_⟩ := step
  simp only [progressRank,place.pieceSquares,kept.pieceSquares,room_eq_of_sameRoom inside,
    criticalSquare_eq_of_sameRoom inside, Nat.le_refl, true_and]
  generalize criticalSquare r k = corner
  unfold manhattanDistance fileGap rankGap at *
  omega

/-- At any later checkpoint whose room has not grown, one selected squeeze
recovers a strict gain over the original rank, however the king distances
have changed in the meantime. -/
theorem selectSqueeze_below_checkpoint {p q base : Position} {w r k m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (noLarger : progressRank p / 15 ≤ progressRank base / 15) (found : selectSqueeze? p = some (m,q)) :
    ∀ reply next, q.play reply = .ok next → progressRank next < progressRank base := by
  intro reply next accepted
  have result := (selectSqueeze_progress place turn rights found).2.2.2 reply next accepted
  have smaller := result.smaller
  have landing := result.placement.progressRank_div
  rw [place.progressRank_div] at noLarger
  omega

/-- From an off-line start the king maneuver fixes the room and critical
square throughout Black's turn. Its final rank can be read immediately. -/
theorem selectKingManeuver_replyRank {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q)) (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) :
    ∀ reply next, q.play reply = .ok next → progressRank next = progressRank q := by
  have origin := (selected_king_step place turn rights found).1
  have played := (selectKingManeuver_priority place turn found).1
  have post := (place.after_whiteKing turn rights origin played).1
  intro reply next accepted
  have inside := selectKingManeuver_sameRoom place turn rights found file rank reply next accepted
  have kept := ((selectKingManeuver_survival place turn rights found).2.2 reply next accepted).2
  simp [progressRank,post.pieceSquares,kept.pieceSquares,room_eq_of_sameRoom inside,criticalSquare_eq_of_sameRoom inside]

/-- A selected squeeze fixes its final rank as soon as the rook lands. -/
theorem selectSqueeze_replyRank {p q : Position} {w r k m} (place : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {}) (found : selectSqueeze? p = some (m,q)) :
    ∀ reply next, q.play reply = .ok next → progressRank next = progressRank q := by
  obtain ⟨played,cond,_⟩ := selectSqueeze_optimal place turn found
  simp only [squeezeCondition, squeezeConditionForStatus, Bool.and_eq_true, beq_iff_eq] at cond
  have post := (place.after_whiteRook turn rights cond.1.1.1.1 played).1
  intro reply next accepted
  have result := (selectSqueeze_progress place turn rights found).2.2.2 reply next accepted
  simp [progressRank,post.pieceSquares,result.placement.pieceSquares,room_eq_of_sameRoom result.sameRoom,
    criticalSquare_eq_of_sameRoom result.sameRoom]

end Chess.KRK
