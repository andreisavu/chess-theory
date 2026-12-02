import ChessKingRookKing.ExposureReply
import ChessKingRookKing.SelectSqueeze
import ChessKingRookKing.Squeeze

namespace Chess.KRK

private theorem divided_clear {p : Position} {w r k : Square} (h : Placement p.board w r k)
    (divides : rookDivides w r k = true) (line : RookLine) (off : line.coord k ≠ line.coord r)
    {t : Square} (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (aligned : line.coord t = line.coord r) {s : Square} (inside : s ∈ r.between t) :
    p.board s = none := by
  obtain ⟨onLine, sr, _⟩ := line.segment_interior r t aligned.symm s inside
  apply h.empty s _ sr (fun e => off (e ▸ onLine))
  intro eq
  subst s
  have between := line.segment_between r t w aligned.symm inside
  simp [rookDivides] at divides
  simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨dx, dy⟩, _⟩ := step
  unfold fileGap at dx
  unfold rankGap at dy
  cases line <;> simp only [RookLine.coord, RookLine.along] at aligned onLine between <;>
    rcases divides with (⟨_,_⟩ | ⟨_,_⟩) | ⟨_,_⟩ | ⟨_,_⟩ <;> rcases between with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

private theorem side_after_dividing_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (divides : rookDivides w r k = true) (safe : ¬rookExposed .black w r k)
    (reply : p.play m = .ok next) (line : RookLine) (off : line.coord k ≠ line.coord r) :
    SameSide (line.coord r) (line.coord k) (line.coord m.to) := by
  have blackRights (wing : CastlingSide) : p.castling.has .black wing = false := by
    cases wing <;> simp [rights, CastlingRights.has]
  have separated : w ≠ r := by rintro rfl; simpa [h.whiteRook] using h.whiteKing
  have noCapture := h.no_rook_capture turn blackRights (rookSafe_of_not_exposed separated safe)
  exact (rook_barrier_of_clear_approaches line k r turn (fun _ _ => h.onlyBlack) blackRights
    h.whiteRook off (fun _ step aligned _ inside => divided_clear h divides line off step aligned inside)
    noCapture reply).2.2

/-- A rook separating the kings still separates them after any legal reply,
even when Black starts in check along the other rook line. -/
theorem Placement.divides_after_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (divides : rookDivides w r k = true) (safe : ¬rookExposed .black w r k)
    (reply : p.play m = .ok next) : rookDivides w r m.to = true := by
  have side := side_after_dividing_reply h turn rights divides safe reply
  simp [rookDivides] at divides ⊢
  rcases divides with file | rank
  · have kept := side .file (show k.file ≠ r.file by omega)
    change SameSide r.file k.file m.to.file at kept
    unfold SameSide at kept
    exact Or.inl (by omega)
  · have kept := side .rank (show k.rank ≠ r.rank by omega)
    change SameSide r.rank k.rank m.to.rank at kept
    unfold SameSide at kept
    exact Or.inr (by omega)

/-- Once a non-exposed rook divides the kings, every legal Black reply stays
inside the same open rectangle, even when the white king blocks the opposite ray. -/
theorem Placement.sameRoom_after_dividing_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (divides : rookDivides w r k = true) (safe : ¬ rookExposed .black w r k)
    (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) (reply : p.play m = .ok next) :
    SameRoom r k m.to := by
  have side := side_after_dividing_reply h turn rights divides safe reply
  exact ⟨side .file file, side .rank rank⟩

/-- Every squeeze picked by the executable selector reaches a playable Black
turn and strictly decreases room through every legal reply. -/
theorem selectSqueeze_progress {p q : Position} {w src k : Square} {m : Move}
    (place : Placement p.board w src k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectSqueeze? p = some (m,q)) :
    p.play m = .ok q ∧ q.turn = .black ∧ q.status = .playable ∧ ∀ reply next, q.play reply = .ok next →
      SqueezeReply next w src m.to k reply.to := by
  obtain ⟨played, cond, _⟩ := selectSqueeze_optimal place turn found
  simp only [squeezeCondition, squeezeConditionForStatus, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at cond
  obtain ⟨⟨⟨⟨origin, smaller⟩, divides⟩, safe⟩, live⟩ := cond
  obtain ⟨post, black, noRights⟩ := place.after_whiteRook turn rights origin played
  obtain ⟨file, rank⟩ := off_lines_of_room_lt smaller
  refine ⟨played, black, live, ?_⟩
  intro reply next accepted
  have inside := post.sameRoom_after_dividing_reply black noRights divides safe file rank accepted
  obtain ⟨start, kept⟩ := post.start_after_nonExposed_reply black noRights safe accepted
  have decrease : room m.to reply.to < room src k := by rw [room_eq_of_sameRoom inside]; exact smaller
  exact ⟨kept, inside, decrease, start.whiteTurn, start.noCastling, start.consistent⟩

/-- After a squeeze and any legal reply the rook still separates the kings,
and White has time to protect it on the next turn. -/
theorem selectSqueeze_divides_nonExposed {p q : Position} {w src k : Square} {m : Move}
    (place : Placement p.board w src k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectSqueeze? p = some (m,q)) :
    ∀ reply next, q.play reply = .ok next →
      rookDivides w m.to reply.to = true ∧ ¬rookExposed .white w m.to reply.to := by
  obtain ⟨played,cond,_⟩ := selectSqueeze_optimal place turn found
  simp only [squeezeCondition, squeezeConditionForStatus, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at cond
  obtain ⟨⟨⟨⟨origin,_⟩,divides⟩,safe⟩,_⟩ := cond
  obtain ⟨post,black,noRights⟩ := place.after_whiteRook turn rights origin played
  intro reply next accepted
  exact ⟨post.divides_after_reply black noRights divides safe accepted,
    post.nonExposed_after_reply black noRights safe accepted⟩

/-- With the two mating branches exhausted, one round of the composite
strategy reaches a smaller-room checkpoint on every branch. -/
theorem squeezeFirst_roundProgress (fallback : Position → Move) {p q : Position}
    {w src k : Square} {m : Move} (place : Placement p.board w src k)
    (turn : p.turn = .white) (rights : p.castling = {})
    (noMate : immediateMate? p = none) (noPreparation : prepareMate? p = none)
    (found : selectSqueeze? p = some (m,q)) :
    RoundProgress .white (squeezeFirst fallback)
      (fun next => ∃ target, SqueezeReply next w src m.to k target) 1 p := by
  obtain ⟨played, black, live, all⟩ := selectSqueeze_progress place turn rights found
  have choice := squeezeFirst_plays_selected fallback noMate noPreparation found
  apply RoundProgress.step turn (choice ▸ played) black live
  intro reply next accepted
  exact .reached ⟨reply.to, all reply next accepted⟩

end Chess.KRK
