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

/-- Once a non-exposed rook divides the kings, every legal Black reply stays
inside the same open rectangle, even when the white king blocks the opposite ray. -/
theorem Placement.sameRoom_after_dividing_reply {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (turn : p.turn = .black) (rights : p.castling = {})
    (divides : rookDivides w r k = true) (safe : ¬ rookExposed .black w r k)
    (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) (reply : p.play m = .ok next) :
    SameRoom r k m.to := by
  have blackRights (wing : CastlingSide) : p.castling.has .black wing = false := by
    cases wing <;> simp [rights, CastlingRights.has]
  have separated : w ≠ r := by rintro rfl; simpa [h.whiteRook] using h.whiteKing
  have noCapture := h.no_rook_capture turn blackRights (rookSafe_of_not_exposed separated safe)
  have side (line : RookLine) (off : line.coord k ≠ line.coord r) :=
    (rook_barrier_of_clear_approaches line k r turn (fun _ _ => h.onlyBlack) blackRights
      h.whiteRook off (fun _ step aligned _ inside => divided_clear h divides line off step aligned inside)
      noCapture reply).2.2
  exact ⟨side .file file, side .rank rank⟩

/-- Every squeeze picked by the executable selector reaches a playable Black
turn and strictly decreases room through every legal reply. -/
theorem selectSqueeze_progress {p q : Position} {w src k : Square} {m : Move}
    (place : Placement p.board w src k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectSqueeze? p = some (m,q)) :
    p.play m = .ok q ∧ q.turn = .black ∧ q.status = .playable ∧ ∀ reply next, q.play reply = .ok next →
      SqueezeReply next w src m.to k reply.to := by
  obtain ⟨played, cond, _⟩ := selectSqueeze_optimal place turn found
  simp only [squeezeCondition, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at cond
  obtain ⟨⟨⟨⟨origin, smaller⟩, divides⟩, safe⟩, live⟩ := cond
  obtain ⟨board, black, noRights⟩ := Position.whiteRook_transition played turn rights
    (origin ▸ place.whiteRook)
  rw [origin] at board
  obtain ⟨file, rank⟩ := off_lines_of_room_lt smaller
  have post : Placement q.board w m.to k := by
    have ws : w ≠ src := by rintro rfl; simpa [place.whiteKing] using place.whiteRook
    have ks : k ≠ src := by rintro rfl; simpa [place.blackKing] using place.whiteRook
    have wd : w ≠ m.to := by
      intro e
      exact Position.play_target_ne_king played (e ▸ place.whiteKing)
    have kd : k ≠ m.to := fun e => file (congrArg Square.file e)
    rw [board]
    refine ⟨?_, Board.place_same .., ?_, ?_⟩
    · simp [Board.place, ws, wd, place.whiteKing]
    · simp [Board.place, ks, kd, place.blackKing]
    · intro s sw sd sk
      by_cases old : s = src <;> simp [Board.place, sd, old, place.empty, sw, sk]; grind
  refine ⟨played, black, live, ?_⟩
  intro reply next accepted
  have inside := post.sameRoom_after_dividing_reply black noRights divides safe file rank accepted
  obtain ⟨start, kept⟩ := post.start_after_nonExposed_reply black noRights safe accepted
  have decrease : room m.to reply.to < room src k := by rw [room_eq_of_sameRoom inside]; exact smaller
  exact ⟨kept, inside, decrease, start.whiteTurn, start.noCastling, start.consistent⟩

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
