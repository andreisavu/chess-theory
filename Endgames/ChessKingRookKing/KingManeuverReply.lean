import ChessKingRookKing.KingManeuver
import ChessKingRookKing.SqueezeReply
import ChessKingRookKing.WhiteClocks
import ChessKingRookKing.ExposureReply
import ChessKingRookKing.StartGeometry

namespace Chess.KRK

/-- Every classified king move passes the safety, small-room and playability tests. -/
theorem kingRule_guards {w r k rule m q} (classified : kingRule? w r k m q = some rule) :
    m.source = w ∧ ¬rookExposed .black m.to r k ∧ smallRoomKingStep w m.to r k = true ∧
      q.status = .playable := by
  have guards : (m.source == w && !decide (rookExposed .black m.to r k) &&
      smallRoomKingStep w m.to r k && q.status == .playable) = true := by
    apply Classical.byContradiction
    intro absent
    simp [kingRule?, kingRuleForStatus?, guard, absent] at classified
    contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at guards
  exact ⟨guards.1.1.1, guards.1.1.2, guards.1.2, guards.2⟩

/-- After any selected approach or waiting move, Black has a legal reply.
Every legal reply preserves the rook and returns the turn to an admissible
White position with the kings at the two move destinations. -/
theorem selectKingManeuver_survival {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q)) :
    p.play m = .ok q ∧ q.status = .playable ∧ ∀ reply next, q.play reply = .ok next →
      Start next ∧ Placement next.board m.to r reply.to := by
  obtain ⟨played, classified, _⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin, safe, _, live⟩ := kingRule_guards classified
  obtain ⟨post, black, noRights⟩ := place.after_whiteKing turn rights origin played
  exact ⟨played, live, fun _ _ => post.start_after_nonExposed_reply black noRights safe⟩

/-- On White's next turn the rook is within reach in the turn-dependent
distance test. It still separates the kings, or White's king guards it
directly in the exceptional L-shaped approach. -/
theorem selectKingManeuver_replyGeometry {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q)) :
    ∀ reply next, q.play reply = .ok next → ¬rookExposed .white m.to r reply.to ∧
      (rookDivides m.to r reply.to = true ∨ (Piece.mk .white .king).attacksOnEmptyBoard m.to r = true) := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin,safe,small,live⟩ := kingRule_guards classified
  obtain ⟨post,black,noRights⟩ := place.after_whiteKing turn rights origin played
  intro reply next accepted
  refine ⟨post.nonExposed_after_reply black noRights safe accepted,?_⟩
  cases divides : rookDivides m.to r k with
  | true => exact .inl (post.divides_after_reply black noRights divides safe accepted)
  | false =>
    cases pattern : lPattern m.to r k with
    | false =>
      simp [kingRule?, kingRuleForStatus?, guard, origin, safe, small, live, divides, pattern] at classified
      contradiction
    | true =>
      right
      simp [lPattern] at pattern
      rcases pattern with ⟨⟨⟨_,_⟩,same⟩,gap⟩ | ⟨⟨⟨_,_⟩,same⟩,gap⟩
      · simp [Piece.attacksOnEmptyBoard, gap, rankGap, same]
      · simp [Piece.attacksOnEmptyBoard, gap, fileGap, same]

/-- In the L formation White can screen one rook line, but Black is two
steps from that line. On the other line there is no blocker. Thus neither
boundary can be crossed in a single legal Black reply. -/
theorem Placement.sameRoom_after_lPattern {p next : Position} {w r k : Square} {m : Move}
    (h : Placement p.board w r k) (black : p.turn = .black) (rights : p.castling = {})
    (pattern : lPattern w r k = true) (safe : ¬rookExposed .black w r k)
    (reply : p.play m = .ok next) : SameRoom r k m.to := by
  have separated : w ≠ r := by rintro rfl; simpa [h.whiteRook] using h.whiteKing
  have denied (wing : CastlingSide) : p.castling.has .black wing = false := by
    cases wing <;> simp [rights, CastlingRights.has]
  have survives := h.no_rook_capture black denied (rookSafe_of_not_exposed separated safe)
  simp [lPattern, fileGap, rankGap] at pattern
  have side (line : RookLine) : SameSide (line.coord r) (line.coord k) (line.coord m.to) := by
    have off : line.coord k ≠ line.coord r := by
      cases line <;> simp only [RookLine.coord] <;> omega
    apply (rook_barrier_of_clear_approaches line k r black (fun _ _ => h.onlyBlack) denied
      h.whiteRook off ?_ survives reply).2.2
    intro t step aligned s inside
    obtain ⟨onLine,sr,_⟩ := line.segment_interior r t aligned.symm s inside
    apply h.empty s _ sr (fun eq => off (eq ▸ onLine))
    rintro rfl
    simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
    obtain ⟨⟨fileStep,rankStep⟩,_⟩ := step
    unfold fileGap at fileStep
    unfold rankGap at rankStep
    cases line <;> simp only [RookLine.coord] at aligned onLine <;> omega
  exact ⟨side .file, side .rank⟩

/-- When Black begins off the rook's rank and file, every selected king
maneuver preserves the room, including the non-dividing L formation. -/
theorem selectKingManeuver_sameRoom {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q))
    (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) :
    ∀ reply next, q.play reply = .ok next → SameRoom r k reply.to := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin,safe,small,live⟩ := kingRule_guards classified
  obtain ⟨post,black,noRights⟩ := place.after_whiteKing turn rights origin played
  intro reply next accepted
  cases divides : rookDivides m.to r k with
  | true => exact post.sameRoom_after_dividing_reply black noRights divides safe file rank accepted
  | false =>
    cases pattern : lPattern m.to r k with
    | true => exact post.sameRoom_after_lPattern black noRights pattern safe accepted
    | false =>
      simp [kingRule?, kingRuleForStatus?, guard, origin, safe, small, live, divides, pattern] at classified
      contradiction

private theorem off_lines_of_admissible_divides {w r k : Square}
    (ok : admissible w r k = true) (divides : rookDivides w r k = true) :
    k.file ≠ r.file ∧ k.rank ≠ r.rank := by
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem] at ok
  rcases ok.2 with off | inside
  · exact ⟨off.1.symm,off.2.symm⟩
  have off (line : RookLine) : line.coord k ≠ line.coord r := by
    intro eq
    have fixed := (line.segment_interior r k eq.symm w inside).1
    have between := line.segment_between r k w eq.symm inside
    simp [rookDivides] at divides
    cases line <;> simp only [RookLine.coord, RookLine.along] at eq fixed between <;> omega
  exact ⟨off .file,off .rank⟩

/-- After any selected king maneuver, every legal Black reply ends strictly
off both rook lines. This also covers a king maneuver that uncovers check. -/
theorem selectKingManeuver_offLines_after_reply {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q)) :
    ∀ reply next, q.play reply = .ok next → reply.to.file ≠ r.file ∧ reply.to.rank ≠ r.rank := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin,safe,small,live⟩ := kingRule_guards classified
  obtain ⟨post,black,noRights⟩ := place.after_whiteKing turn rights origin played
  intro reply next accepted
  cases divides : rookDivides m.to r k with
  | true =>
    obtain ⟨start,kept⟩ := post.start_after_nonExposed_reply black noRights safe accepted
    exact off_lines_of_admissible_divides
      ((start_iff_admissible kept start.whiteTurn start.noCastling start.noEnPassant).mp start).1
      (post.divides_after_reply black noRights divides safe accepted)
  | false =>
    cases pattern : lPattern m.to r k with
    | false =>
      simp [kingRule?, kingRuleForStatus?, guard, origin, safe, small, live, divides, pattern] at classified
      contradiction
    | true =>
      obtain ⟨file,rank⟩ := post.sameRoom_after_lPattern black noRights pattern safe accepted
      unfold SameSide at file rank
      exact ⟨by omega,by omega⟩

private theorem approachProgress_of_sameRoom {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q))
    (approach : rule = .approachDiagonal ∨ rule = .approachStraight)
    (stays : ∀ n next, q.play n = .ok next → SameRoom r k n.to) :
    ∀ reply next, q.play reply = .ok next →
      Start next ∧ SameRoom r k reply.to ∧
      manhattanDistance m.to (criticalSquare r reply.to) < manhattanDistance w (criticalSquare r k) := by
  obtain ⟨played, classified, _⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin, safe, small, live⟩ := kingRule_guards classified
  have closer : manhattanDistance m.to (criticalSquare r k) < manhattanDistance w (criticalSquare r k) := by
    apply Classical.byContradiction
    intro stayed
    rcases approach with rfl | rfl <;>
      simp [kingRule?, kingRuleForStatus?, origin, safe, small, live, stayed, guard] at classified <;>
      split at classified <;> simp_all <;> split at classified <;> contradiction
  obtain ⟨post, black, noRights⟩ := place.after_whiteKing turn rights origin played
  intro reply next accepted
  have inside := stays reply next accepted
  exact ⟨(post.start_after_nonExposed_reply black noRights safe accepted).1, inside,
    (criticalSquare_eq_of_sameRoom inside).symm ▸ closer⟩

/-- When a selected approach starts with Black off both rook lines, every
reply leaves the critical square fixed. The Manhattan-distance gain used to
select the move therefore still holds at White's next turn. -/
theorem selectKingManeuver_approachProgress_of_offLines {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q))
    (approach : rule = .approachDiagonal ∨ rule = .approachStraight)
    (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) :
    ∀ reply next, q.play reply = .ok next →
      Start next ∧ SameRoom r k reply.to ∧
      manhattanDistance m.to (criticalSquare r reply.to) < manhattanDistance w (criticalSquare r k) :=
  approachProgress_of_sameRoom place turn rights found approach
    (selectKingManeuver_sameRoom place turn rights found file rank)

/-- When a selected approach leaves the rook dividing the kings with Black off both rook lines, every
reply leaves the critical square fixed. The Manhattan-distance gain used to
select the move therefore still holds at White's next turn. -/
theorem selectKingManeuver_approachProgress {p q : Position} {w r k rule m}
    (place : Placement p.board w r k) (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectKingManeuver? p = some (rule,m,q))
    (approach : rule = .approachDiagonal ∨ rule = .approachStraight)
    (divides : rookDivides m.to r k = true) (file : k.file ≠ r.file) (rank : k.rank ≠ r.rank) :
    ∀ reply next, q.play reply = .ok next →
      Start next ∧ SameRoom r k reply.to ∧
      manhattanDistance m.to (criticalSquare r reply.to) < manhattanDistance w (criticalSquare r k) := by
  obtain ⟨played,classified,_⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin,safe,_,_⟩ := kingRule_guards classified
  obtain ⟨post,black,noRights⟩ := place.after_whiteKing turn rights origin played
  exact approachProgress_of_sameRoom place turn rights found approach fun _ _ =>
    post.sameRoom_after_dividing_reply black noRights divides safe file rank

end Chess.KRK
