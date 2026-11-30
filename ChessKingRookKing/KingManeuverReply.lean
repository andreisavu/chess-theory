import ChessKingRookKing.KingManeuver
import ChessKingRookKing.SqueezeReply
import ChessKingRookKing.WhiteClocks

namespace Chess.KRK

private theorem kingRule_guards {w r k rule m q} (classified : kingRule? w r k m q = some rule) :
    m.source = w ∧ ¬rookExposed .black m.to r k ∧ smallRoomKingStep w m.to r k = true ∧
      q.status = .playable := by
  have guards : (m.source == w && !decide (rookExposed .black m.to r k) &&
      smallRoomKingStep w m.to r k && q.status == .playable) = true := by
    apply Classical.byContradiction
    intro absent
    simp [kingRule?, guard, absent] at classified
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
  obtain ⟨played, classified, _⟩ := selectKingManeuver_priority place turn found
  obtain ⟨origin, safe, small, live⟩ := kingRule_guards classified
  have closer : manhattanDistance m.to (criticalSquare r k) < manhattanDistance w (criticalSquare r k) := by
    apply Classical.byContradiction
    intro stayed
    rcases approach with rfl | rfl <;>
      simp [kingRule?, origin, safe, small, live, divides, stayed, guard] at classified <;>
      split at classified <;> simp_all <;> split at classified <;> contradiction
  obtain ⟨post, black, noRights⟩ := place.after_whiteKing turn rights origin played
  intro reply next accepted
  have inside := post.sameRoom_after_dividing_reply black noRights divides safe file rank accepted
  exact ⟨(post.start_after_nonExposed_reply black noRights safe accepted).1, inside,
    (criticalSquare_eq_of_sameRoom inside).symm ▸ closer⟩

end Chess.KRK
