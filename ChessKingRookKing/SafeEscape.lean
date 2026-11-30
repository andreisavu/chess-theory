import ChessKingRookKing.RookManeuver

namespace Chess.KRK

/-- A selected emergency escape certifies that every legal home move failed:
even the most distant home move has better priority on an eight-by-eight board. -/
theorem selectSafe_noHome {p q : Position} {w r k m} (h : Placement p.board w r k)
    (turn : p.turn = .white) (found : selectRookManeuver? p = some (.safe,m,q)) :
    ∀ n s, p.play n = .ok s → rookRule? w r k n s ≠ some .home := by
  obtain ⟨_,_,best⟩ := selectRookManeuver_priority h turn found
  intro n s played home
  have bound := best n s .home played home
  simp only [RookRule.priority, manhattanDistance, fileGap, rankGap] at bound
  have xf := n.to.file.isLt
  have yf := k.file.isLt
  have xr := n.to.rank.isLt
  have yr := k.rank.isLt
  omega

private theorem distance_after_step {k t d : Square}
    (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true) :
    k.kingDistance d ≤ t.kingDistance d + 1 := by
  simp only [Piece.attacksOnEmptyBoard, Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨dx,dy⟩,_⟩ := step
  have fx : fileGap k d ≤ fileGap t d + 1 := by unfold fileGap at *; omega
  have ry : rankGap k d ≤ rankGap t d + 1 := by unfold rankGap at *; omega
  unfold Square.kingDistance
  omega

/-- An edge escape leaves a stronger checkpoint than mere rook survival.
After every legal reply the rook is still on the new edge, either guarded
by White's king or still out of Black's immediate reach. -/
theorem selectSafe_after_reply {p q : Position} {w r k m} (h : Placement p.board w r k)
    (turn : p.turn = .white) (rights : p.castling = {})
    (found : selectRookManeuver? p = some (.safe,m,q)) :
    newEdge r m.to = true ∧ ∀ reply next, q.play reply = .ok next →
      Start next ∧ Placement next.board w m.to reply.to ∧
      ((Piece.mk .white .king).attacksOnEmptyBoard w m.to = true ∨ 1 < reply.to.kingDistance m.to) := by
  obtain ⟨played, classified, _⟩ := selectRookManeuver_priority h turn found
  have eligible : (m.source == r && (!(Piece.mk .black .king).attacksOnEmptyBoard k m.to ||
      (Piece.mk .white .king).attacksOnEmptyBoard w m.to) && q.status == .playable) = true := by
    apply Classical.byContradiction
    intro absent
    simp [rookRule?, guard, absent] at classified
    contradiction
  have escapes : (newEdge r m.to && (((Piece.mk .black .king).attacksOnEmptyBoard k m.to &&
      (Piece.mk .white .king).attacksOnEmptyBoard w m.to) || 2 < k.kingDistance m.to)) = true := by
    apply Classical.byContradiction
    intro absent
    cases home : rookHomeSquare w r k m.to <;>
      simp [rookRule?, guard, eligible, home, absent] at classified
    contradiction
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at escapes
  simp only [Bool.and_eq_true, beq_iff_eq] at eligible
  have origin := eligible.1.1
  obtain ⟨post,black,noRights⟩ := h.after_whiteRook turn rights origin played
  refine ⟨escapes.1,?_⟩
  intro reply next accepted
  obtain ⟨start, kept⟩ := (selectRookManeuver_survival h turn rights found).2.2 _ _ accepted
  refine ⟨start,kept,?_⟩
  rcases escapes.2 with guarded | far
  · exact .inl guarded.2
  · have move := Position.loneKing_step (fun _ _ occ side => post.onlyBlack occ (side.trans black))
      (fun wing => by cases wing <;> simp [black,noRights,CastlingRights.has]) accepted
    have bound := distance_after_step (d := m.to) (black ▸ move.step)
    exact .inr (by omega)

end Chess.KRK
