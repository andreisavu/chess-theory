import ChessKingRookKing.HomeSelection

namespace Chess.KRK

private def AxisHome (w r k d : Fin 8) : Prop :=
  (r ≠ d ∧ ((w < k ∧ d.val = w.val + 1) ∨ (k < w ∧ w.val = d.val + 1))) ∨
    (r = w ∧ w = k ∧ (d.val = w.val + 1 ∨ w.val = d.val + 1))

private theorem home_axes (w r k d : Square) : rookHomeSquare w r k d = true ↔
    AxisHome w.file r.file k.file d.file ∨ AxisHome w.rank r.rank k.rank d.rank := by
  unfold rookHomeSquare
  rw [Bool.or_eq_true]
  apply or_congr <;> change (_ || _) = true ↔ _
  all_goals simp [AxisHome,and_assoc]

private theorem axis_cannot_repeat {w r k d t e : Fin 8} (first : AxisHome w r k d) (off : w ≠ k)
    (step : k.val - t.val + (t.val - k.val) ≤ 1) : ¬ AxisHome w d t e := by
  unfold AxisHome at *
  omega

private theorem axis_near {w r k d : Fin 8} (home : AxisHome w r k d) :
    d.val = w.val + 1 ∨ w.val = d.val + 1 := by unfold AxisHome at home; omega

private theorem no_third {w r k d t e u v : Fin 8} (first : AxisHome w r k d)
    (second : AxisHome w d t e) (step : t.val - u.val + (u.val - t.val) ≤ 1) :
    ¬AxisHome w e u v := by
  apply axis_cannot_repeat second _ step
  have near := axis_near first
  unfold AxisHome at second
  omega

private def HomeSlide (w r k d : Square) : Prop :=
  (AxisHome w.file r.file k.file d.file ∧ d.rank = r.rank) ∨
    (AxisHome w.rank r.rank k.rank d.rank ∧ d.file = r.file)

private theorem slide_of_selected {p q next : Position} {w r k m reply}
    (place : Placement p.board w r k) (s : Start p)
    (found : selectRookManeuver? p = some (.home,m,q)) (accepted : q.play reply = .ok next) :
    HomeSlide w r k m.to ∧ (Piece.mk .black .king).attacksOnEmptyBoard k reply.to = true := by
  obtain ⟨ray,step⟩ := selectRook_slide_and_flight place s found accepted
  have classified := (selectRookManeuver_priority place s.whiteTurn found).2.1
  have home : rookHomeSquare w r k m.to = true := by
    cases check : rookHomeSquare w r k m.to with
    | true => rfl
    | false =>
      simp [rookRule?, rookRuleForStatus?,guard,check] at classified
      repeat' split at classified
      all_goals contradiction
  refine ⟨?_,step⟩
  rcases (home_axes _ _ _ _).mp home with x | y
  · left
    exact ⟨x,by unfold AxisHome at x; omega⟩
  · right
    exact ⟨y,by unfold AxisHome at y; omega⟩

private theorem guards_after_three {w r d e v k t u : Square}
    (one : HomeSlide w r k d) (two : HomeSlide w d t e) (three : HomeSlide w e u v)
    (flight : (Piece.mk .black .king).attacksOnEmptyBoard t u = true) :
    (Piece.mk .white .king).attacksOnEmptyBoard w v = true := by
  simp only [Piece.attacksOnEmptyBoard,Bool.and_eq_true,decide_eq_true_eq] at flight ⊢
  obtain ⟨⟨dx,dy⟩,_⟩ := flight
  rcases one with ⟨a,same₁⟩ | ⟨a,same₁⟩ <;> rcases two with ⟨b,same₂⟩ | ⟨b,same₂⟩ <;>
    rcases three with ⟨c,same₃⟩ | ⟨c,same₃⟩
  all_goals first | exact False.elim (no_third a b dx c) | exact False.elim (no_third a b dy c) | skip
  all_goals
    have x := axis_near a
    have y := axis_near b
    have z := axis_near c
    unfold fileGap rankGap
    simp only [same₃,same₂,bne_iff_ne] at x y z ⊢
    omega

/-- Two home rounds already defend the rook unless the three pieces
originally shared a rank or file. Without that starting alignment, the
second home slide must be perpendicular to the first. -/
theorem two_home_rounds_guard {p q mid s last : Position} {w r k m n reply defense}
    (place : Placement p.board w r k) (start : Start p)
    (noFile : ¬(w.file = r.file ∧ w.file = k.file))
    (noRank : ¬(w.rank = r.rank ∧ w.rank = k.rank))
    (first : selectRookManeuver? p = some (.home,m,q)) (one : q.play reply = .ok mid)
    (second : selectRookManeuver? mid = some (.home,n,s)) (two : s.play defense = .ok last) :
    Start last ∧ Placement last.board w n.to defense.to ∧
      (Piece.mk .white .king).attacksOnEmptyBoard w n.to = true := by
  obtain ⟨slide₁,flight⟩ := slide_of_selected place start first one
  obtain ⟨valid,kept⟩ := (selectRookManeuver_survival place start.whiteTurn start.noCastling first).2.2 reply mid one
  have slide₂ := (slide_of_selected kept valid second two).1
  obtain ⟨ending,board⟩ := (selectRookManeuver_survival kept valid.whiteTurn valid.noCastling second).2.2 defense last two
  refine ⟨ending,board,?_⟩
  simp only [Piece.attacksOnEmptyBoard,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at flight ⊢
  obtain ⟨⟨dx,dy⟩,_⟩ := flight
  rcases slide₁ with ⟨a,_⟩ | ⟨a,_⟩ <;> rcases slide₂ with ⟨b,h⟩ | ⟨b,h⟩
  · exact False.elim (axis_cannot_repeat a (by unfold AxisHome at a; omega) dx b)
  · have x := axis_near a
    have y := axis_near b
    unfold fileGap rankGap
    rw [h]
    omega
  · have x := axis_near a
    have y := axis_near b
    unfold fileGap rankGap
    rw [h]
    omega
  · exact False.elim (axis_cannot_repeat a (by unfold AxisHome at a; omega) dy b)

/-- After three successive selected rook-home rounds the white king guards
its rook directly, in every orientation and after every legal Black defense.
The third move on a single axis is impossible, so the slides must have
brought both coordinates of the rook adjacent to its king. -/
theorem three_home_rounds_guard {p q mid s next u last : Position} {w r k m n v reply defense flight}
    (place : Placement p.board w r k) (start : Start p)
    (first : selectRookManeuver? p = some (.home,m,q)) (one : q.play reply = .ok mid)
    (second : selectRookManeuver? mid = some (.home,n,s)) (two : s.play defense = .ok next)
    (third : selectRookManeuver? next = some (.home,v,u)) (three : u.play flight = .ok last) :
    Start last ∧ Placement last.board w v.to flight.to ∧
      (Piece.mk .white .king).attacksOnEmptyBoard w v.to = true := by
  have slide₁ := (slide_of_selected place start first one).1
  obtain ⟨valid,kept⟩ := (selectRookManeuver_survival place start.whiteTurn start.noCastling first).2.2 reply mid one
  obtain ⟨slide₂,step⟩ := slide_of_selected kept valid second two
  obtain ⟨valid',kept'⟩ := (selectRookManeuver_survival kept valid.whiteTurn valid.noCastling second).2.2 defense next two
  have slide₃ := (slide_of_selected kept' valid' third three).1
  obtain ⟨ending,board⟩ := (selectRookManeuver_survival kept' valid'.whiteTurn valid'.noCastling third).2.2 flight last three
  exact ⟨ending,board,guards_after_three slide₁ slide₂ slide₃ step⟩

end Chess.KRK
