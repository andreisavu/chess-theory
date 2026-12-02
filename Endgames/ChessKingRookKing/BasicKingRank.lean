import ChessKingRookKing.BasicRun

namespace Chess.KRK

/-- Guaranteed decrease for an approach in an unchanged room. -/
def KingRule.approachGain : KingRule → Nat
  | .approachDiagonal => 2
  | .approachStraight => 1
  | _ => 0

/-- Maximum increase for a waiting move in an unchanged room. -/
def KingRule.waitCost : KingRule → Nat
  | .keepDiagonal => 2
  | .keepStraight => 1
  | _ => 0

private theorem rule_shape {w r k rule m q} (classified : kingRule? w r k m q = some rule) :
    (rule = .approachDiagonal ∨ rule = .keepDiagonal) ↔ (w.file ≠ m.to.file ∧ w.rank ≠ m.to.rank) := by
  obtain ⟨origin,safe,small,live⟩ := kingRule_guards classified
  have diag : (w.file != m.to.file && w.rank != m.to.rank) = true ↔
      w.file ≠ m.to.file ∧ w.rank ≠ m.to.rank := by simp
  rw [← diag]
  cases direction : (w.file != m.to.file && w.rank != m.to.rank) <;>
    cases approach : ((rookDivides m.to r k || lPattern m.to r k) &&
      decide (manhattanDistance m.to (criticalSquare r k) < manhattanDistance w (criticalSquare r k))) <;>
    cases keep : (rookDivides m.to r k && decide (m.to.kingDistance r ≤ w.kingDistance r)) <;>
    simp [kingRule?, kingRuleForStatus?,origin,safe,small,live,guard,approach,keep,direction] at classified <;>
    first | contradiction | (subst rule; simp)

private theorem axis_delta (a b t : Fin 8) (step : a.val - b.val + (b.val - a.val) ≤ 1)
    (moved : a ≠ b) :
    (a.val - t.val + (t.val - a.val)) + 1 = b.val - t.val + (t.val - b.val) ∨
      a.val - t.val + (t.val - a.val) = (b.val - t.val + (t.val - b.val)) + 1 := by
  revert a b t
  decide +kernel

private theorem distance_delta {w d : Square} (t : Square)
    (step : (Piece.mk .white .king).attacksOnEmptyBoard w d = true) :
    (w.file ≠ d.file ∧ w.rank ≠ d.rank →
      manhattanDistance w t = manhattanDistance d t ∨
      manhattanDistance w t + 2 = manhattanDistance d t ∨
      manhattanDistance d t + 2 = manhattanDistance w t) ∧
    (¬(w.file ≠ d.file ∧ w.rank ≠ d.rank) →
      manhattanDistance d t ≤ manhattanDistance w t + 1) := by
  simp only [Piece.attacksOnEmptyBoard,Bool.and_eq_true,decide_eq_true_eq] at step
  obtain ⟨⟨dx,dy⟩,_⟩ := step
  constructor
  · rintro ⟨mx,my⟩
    have x := axis_delta _ _ t.file dx mx
    have y := axis_delta _ _ t.rank dy my
    change fileGap w t + 1 = fileGap d t ∨ fileGap w t = fileGap d t + 1 at x
    change rankGap w t + 1 = rankGap d t ∨ rankGap w t = rankGap d t + 1 at y
    unfold manhattanDistance
    rcases x with x | x <;> rcases y with y | y <;> omega
  · intro straight
    have le (a b t : Fin 8) (h : a.val - b.val + (b.val - a.val) ≤ 1) :
        b.val - t.val + (t.val - b.val) ≤ a.val - t.val + (t.val - a.val) + 1 := by
      revert a b t
      decide +kernel
    have x : fileGap d t ≤ fileGap w t + 1 := le _ _ _ dx
    have y : rankGap d t ≤ rankGap w t + 1 := le _ _ _ dy
    unfold manhattanDistance
    by_cases same : w.file = d.file
    · have eq : fileGap w t = fileGap d t := by simp [fileGap,same]
      omega
    · have sy : w.rank = d.rank := Classical.byContradiction (fun no => straight ⟨same,no⟩)
      have eq : rankGap w t = rankGap d t := by simp [rankGap,sy]
      omega

/-- Through any defense to a selected king maneuver, either the room
shrinks or the straight/diagonal distance budget holds at the next White turn. -/
theorem BasicRound.king_budget {p next rule} (round : BasicRound p (.king rule) next) :
    progressRank next / 15 < progressRank p / 15 ∨
      progressRank next + rule.approachGain ≤ progressRank p + rule.waitCost := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨m,q,reply,choice,legal⟩ := round.moves
  cases choice with
  | king _ found =>
    have turn := round.start.whiteTurn
    have rights := round.start.noCastling
    have step := (selected_king_step h turn rights found).2
    have shape := rule_shape (selectKingManeuver_priority h turn found).2.1
    have kept := ((selectKingManeuver_survival h turn rights found).2.2 reply next legal).2
    by_cases aligned : r.file = k.file ∨ r.rank = k.rank
    · left
      obtain ⟨file,rank⟩ := selectKingManeuver_offLines_after_reply h turn rights found reply next legal
      rw [kept.progressRank_div,h.progressRank_div]
      exact room_lt_of_aligned_to_offLines aligned file rank
    right
    have inside := selectKingManeuver_sameRoom h turn rights found
      (fun eq => aligned (.inl eq.symm)) (fun eq => aligned (.inr eq.symm)) reply next legal
    have delta := distance_delta (criticalSquare r k) step
    have approach (isApproach : rule = .approachDiagonal ∨ rule = .approachStraight) :=
      (selectKingManeuver_approachProgress_of_offLines h turn rights found isApproach
        (fun eq => aligned (.inl eq.symm)) (fun eq => aligned (.inr eq.symm)) reply next legal).2.2
    rw [criticalSquare_eq_of_sameRoom inside] at approach
    simp only [progressRank,h.pieceSquares,kept.pieceSquares,room_eq_of_sameRoom inside,
      criticalSquare_eq_of_sameRoom inside]
    cases rule with
    | approachDiagonal =>
      have moves := delta.1 (shape.mp (.inl rfl))
      have gain := approach (.inl rfl)
      simp only [KingRule.approachGain,KingRule.waitCost]
      omega
    | approachStraight =>
      have gain := approach (.inr rfl)
      simp only [KingRule.approachGain,KingRule.waitCost]
      omega
    | keepDiagonal =>
      have moves := delta.1 (shape.mp (.inr rfl))
      simp only [KingRule.approachGain,KingRule.waitCost]
      omega
    | keepStraight =>
      have moves := delta.2 (fun diag => by have impossible := shape.mpr diag; simp at impossible)
      simp only [KingRule.approachGain,KingRule.waitCost]
      omega

/-- Distance gained in the worst case when the room stays fixed.
A squeeze is handled separately because it strictly reduces the room. -/
def BasicKind.distanceGain : BasicKind → Int
  | .squeeze => 0
  | .king rule => (rule.approachGain : Int) - rule.waitCost

/-- Either a basic run shrinks the room, or its net approach gain bounds
the change in the full rank. This includes sequences with waiting moves
both before and after approaches. -/
theorem BasicRun.distance_budget {p last kinds} (run : BasicRun p kinds last) :
    progressRank last / 15 < progressRank p / 15 ∨
      (progressRank last : Int) + (kinds.map BasicKind.distanceGain).sum ≤ progressRank p := by
  induction run with
  | nil => simp
  | cons round tail ih =>
    have firstBound := round.room_bound.1
    have lastBound := tail.room_bound.1
    rcases ih with smaller | budget
    · exact .inl (Nat.lt_of_lt_of_le smaller firstBound)
    rename_i kind _
    cases kind with
    | squeeze => exact .inl (Nat.lt_of_le_of_lt lastBound (round.room_bound.2 rfl))
    | king rule =>
      rcases round.king_budget with smaller | step
      · exact .inl (Nat.lt_of_le_of_lt lastBound smaller)
      · right
        simp only [List.map_cons,List.sum_cons,BasicKind.distanceGain]
        omega

/-- A squeeze or a positive net approach gain proves strict checkpoint
progress for any number of full rounds. -/
theorem BasicRun.rank_lt_of_progress {p last kinds} (run : BasicRun p kinds last)
    (progress : .squeeze ∈ kinds ∨ 0 < (kinds.map BasicKind.distanceGain).sum) :
    progressRank last < progressRank p := by
  rcases progress with hit | gain
  · exact run.rank_lt_of_squeeze hit
  · rcases run.distance_budget with smaller | budget <;> omega

end Chess.KRK
