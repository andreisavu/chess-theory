import ChessKingRookKing.HomeCoverage

/-! Each check concerns the current placement, a rook destination and a Black
flight square. Split the finite board by White king square to bound the size
of each kernel computation. -/
namespace Chess.KRK

private def checkedAt (w : Square) : Bool :=
  Square.all.all fun r => Square.all.all fun k =>
    !admissible w r k || hasFarEdgeEscape w r k || hasRookHome w r k

local macro "check_rank" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
-- Each declaration checks eight independent 4,096-placement rows.
set_option maxHeartbeats 10000000

private theorem rank0 : ∀ f : Fin 8, checkedAt ⟨f,0⟩ = true := by check_rank
private theorem rank1 : ∀ f : Fin 8, checkedAt ⟨f,1⟩ = true := by check_rank
private theorem rank2 : ∀ f : Fin 8, checkedAt ⟨f,2⟩ = true := by check_rank
private theorem rank3 : ∀ f : Fin 8, checkedAt ⟨f,3⟩ = true := by check_rank
private theorem rank4 : ∀ f : Fin 8, checkedAt ⟨f,4⟩ = true := by check_rank
private theorem rank5 : ∀ f : Fin 8, checkedAt ⟨f,5⟩ = true := by check_rank
private theorem rank6 : ∀ f : Fin 8, checkedAt ⟨f,6⟩ = true := by check_rank
private theorem rank7 : ∀ f : Fin 8, checkedAt ⟨f,7⟩ = true := by check_rank
end

private theorem allSquares (w : Square) : checkedAt w = true := by
  obtain ⟨f,r⟩ := w
  have allRanks : ∀ rank : Fin 8, checkedAt ⟨f,rank⟩ = true := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨rank0 f,rank1 f,rank2 f,rank3 f,rank4 f,rank5 f,rank6 f,rank7 f⟩
  exact allRanks r

/-- Every admissible White-to-move KRK position has an applicable strategy rule.
The ordered selector remains free to choose a higher-priority move. -/
theorem Start.hasStrategyMove : ∀ p, Start p → KRK.hasStrategyMove p = true := by
  apply coverage_of_remaining_triples
  intro w r k ok noEdge
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (allSquares w) r (Square.mem_all r)) k (Square.mem_all k)
  have home : hasRookHome w r k = true := by simpa [ok,noEdge] using checked
  exact coverage_of_rookHome (placement_startPosition ok 0 1)
    ((start_iff_coordinates _).mpr ⟨w,r,k,ok,Nat.zero_lt_one,Nat.zero_le _,rfl⟩) home

end Chess.KRK
