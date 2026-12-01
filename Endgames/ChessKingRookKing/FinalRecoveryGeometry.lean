import ChessKingRookKing.HomeRecoveryGeometry
import ChessKingRookKing.HomeCoverage
import ChessKingRookKing.RookMateWitness

namespace Chess.KRK

/-- A rook on an outer file or rank, as required after an edge escape. -/
def rookOnEdge (r : Square) : Bool := r.file == 0 || r.file == 7 || r.rank == 0 || r.rank == 7

private def edgeOrigin (w r k : Square) := rookOnEdge r && !hasRookPreparation w r k

private def checkAt (w : Square) : Bool :=
  Square.all.all fun d => !nearHomeLine w d || Square.all.all fun t =>
    !admissible w d t || hasRookHome w d t || hasBasicWitness w d t ||
      hasRookPreparation w d t || !hasRecoveryHomePredecessor w d t (edgeOrigin w)

local macro "check_row" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
-- Split the finite check by the white king square.
set_option maxHeartbeats 10000000

private theorem row0 : ∀ x : Fin 8, checkAt ⟨x,0⟩ = true := by check_row
private theorem row1 : ∀ x : Fin 8, checkAt ⟨x,1⟩ = true := by check_row
private theorem row2 : ∀ x : Fin 8, checkAt ⟨x,2⟩ = true := by check_row
private theorem row3 : ∀ x : Fin 8, checkAt ⟨x,3⟩ = true := by check_row
private theorem row4 : ∀ x : Fin 8, checkAt ⟨x,4⟩ = true := by check_row
private theorem row5 : ∀ x : Fin 8, checkAt ⟨x,5⟩ = true := by check_row
private theorem row6 : ∀ x : Fin 8, checkAt ⟨x,6⟩ = true := by check_row
private theorem row7 : ∀ x : Fin 8, checkAt ⟨x,7⟩ = true := by check_row
end

private theorem checked (w : Square) : checkAt w = true := by
  obtain ⟨x,y⟩ := w
  have rows : ∀ y : Fin 8, checkAt ⟨x,y⟩ = true := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨row0 x,row1 x,row2 x,row3 x,row4 x,row5 x,row6 x,row7 x⟩
  exact rows y

/-- After bringing a rook home from an edge, four tests cannot all have
failed: home, basic play, or rook mate preparation at the landing, and
rook mate preparation before the home move. -/
theorem edge_home_has_continuation {w d t} (ok : admissible w d t = true)
    (past : hasRecoveryHomePredecessor w d t (fun r k => rookOnEdge r && !hasRookPreparation w r k) = true) :
    hasRookHome w d t = true ∨ hasBasicWitness w d t = true ∨ hasRookPreparation w d t = true := by
  have near : nearHomeLine w d = true := (Bool.and_eq_true_iff.mp past).1
  have row := List.all_eq_true.mp (checked w) d (Square.mem_all _)
  simp only [near,Bool.not_true,Bool.false_or] at row
  have cell := List.all_eq_true.mp row t (Square.mem_all _)
  change hasRecoveryHomePredecessor w d t (edgeOrigin w) = true at past
  simpa [ok,past,or_assoc] using cell

end Chess.KRK
