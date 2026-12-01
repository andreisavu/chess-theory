import ChessKingRookKing.HomeRecoveryGeometry
import ChessKingRookKing.HomeCoverage

namespace Chess.KRK

private def atEdge (d : Square) :=
  d.file == 0 || d.file == 7 || d.rank == 0 || d.rank == 7

private def possibleEscape (w d t : Square) :=
  ((Piece.mk .white .king).attacksOnEmptyBoard w d || 1 < t.kingDistance d) &&
    t.neighbors.any fun k => Square.all.any fun r =>
      (r.file == d.file || r.rank == d.rank) && newEdge r d && admissible w r k && !hasRookHome w r k

private def checkAt (w : Square) : Bool :=
  Square.all.all fun d => !atEdge d || Square.all.all fun t =>
    !admissible w d t || hasRookHome w d t || hasBasicWitness w d t || !possibleEscape w d t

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

/-- Every admissible landing of a selected edge escape has a home or basic
witness. The backward check allows every aligned origin without a home
candidate and every adjacent Black reply that preserves rook safety. -/
theorem home_or_basic_after_escape {w r k d t : Square}
    (ok : admissible w r k = true) (noHome : hasRookHome w r k = false)
    (ray : r.file = d.file ∨ r.rank = d.rank) (edge : newEdge r d = true)
    (flight : k ∈ t.neighbors) (lands : admissible w d t = true)
    (safe : (Piece.mk .white .king).attacksOnEmptyBoard w d = true ∨ 1 < t.kingDistance d) :
    hasRookHome w d t = true ∨ hasBasicWitness w d t = true := by
  have onEdge : atEdge d = true := by simp [newEdge,atEdge] at *; grind
  have possible : possibleEscape w d t = true := by
    simp only [possibleEscape,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨safe,k,flight,r,Square.mem_all _,by simp [ray,edge,ok,noHome]⟩
  have row := List.all_eq_true.mp (checked w) d (Square.mem_all _)
  simp only [onEdge,Bool.not_true,Bool.false_or] at row
  have cell := List.all_eq_true.mp row t (Square.mem_all _)
  simpa [lands,possible] using cell

end Chess.KRK
