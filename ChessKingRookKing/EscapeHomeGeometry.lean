import ChessKingRookKing.HomeCoverage

namespace Chess.KRK

private def afterEscape (w d k : Square) : Bool :=
  Square.all.all fun t => !((Piece.mk .black .king).attacksOnEmptyBoard k t && admissible w d t &&
    ((Piece.mk .white .king).attacksOnEmptyBoard w d || 1 < t.kingDistance d)) || hasRookHome w d t

private def checkAt (w : Square) : Bool :=
  Square.all.all fun r => Square.all.all fun k =>
    !decide (rookExposed .white w r k) || !admissible w r k || hasRookHome w r k ||
    Square.all.all fun d => !((r.file == d.file || r.rank == d.rank) && newEdge r d) || afterEscape w d k

local macro "check_row" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
-- Each kernel check covers one white king square and the two remaining
-- pieces. Only exposed starts without a home candidate need a flight check.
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

/-- An edge escape from an exposed position without a home candidate
creates a home candidate after every admissible flight that keeps the rook
guarded or out of Black's reach. Only the current round is inspected. -/
theorem hasHome_after_exposed_escape {w r k d t : Square}
    (ok : admissible w r k = true) (exposed : rookExposed .white w r k)
    (noHome : hasRookHome w r k = false) (aligned : r.file = d.file ∨ r.rank = d.rank)
    (edge : newEdge r d = true) (step : (Piece.mk .black .king).attacksOnEmptyBoard k t = true)
    (lands : admissible w d t = true)
    (safe : (Piece.mk .white .king).attacksOnEmptyBoard w d = true ∨ 1 < t.kingDistance d) :
    hasRookHome w d t = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp (checked w) r (Square.mem_all r)) k (Square.mem_all k)
  simp only [exposed,decide_true,ok,Bool.not_true,noHome,Bool.false_or] at row
  have dest := List.all_eq_true.mp row d (Square.mem_all d)
  have axis : (r.file == d.file || r.rank == d.rank) = true := by simpa using aligned
  simp only [axis,edge,Bool.and_self,Bool.not_true,Bool.false_or] at dest
  have result := List.all_eq_true.mp dest t (Square.mem_all t)
  have kept : ((Piece.mk .white .king).attacksOnEmptyBoard w d || decide (1 < t.kingDistance d)) = true := by simpa
  simpa [step,lands,kept] using result

end Chess.KRK
