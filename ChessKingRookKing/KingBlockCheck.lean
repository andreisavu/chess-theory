import ChessKingRookKing.KingBlockGeometry

namespace Chess.KRK

private def checkAt (r : Square) := Square.all.all (checkKingTriples r)

local macro "check_row" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
-- Split by rook square to keep each local geometric check bounded.
set_option maxHeartbeats 80000000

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

/-- The bounded large-room check holds at every rook and white king placement. -/
theorem kingTriples_checked (r w : Square) : checkKingTriples r w = true :=
  List.all_eq_true.mp (checked r) w (Square.mem_all w)

end Chess.KRK
