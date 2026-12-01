import ChessKingRookKing.BasicCandidates

namespace Chess.KRK

private def checkAt (w : Square) : Bool :=
  Square.all.all fun r => Square.all.all fun k =>
    !(3 < room r k && r.file != k.file && r.rank != k.rank &&
      !decide (rookExposed .white w r k) && admissible w r k &&
      (rookDivides w r k || k.neighbors.any (lPattern w r))) ||
        hasDividingKingStep w r k || hasSqueezeSlide w r k

local macro "check_row" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
-- Split by White king square to keep each local geometric check bounded.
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

/-- At a larger-room checkpoint, a dividing rook or a preceding L-pattern
guarantees a basic candidate when the rook is within reach and Black is off
both rook lines. The finite test examines moves and single flight witnesses. -/
theorem largeRoom_basic_candidate {w r k : Square} (large : 3 < room r k)
    (file : r.file ≠ k.file) (rank : r.rank ≠ k.rank) (safe : ¬rookExposed .white w r k)
    (ok : admissible w r k = true)
    (shape : rookDivides w r k = true ∨ k.neighbors.any (lPattern w r) = true) :
    hasDividingKingStep w r k = true ∨ hasSqueezeSlide w r k = true := by
  have row := List.all_eq_true.mp (List.all_eq_true.mp (checked w) r (Square.mem_all r)) k (Square.mem_all k)
  have formed : (rookDivides w r k || k.neighbors.any (lPattern w r)) = true := by simpa using shape
  simpa [large,file,rank,safe,ok,formed] using row

end Chess.KRK
