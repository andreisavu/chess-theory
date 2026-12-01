import ChessKingRookKing.BasicCandidates
import ChessKingRookKing.RookManeuver

namespace Chess.KRK

/-- Every home move ends one file or one rank from the white king. -/
def nearHomeLine (w d : Square) : Bool := fileGap w d == 1 || rankGap w d == 1

private theorem near_of_home {w r k d : Square} (home : rookHomeSquare w r k d = true) :
    nearHomeLine w d = true := by
  simp [rookHomeSquare,nearHomeLine,fileGap,rankGap] at *
  rcases home with h | h <;> change (_ || _) = true at h <;> simp at h <;> omega

/-- Geometric predecessors of a rook-home landing. Allow all aligned origins
and all adjacent flights, even if the rook would have to cross a blocker.
This overestimate suffices to exclude two home rounds at a large-room endpoint without a basic move. -/
def hasHomePredecessor (w d t : Square) (prior : Square → Square → Bool) : Bool :=
  nearHomeLine w d && t.neighbors.any fun k =>
    Square.all.any fun r => (r.file == d.file || r.rank == d.rank) && rookHomeSquare w r k d &&
      admissible w r k && prior r k

/-- Every home slide followed by a flight occurs in the backward check. -/
theorem hasHomePredecessor_of_slide {w r k d t} {prior : Square → Square → Bool}
    (ok : admissible w r k = true) (ray : r.file = d.file ∨ r.rank = d.rank)
    (home : rookHomeSquare w r k d = true) (flight : k ∈ t.neighbors)
    (earlier : prior r k = true) : hasHomePredecessor w d t prior = true := by
  simp only [hasHomePredecessor,near_of_home home,Bool.true_and,List.any_eq_true]
  exact ⟨k,flight,r,Square.mem_all _,by simp [ray,home,ok,earlier]⟩

private def checkHomePair (w : Square) : Bool :=
  Square.all.all fun d => !nearHomeLine w d || Square.all.all fun t =>
    !(3 < room d t && admissible w d t) || hasDividingKingStep w d t || hasSqueezeSlide w d t ||
      !(hasHomePredecessor w d t fun r k => hasHomePredecessor w r k fun _ _ => true)

local macro "check_row" : tactic => `(tactic|
  (simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
   repeat' apply And.intro
   all_goals decide +kernel))

section
set_option maxHeartbeats 10000000
private theorem row0 : ∀ x : Fin 8, checkHomePair ⟨x,0⟩ = true := by check_row
private theorem row1 : ∀ x : Fin 8, checkHomePair ⟨x,1⟩ = true := by check_row
private theorem row2 : ∀ x : Fin 8, checkHomePair ⟨x,2⟩ = true := by check_row
private theorem row3 : ∀ x : Fin 8, checkHomePair ⟨x,3⟩ = true := by check_row
private theorem row4 : ∀ x : Fin 8, checkHomePair ⟨x,4⟩ = true := by check_row
private theorem row5 : ∀ x : Fin 8, checkHomePair ⟨x,5⟩ = true := by check_row
private theorem row6 : ∀ x : Fin 8, checkHomePair ⟨x,6⟩ = true := by check_row
private theorem row7 : ∀ x : Fin 8, checkHomePair ⟨x,7⟩ = true := by check_row
end

/-- A large, admissible two-home landing offers a dividing king step or a squeeze. -/
theorem basic_after_home_pair {w d t : Square} (ok : admissible w d t = true) (large : 3 < room d t)
    (past : hasHomePredecessor w d t (fun r k => hasHomePredecessor w r k fun _ _ => true) = true) :
    hasDividingKingStep w d t = true ∨ hasSqueezeSlide w d t = true := by
  have checked : checkHomePair w = true := by
    obtain ⟨x,y⟩ := w
    have rows : ∀ y : Fin 8, checkHomePair ⟨x,y⟩ = true := by
      simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
      exact ⟨row0 x,row1 x,row2 x,row3 x,row4 x,row5 x,row6 x,row7 x⟩
    exact rows y
  have near : nearHomeLine w d = true := (Bool.and_eq_true_iff.mp past).1
  have row := List.all_eq_true.mp checked d (Square.mem_all _)
  simp only [near,Bool.not_true,Bool.false_or] at row
  have cell := List.all_eq_true.mp row t (Square.mem_all _)
  simpa [ok,large,past] using cell

end Chess.KRK
