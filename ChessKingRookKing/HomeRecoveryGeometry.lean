import ChessKingRookKing.HomePairGeometry

namespace Chess.KRK

/-- These two geometric witnesses certify a higher-priority basic move. -/
def hasBasicWitness (w r k : Square) : Bool :=
  (3 < room r k && hasDividingKingStep w r k) || hasSqueezeSlide w r k

/-- To reach this landing by a recovery home move, the rook must have
missed both basic witnesses, avoided immediate capture, and cleared its
own king. The backward test retains every possible Black flight. -/
def hasRecoveryHomePredecessor (w d t : Square) (prior : Square → Square → Bool) : Bool :=
  hasHomePredecessor w d t fun r k =>
    !hasBasicWitness w r k &&
      (!(Piece.mk .black .king).attacksOnEmptyBoard k d || (Piece.mk .white .king).attacksOnEmptyBoard w d) &&
      !(r.between d).contains w && prior r k

private def checkSmall (r k : Square) : Bool :=
  3 < room r k || Square.all.all fun w =>
    !(admissible w r k && hasRecoveryHomePredecessor w r k
      (fun src prev => hasRecoveryHomePredecessor w src prev fun _ _ => true))

private theorem checked (r k : Square) : checkSmall r k = true := by
  obtain ⟨x,y⟩ := r
  obtain ⟨u,v⟩ := k
  revert x y u v
  set_option maxHeartbeats 10000000 in decide +kernel

/-- Two recovery home rounds cannot land in a room of score three or
less. Only the small endpoints require enumerating possible predecessors. -/
theorem large_after_recovery_home_pair {w r k} (ok : admissible w r k = true)
    (pair : hasRecoveryHomePredecessor w r k
      (fun src prev => hasRecoveryHomePredecessor w src prev fun _ _ => true) = true) :
    3 < room r k := by
  apply Classical.byContradiction
  intro small
  have all := checked r k
  simp only [checkSmall,small,decide_false,Bool.false_or] at all
  have cell := List.all_eq_true.mp all w (Square.mem_all _)
  simp [ok,pair] at cell

end Chess.KRK
