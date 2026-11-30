import ChessTheory

/-! Small executable regression checks, verified by Lean's kernel. -/
namespace ChessTheory.Tests

private def a1 : Square := ⟨0, 0⟩
private def h8 : Square := ⟨7, 7⟩
private def a2 : Square := ⟨0, 1⟩
private def h1 : Square := ⟨7, 0⟩
private def a8 : Square := ⟨0, 7⟩

example : BishopAligned a1 h8 := by decide
example : BishopAligned h1 a8 := by decide
example : ¬ BishopAligned a1 a1 := by decide
example : ¬ BishopAligned a1 a2 := by decide
example : a1.parity ≠ a2.parity := by decide
example : a1.parity = h8.parity := bishop_preserves_parity _ _ (by decide)
example : Board.empty a1 = none := rfl
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) a1 =
    some ⟨.white, .king⟩ := by simp
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) h8 = none := by
  exact Board.place_other _ _ _ _ (by decide)

end ChessTheory.Tests

/-- info: 'ChessTheory.bishop_preserves_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_preserves_parity

/-- info: 'ChessTheory.bishop_not_aligned_of_different_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_not_aligned_of_different_parity
