import ChessTheory.Basic

/-! Movement geometry, independent of occupancy and king safety. -/
namespace ChessTheory

/-- Distinct squares on a common diagonal. This does not check blockers. -/
def BishopAligned (a b : Square) : Prop :=
  a ≠ b ∧
    (a.file.val + b.rank.val = b.file.val + a.rank.val ∨
     a.file.val + a.rank.val = b.file.val + b.rank.val)

instance (a b : Square) : Decidable (BishopAligned a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧
    (a.file.val + b.rank.val = b.file.val + a.rank.val ∨
     a.file.val + a.rank.val = b.file.val + b.rank.val)))

/-- A diagonal move preserves square color. -/
theorem bishop_preserves_parity (a b : Square) (h : BishopAligned a b) :
    a.parity = b.parity := by
  rcases h with ⟨_, h | h⟩
  · unfold Square.parity
    omega
  · unfold Square.parity
    omega

/-- Consequently, opposite-colored squares cannot share a bishop diagonal. -/
theorem bishop_not_aligned_of_different_parity (a b : Square)
    (h : a.parity ≠ b.parity) : ¬ BishopAligned a b := by
  intro aligned
  exact h (bishop_preserves_parity a b aligned)

end ChessTheory
