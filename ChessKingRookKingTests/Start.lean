import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.start_iff_of_placement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.start_iff_of_placement

private def setup (w r k : Square) : Position where
  board s := if s = w then some ⟨.white, .king⟩
    else if s = r then some ⟨.white, .rook⟩
    else if s = k then some ⟨.black, .king⟩ else none
  fullmove := 47
  halfmove := 92

private theorem material {w r k : Square} (wr : r ≠ w) (kw : k ≠ w) (kr : k ≠ r) :
    KRK.Placement (setup w r k).board w r k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [setup]
  · simp [setup, wr]
  · simp [setup, kw, kr]
  · intro s sw sr sk
    simp [setup, sw, sr, sk]

-- An attacked rook is admitted on White's turn.
example : KRK.Start (setup (square "b1") (square "c5") (square "d6")) := by
  apply (KRK.start_iff_of_placement (material (by decide) (by decide) (by decide)) rfl rfl rfl).2
  decide

-- The white king blocks the check along the a-file.
example : KRK.Start (setup (square "a4") (square "a1") (square "a8")) := by
  apply (KRK.start_iff_of_placement (material (by decide) (by decide) (by decide)) rfl rfl rfl).2
  decide

-- Moving the blocker aside leaves Black already in check on White's turn.
example : ¬ KRK.Start (setup (square "b4") (square "a1") (square "a8")) := by
  rw [KRK.start_iff_of_placement (material (by decide) (by decide) (by decide)) rfl rfl rfl]
  decide

end Chess.Tests
