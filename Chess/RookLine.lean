import Chess.Attack

/-! Rook attacks along an unobstructed rank or file. -/
namespace Chess

/-- Select whether the rook guards a rank or a file. -/
inductive RookLine where
  /-- A horizontal line. -/
  | rank
  /-- A vertical line. -/
  | file
  deriving DecidableEq

/-- The coordinate constant along the selected line. -/
def RookLine.coord : RookLine → Square → Fin 8
  | .rank => Square.rank
  | .file => Square.file

private theorem segment_on_line (line : RookLine) (a b : Square)
    (aligned : line.coord a = line.coord b) :
    (a.between b).all (fun s => line.coord s == line.coord a && s != a && s != b) = true := by
  obtain ⟨af, ar⟩ := a
  obtain ⟨bf, br⟩ := b
  cases line <;> simp only [RookLine.coord] at aligned ⊢ <;> subst_vars <;> decide +revert

/-- A rook attacks a distinct square on its line when every other square on the line
is empty. Either endpoint may be occupied. -/
theorem Board.rook_attacks_on_line (board : Board) (color : Color) (line : RookLine)
    (a b : Square) (different : a ≠ b) (aligned : line.coord a = line.coord b)
    (rook : board a = some ⟨color, .rook⟩)
    (empty : ∀ s, line.coord s = line.coord a → s ≠ a → s ≠ b → board s = none) :
    board.attacksFrom a b = true := by
  have clear : board.hasUnobstructedLine a b = true := by
    have direction : (a.directionTo b).isSome = true := by
      clear empty rook board color
      obtain ⟨af, ar⟩ := a
      obtain ⟨bf, br⟩ := b
      cases line <;> simp only [RookLine.coord] at aligned <;> subst_vars <;> decide +revert
    simp only [Board.hasUnobstructedLine, direction, Bool.true_and, Bool.not_eq_true']
    apply List.any_eq_false.mpr
    intro s hs
    have h := List.all_eq_true.mp (segment_on_line line a b aligned) s hs
    simp at h
    simp [empty s h.1.1 h.1.2 h.2]
  suffices geom : (Piece.mk color .rook).attacksOnEmptyBoard a b = true by
    simp [Board.attacksFrom, rook, geom, clear]
  obtain ⟨af, ar⟩ := a
  obtain ⟨bf, br⟩ := b
  cases line <;> simp only [RookLine.coord] at aligned <;> subst_vars <;>
    simp [Piece.attacksOnEmptyBoard, fileGap, rankGap] at different ⊢ <;> omega

end Chess
