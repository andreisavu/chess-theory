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

/-- Interior squares of a rook segment lie on its line and exclude both endpoints. -/
theorem RookLine.segment_interior (line : RookLine) (a b : Square)
    (aligned : line.coord a = line.coord b) (s : Square) (hs : s ∈ a.between b) :
    line.coord s = line.coord a ∧ s ≠ a ∧ s ≠ b := by
  have h := List.all_eq_true.mp (segment_on_line line a b aligned) s hs
  simpa [and_assoc] using h

/-- The coordinate varying along a rook line. -/
def RookLine.along : RookLine → Square → Fin 8
  | .rank => Square.file
  | .file => Square.rank

/-- An interior square lies strictly between the endpoints along the ray. -/
theorem RookLine.segment_between (line : RookLine) (a b s : Square)
    (aligned : line.coord a = line.coord b) (inside : s ∈ a.between b) :
    (line.along a < line.along s ∧ line.along s < line.along b) ∨
      (line.along b < line.along s ∧ line.along s < line.along a) := by
  have bounds : (a.between b).all (fun t =>
      (line.along a < line.along t && line.along t < line.along b) ||
      (line.along b < line.along t && line.along t < line.along a)) = true := by
    clear inside s
    obtain ⟨af, ar⟩ := a
    obtain ⟨bf, br⟩ := b
    cases line <;> simp only [RookLine.coord] at aligned <;> subst_vars <;> decide +revert
  simpa using List.all_eq_true.mp bounds s inside

/-- A rook attacks a distinct square on its line when the strict interior of that segment is empty. -/
theorem Board.rook_attacks_on_segment (board : Board) (color : Color) (line : RookLine)
    (a b : Square) (different : a ≠ b) (aligned : line.coord a = line.coord b)
    (rook : board a = some ⟨color, .rook⟩)
    (empty : ∀ s ∈ a.between b, board s = none) :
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
    simp [empty s hs]
  suffices geom : (Piece.mk color .rook).attacksOnEmptyBoard a b = true by
    simp [Board.attacksFrom, rook, geom, clear]
  obtain ⟨af, ar⟩ := a
  obtain ⟨bf, br⟩ := b
  cases line <;> simp only [RookLine.coord] at aligned <;> subst_vars <;>
    simp [Piece.attacksOnEmptyBoard, fileGap, rankGap] at different ⊢ <;> omega

/-- A rook attacks a distinct square on its line when every other square on the line
is empty. Either endpoint may be occupied. -/
theorem Board.rook_attacks_on_line (board : Board) (color : Color) (line : RookLine)
    (a b : Square) (different : a ≠ b) (aligned : line.coord a = line.coord b)
    (rook : board a = some ⟨color, .rook⟩)
    (empty : ∀ s, line.coord s = line.coord a → s ≠ a → s ≠ b → board s = none) :
    board.attacksFrom a b = true := by
  apply board.rook_attacks_on_segment color line a b different aligned rook
  intro s hs
  obtain ⟨onLine, neA, neB⟩ := line.segment_interior a b aligned s hs
  exact empty s onLine neA neB

end Chess
