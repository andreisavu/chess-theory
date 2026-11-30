import Chess.Attack

namespace Chess.KRK

/-- Exactly the given white king, white rook and black king occupy the board.
The three occupancy requirements also exclude coincident squares. -/
structure Placement (board : Board) (wk rook bk : Square) : Prop where
  /-- White king square. -/
  whiteKing : board wk = some ⟨.white, .king⟩
  /-- White rook square. -/
  whiteRook : board rook = some ⟨.white, .rook⟩
  /-- Black king square. -/
  blackKing : board bk = some ⟨.black, .king⟩
  /-- Every other square is empty. -/
  empty : ∀ s, s ≠ wk → s ≠ rook → s ≠ bk → board s = none

/-- White's king defends its rook on any board realizing this placement when the
two squares are a king step apart. -/
theorem Placement.rook_defended {b wk rook bk} (place : Placement b wk rook bk)
    (guarded : (Piece.mk .white .king).attacksOnEmptyBoard wk rook = true) :
    b.attacksFrom wk rook = true := by
  simp [Board.attacksFrom, place.whiteKing, guarded, PieceKind.isSlider]

theorem Placement.onlyBlack {b wk rook bk} (place : Placement b wk rook bk)
    {s pc} (atSquare : b s = some pc) (side : pc.color = .black) : s = bk ∧ pc.kind = .king := by
  by_cases black : s = bk
  · subst s
    rw [place.blackKing] at atSquare
    cases atSquare
    exact ⟨rfl, rfl⟩
  by_cases white : s = wk
  · subst s
    rw [place.whiteKing] at atSquare
    cases atSquare
    contradiction
  by_cases rookSquare : s = rook
  · subst s
    rw [place.whiteRook] at atSquare
    cases atSquare
    contradiction
  rw [place.empty _ white rookSquare black] at atSquare
  contradiction

end Chess.KRK
