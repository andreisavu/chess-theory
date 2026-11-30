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

/-- Relocate the white king while preserving the two other pieces. -/
theorem Placement.whiteStep {b w r k d} (h : Placement b w r k) (dr : d ≠ r) (dk : d ≠ k) :
    Placement ((b.place w none).place d (some ⟨.white,.king⟩)) d r k := by
  have rw : r ≠ w := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have kw : k ≠ w := by rintro rfl; simpa [h.whiteKing] using h.blackKing
  refine ⟨Board.place_same .., ?_, ?_, ?_⟩
  · simp [Board.place, dr.symm,rw,h.whiteRook]
  · simp [Board.place, dk.symm,kw,h.blackKing]
  · intro s sd sr sk
    by_cases sw : s = w <;> simp [Board.place, sd, sw, h.empty, sr, sk]; grind

/-- A rook relocation preserves both kings and leaves every other square empty. -/
theorem Placement.rookStep {b w r k d} (h : Placement b w r k) (dw : d ≠ w) (dk : d ≠ k) :
    Placement ((b.place r none).place d (some ⟨.white,.rook⟩)) w d k := by
  have wr : w ≠ r := by rintro rfl; simpa [h.whiteKing] using h.whiteRook
  have kr : k ≠ r := by rintro rfl; simpa [h.blackKing] using h.whiteRook
  refine ⟨?_,Board.place_same ..,?_,?_⟩
  · simp [Board.place,dw.symm,wr,h.whiteKing]
  · simp [Board.place,dk.symm,kr,h.blackKing]
  · intro s sw sd sk
    by_cases old : s = r <;> simp [Board.place,sd,old,h.empty,sw,sk]; grind

end Chess.KRK
