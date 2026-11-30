import ChessTheory

/-! Board basics, piece geometry, and bishop proof assumptions. -/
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


/-- info: 'ChessTheory.bishop_preserves_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_preserves_parity

/-- info: 'ChessTheory.bishop_not_aligned_of_different_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.bishop_not_aligned_of_different_parity

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard Piece.attacks ⟨.white, .rook⟩ (sq "a1") (sq "a8")
#guard !Piece.attacks ⟨.white, .rook⟩ (sq "a1") (sq "b2")
#guard Piece.attacks ⟨.white, .queen⟩ (sq "d4") (sq "h8")
#guard !Piece.attacks ⟨.white, .queen⟩ (sq "d4") (sq "e6")
#guard Piece.attacks ⟨.white, .knight⟩ (sq "b1") (sq "c3")
#guard !Piece.attacks ⟨.white, .knight⟩ (sq "b1") (sq "b3")
#guard Piece.attacks ⟨.white, .king⟩ (sq "e1") (sq "f2")
#guard !Piece.attacks ⟨.white, .king⟩ (sq "e1") (sq "g1")
#guard Piece.attacks ⟨.white, .pawn⟩ (sq "e4") (sq "d5")
#guard Piece.attacks ⟨.black, .pawn⟩ (sq "e4") (sq "d3")
#guard !Piece.attacks ⟨.white, .pawn⟩ (sq "e4") (sq "e5")
#guard !Piece.attacks ⟨.black, .pawn⟩ (sq "e4") (sq "d5")
#guard pawnAdvance .white (sq "e2") (sq "e4") == some 2
#guard pawnAdvance .white (sq "e3") (sq "e5") == none

end ChessTheory.Tests
