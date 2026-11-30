import Chess

/-! Board basics, piece geometry, and bishop proof assumptions. -/
namespace Chess.Tests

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
example : a1.parity = h8.parity := BishopAligned.parity_eq (by decide)
example : Board.empty a1 = none := rfl
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) a1 =
    some ⟨.white, .king⟩ := by simp
example : (Board.empty.place a1 (some ⟨.white, .king⟩)) h8 = none := by
  exact Board.place_other _ _ _ _ (by decide)


/-- info: 'Chess.BishopAligned.parity_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Chess.BishopAligned.parity_eq

/-- info: 'Chess.bishop_not_aligned_of_different_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Chess.bishop_not_aligned_of_different_parity

#guard Piece.attacksOnEmptyBoard ⟨.white, .rook⟩ (square "a1") (square "a8")
#guard !Piece.attacksOnEmptyBoard ⟨.white, .rook⟩ (square "a1") (square "b2")
#guard Piece.attacksOnEmptyBoard ⟨.white, .queen⟩ (square "d4") (square "h8")
#guard !Piece.attacksOnEmptyBoard ⟨.white, .queen⟩ (square "d4") (square "e6")
#guard Piece.attacksOnEmptyBoard ⟨.white, .knight⟩ (square "b1") (square "c3")
#guard !Piece.attacksOnEmptyBoard ⟨.white, .knight⟩ (square "b1") (square "b3")
#guard Piece.attacksOnEmptyBoard ⟨.white, .king⟩ (square "e1") (square "f2")
#guard !Piece.attacksOnEmptyBoard ⟨.white, .king⟩ (square "e1") (square "g1")
#guard Piece.attacksOnEmptyBoard ⟨.white, .pawn⟩ (square "e4") (square "d5")
#guard Piece.attacksOnEmptyBoard ⟨.black, .pawn⟩ (square "e4") (square "d3")
#guard !Piece.attacksOnEmptyBoard ⟨.white, .pawn⟩ (square "e4") (square "e5")
#guard !Piece.attacksOnEmptyBoard ⟨.black, .pawn⟩ (square "e4") (square "d5")
#guard pawnAdvance .white (square "e2") (square "e4") == some 2
#guard pawnAdvance .white (square "e3") (square "e5") == none

end Chess.Tests
