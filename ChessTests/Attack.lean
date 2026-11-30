import Chess

/-! Board attack and defense queries. -/
namespace Chess.Tests

-- The e2 rook cannot leave the e-file without exposing its king.
private def pinnedBoard : Board :=
  let board := Board.empty.place (square "e1") (some ⟨.white, .king⟩)
  let board := board.place (square "e2") (some ⟨.white, .rook⟩)
  let board := board.place (square "c2") (some ⟨.white, .pawn⟩)
  board.place (square "e8") (some ⟨.black, .rook⟩)

#guard pinnedBoard.attackers .white (square "c2") == [square "e2"]
#guard pinnedBoard.defenders (square "c2") == [square "e2"]
#guard pinnedBoard.defenderCount (square "c2") == 1
#guard pinnedBoard.attackerCount .black (square "c2") == 0
#guard (pinnedBoard.attackedSquares (square "e2")).contains (square "c2")
#guard !(pinnedBoard.attackedSquares (square "e2")).contains (square "b2")
#guard (pinnedBoard.attackedSquares (square "h1")).isEmpty
#guard (pinnedBoard.defenders (square "d2")).isEmpty

end Chess.Tests

/-- info: 'Chess.Board.attacked_eq_attackers_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Board.attacked_eq_attackers_nonempty
