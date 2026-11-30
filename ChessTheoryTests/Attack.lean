import ChessTheory

/-! Board attack and defense queries. -/
namespace ChessTheory.Tests

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

-- The e2 rook cannot leave the e-file without exposing its king.
private def pinnedBoard : Board :=
  let board := Board.empty.place (sq "e1") (some ⟨.white, .king⟩)
  let board := board.place (sq "e2") (some ⟨.white, .rook⟩)
  let board := board.place (sq "c2") (some ⟨.white, .pawn⟩)
  board.place (sq "e8") (some ⟨.black, .rook⟩)

#guard pinnedBoard.attackers .white (sq "c2") == [sq "e2"]
#guard pinnedBoard.defenders (sq "c2") == [sq "e2"]
#guard pinnedBoard.defenderCount (sq "c2") == 1
#guard pinnedBoard.attackerCount .black (sq "c2") == 0
#guard (pinnedBoard.attackedSquares (sq "e2")).contains (sq "c2")
#guard !(pinnedBoard.attackedSquares (sq "e2")).contains (sq "b2")
#guard (pinnedBoard.attackedSquares (sq "h1")).isEmpty
#guard (pinnedBoard.defenders (sq "d2")).isEmpty

end ChessTheory.Tests

/-- info: 'ChessTheory.Board.attacked_eq_attackers_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ChessTheory.Board.attacked_eq_attackers_nonempty
