import ChessTheory

/-! Ordered sliding rays and strict interior blockers. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard (sq "h8").ray .northeast == []
#guard (sq "f6").ray .northeast == [sq "g7", sq "h8"]
#guard (sq "f6").between (sq "c3") == [sq "e5", sq "d4"]
#guard (sq "c3").between (sq "f6") == [sq "d4", sq "e5"]
#guard ((sq "c3").between (sq "d5")).isEmpty
#guard ((sq "c3").between (sq "c4")).isEmpty
#guard ((sq "c3").between (sq "c3")).isEmpty

private def pieces : Board :=
  [sq "a1", sq "c3", sq "e5", sq "h8"].foldl
    (fun board s => board.place s (some ⟨.white, .pawn⟩)) Board.empty

#guard pieces.firstOccupied (sq "a1") .northeast == some (sq "c3")
#guard pieces.firstOccupied (sq "a1") .north == none
#guard pieces.blockers (sq "a1") (sq "h8") == [sq "c3", sq "e5"]
#guard pieces.blockers (sq "h8") (sq "a1") == [sq "e5", sq "c3"]
#guard !pieces.lineClear (sq "a1") (sq "e5")
#guard pieces.lineClear (sq "a1") (sq "c3")

end ChessTheory.Tests
