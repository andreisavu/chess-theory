import Chess

/-! Ordered sliding rays and strict interior blockers. -/
namespace Chess.Tests

#guard (square "h8").ray .northeast == []
#guard (square "f6").ray .northeast == [square "g7", square "h8"]
#guard (square "f6").between (square "c3") == [square "e5", square "d4"]
#guard (square "c3").between (square "f6") == [square "d4", square "e5"]
#guard ((square "c3").between (square "d5")).isEmpty
#guard ((square "c3").between (square "c4")).isEmpty
#guard ((square "c3").between (square "c3")).isEmpty

private def pieces : Board :=
  [square "a1", square "c3", square "e5", square "h8"].foldl
    (fun board s => board.place s (some ⟨.white, .pawn⟩)) Board.empty

#guard pieces.firstOccupied (square "a1") .northeast == some (square "c3")
#guard pieces.firstOccupied (square "a1") .north == none
#guard pieces.blockers (square "a1") (square "h8") == [square "c3", square "e5"]
#guard pieces.blockers (square "h8") (square "a1") == [square "e5", square "c3"]
#guard !pieces.hasUnobstructedLine (square "a1") (square "e5")
#guard pieces.hasUnobstructedLine (square "a1") (square "c3")

#guard !Board.empty.hasUnobstructedLine (square "a1") (square "b3")
#guard !Board.empty.hasUnobstructedLine (square "a1") (square "a1")

end Chess.Tests
