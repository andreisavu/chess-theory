import Chess

/-! King distance and both orientations of pawn structure. -/
namespace Chess.Tests

#guard (square "a1").kingDistance (square "d5") == 4
#guard (square "a1").kingDistance (square "a1") == 0
#guard (square "a1").neighbors == [square "b1", square "a2", square "b2"]
#guard (square "d4").neighbors.length == 8

private def withPawns (board : Board) (color : Color) (squares : List Square) : Board :=
  squares.foldl (fun b s => b.place s (some ⟨color, .pawn⟩)) board

private def formation : Board :=
  withPawns (withPawns Board.empty .white [ square "a2", square "a4", square "a5", square "d5", square "e2", square "h4"])
    .black [ square "b4", square "c5", square "g3", square "h5"]

#guard formation.passedPawns .white == [square "e2", square "a4", square "a5", square "d5"]
#guard formation.passedPawns .black == [square "g3", square "c5"]
#guard formation.isolatedPawns .white == [square "a2", square "a4", square "h4", square "a5"]
#guard formation.doubledPawns .white == [square "a2", square "a4", square "a5"]
#guard (Board.empty.place (square "a2") (some ⟨.white, .rook⟩)).pawns .white == []

end Chess.Tests
