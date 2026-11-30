import ChessTheory

/-! King distance and both orientations of pawn structure. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard (sq "a1").kingDistance (sq "d5") == 4
#guard (sq "a1").kingDistance (sq "a1") == 0
#guard (sq "a1").neighbors == [sq "b1", sq "a2", sq "b2"]
#guard (sq "d4").neighbors.length == 8

private def withPawns (board : Board) (color : Color) (squares : List String) : Board :=
  squares.foldl (fun b s => b.place (sq s) (some ⟨color, .pawn⟩)) board

private def formation : Board :=
  withPawns (withPawns Board.empty .white ["a2", "a4", "a5", "d5", "e2", "h4"])
    .black ["b4", "c5", "g3", "h5"]

#guard formation.passedPawns .white == [sq "e2", sq "a4", sq "a5", sq "d5"]
#guard formation.passedPawns .black == [sq "g3", sq "c5"]
#guard formation.isolatedPawns .white == [sq "a2", sq "a4", sq "h4", sq "a5"]
#guard formation.doubledPawns .white == [sq "a2", sq "a4", sq "a5"]
#guard (Board.empty.place (sq "a2") (some ⟨.white, .rook⟩)).pawns .white == []

end ChessTheory.Tests
