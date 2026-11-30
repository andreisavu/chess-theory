import ChessTheory.Position
import ChessTheory.PieceGeometry

/-! King distance and structural pawn queries. -/
namespace ChessTheory

/-- Minimum number of king steps between two squares on an empty board. -/
def Square.kingDistance (a b : Square) : Nat := max (fileGap a b) (rankGap a b)

/-- Squares one king step away, in board order. -/
def Square.neighbors (s : Square) : List Square :=
  Square.all.filter fun t => s.kingDistance t == 1

/-- All pawn squares of the given side, in board order. -/
def Board.pawns (board : Board) (color : Color) : List Square :=
  Square.all.filter fun s => board s == some ⟨color, .pawn⟩

/-- Pawns with no opposing pawn strictly ahead on their file or an adjacent file.
Friendly pawns on the same file do not affect this structural test. -/
def Board.passedPawns (board : Board) (color : Color) : List Square :=
  let enemy := board.pawns color.opponent
  (board.pawns color).filter fun pawn =>
    !enemy.any fun other =>
      fileGap pawn other ≤ 1 &&
        (if color == .white then pawn.rank < other.rank else other.rank < pawn.rank)

/-- Pawns with no friendly pawn on either adjacent file, at any rank. -/
def Board.isolatedPawns (board : Board) (color : Color) : List Square :=
  let pawns := board.pawns color
  pawns.filter fun pawn => !pawns.any (fun other => fileGap pawn other == 1)

/-- Every pawn on a file with at least two friendly pawns, including tripled pawns. -/
def Board.doubledPawns (board : Board) (color : Color) : List Square :=
  let pawns := board.pawns color
  pawns.filter fun pawn => pawns.any (fun other => other != pawn && other.file == pawn.file)

end ChessTheory
