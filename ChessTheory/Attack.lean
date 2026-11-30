import ChessTheory.Position
import ChessTheory.PieceGeometry

/-! Attack queries on a piece placement. -/
namespace ChessTheory

/-- Whether the piece needs a clear path to attack. -/
def PieceKind.isSlider (k : PieceKind) : Bool :=
  k == .rook || k == .bishop || k == .queen

private def distance (a b : Square) : Nat := max (fileGap a b) (rankGap a b)

/-- Whether the strict interior of an aligned rank, file, or diagonal is empty. -/
def Board.lineClear (board : Board) (a b : Square) : Bool :=
  let n := distance a b
  !Square.all.any fun s =>
    distance a s != 0 && distance s b != 0 &&
    fileGap a s + fileGap s b == fileGap a b &&
    rankGap a s + rankGap s b == rankGap a b &&
    distance a s + distance s b == n && (board s).isSome

/-- Whether a side attacks a square, including defended pieces and attacks by pinned pieces. -/
def Board.attacked (board : Board) (color : Color) (target : Square) : Bool :=
  Square.all.any fun source =>
    match board source with
    | none => false
    | some p => p.color == color && p.attacks source target &&
        (!p.kind.isSlider || lineClear board source target)

/-- Whether the specified side has a king under attack. -/
def Position.inCheck (pos : Position) (color : Color) : Bool :=
  Square.all.any fun s =>
    pos.board s == some ⟨color, .king⟩ && pos.board.attacked color.opponent s

end ChessTheory
