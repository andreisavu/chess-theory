import Init

/-! Basic chess objects. Coordinates start at zero: a1 is (0, 0). -/
namespace ChessTheory

/-- The side a piece belongs to. -/
inductive Color where
  /-- White. -/
  | white
  /-- Black. -/
  | black
  deriving DecidableEq, Repr

/-- Return the other side. -/
def Color.opponent : Color → Color
  | .white => .black
  | .black => .white

@[simp] theorem Color.opponent_opponent (c : Color) : c.opponent.opponent = c := by
  cases c <;> rfl

/-- The six kinds of chess pieces. -/
inductive PieceKind where
  /-- King. -/
  | king
  /-- Queen. -/
  | queen
  /-- Rook. -/
  | rook
  /-- Bishop. -/
  | bishop
  /-- Knight. -/
  | knight
  /-- Pawn. -/
  | pawn
  deriving DecidableEq, Repr

/-- A chess piece and its side. -/
structure Piece where
  /-- The side that owns the piece. -/
  color : Color
  /-- The kind of piece. -/
  kind : PieceKind
  deriving DecidableEq, Repr

/-- A square on an eight-by-eight board. -/
structure Square where
  /-- The column, numbered from a to h starting at zero. -/
  file : Fin 8
  /-- The row, numbered from 1 to 8 starting at zero. -/
  rank : Fin 8
  deriving DecidableEq, Repr

/-- Parity of the coordinate sum; a1 has parity zero. -/
def Square.parity (s : Square) : Nat :=
  (s.file.val + s.rank.val) % 2

/-- A placement only: no legality or game-history invariant is imposed. -/
abbrev Board := Square → Option Piece

/-- A placement with no pieces. -/
def Board.empty : Board := fun _ => none

/-- Replace the occupant of one square. -/
def Board.place (b : Board) (s : Square) (p : Option Piece) : Board :=
  fun t => if t = s then p else b t

@[simp] theorem Board.place_same (b : Board) (s : Square) (p : Option Piece) :
    b.place s p s = p := by
  simp [Board.place]

theorem Board.place_other (b : Board) (s t : Square) (p : Option Piece) (h : t ≠ s) :
    b.place s p t = b t := by
  simp [Board.place, h]

end ChessTheory
