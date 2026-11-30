import Std

/-! Basic chess objects. Coordinates start at zero: a1 is (0, 0). -/
namespace ChessTheory

inductive Color where
  | white | black
  deriving DecidableEq, Repr

def Color.opponent : Color → Color
  | .white => .black
  | .black => .white

@[simp] theorem Color.opponent_opponent (c : Color) : c.opponent.opponent = c := by
  cases c <;> rfl

inductive PieceKind where
  | king | queen | rook | bishop | knight | pawn
  deriving DecidableEq, Repr

structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq, Repr

structure Square where
  file : Fin 8
  rank : Fin 8
  deriving DecidableEq, Repr

/-- Parity of the coordinate sum; a1 has parity zero. -/
def Square.parity (s : Square) : Nat :=
  (s.file.val + s.rank.val) % 2

/-- A placement only: no legality or game-history invariant is imposed. -/
abbrev Board := Square → Option Piece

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
