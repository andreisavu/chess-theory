import ChessTheory.Geometry

/-! Empty-board patterns for the remaining pieces. -/
namespace ChessTheory

/-- Absolute file separation. -/
def fileGap (a b : Square) : Nat := (a.file.val - b.file.val) + (b.file.val - a.file.val)

/-- Absolute rank separation. -/
def rankGap (a b : Square) : Nat := (a.rank.val - b.rank.val) + (b.rank.val - a.rank.val)

/-- The signed direction in which a pawn advances. -/
def Color.forward : Color → Int
  | .white => 1
  | .black => -1

/-- Attack geometry only; destination occupancy and blockers are separate. -/
def Piece.attacks (p : Piece) (a b : Square) : Bool :=
  let x := fileGap a b
  let y := rankGap a b
  match p.kind with
  | .bishop => decide (BishopAligned a b)
  | .rook => (x == 0 && y != 0) || (y == 0 && x != 0)
  | .queen => decide (BishopAligned a b) || (x == 0 && y != 0) || (y == 0 && x != 0)
  | .knight => (x == 1 && y == 2) || (x == 2 && y == 1)
  | .king => x ≤ 1 && y ≤ 1 && x + y != 0
  | .pawn => x == 1 && (Int.ofNat b.rank.val - a.rank.val) == p.color.forward

/-- Zero-based home rank for a pawn. -/
def Color.pawnRank : Color → Fin 8
  | .white => 1
  | .black => 6

/-- Zero-based home rank for the king and rooks. -/
def Color.homeRank : Color → Fin 8
  | .white => 0
  | .black => 7

/-- Number of steps in a geometrically valid pawn advance, ignoring occupancy. -/
def pawnAdvance (c : Color) (a b : Square) : Option Nat :=
  let dy := Int.ofNat b.rank.val - a.rank.val
  if a.file != b.file then none
  else if dy == c.forward then some 1
  else if a.rank == c.pawnRank && dy == 2 * c.forward then some 2
  else none

end ChessTheory
