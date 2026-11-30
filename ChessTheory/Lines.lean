import ChessTheory.Position
import ChessTheory.PieceGeometry

/-! Ordered squares along the eight sliding directions. -/
namespace ChessTheory

/-- A unit ray direction, with north pointing toward rank eight. -/
inductive Direction where
  /-- Increasing rank. -/
  | north
  /-- Increasing file and rank. -/
  | northeast
  /-- Increasing file. -/
  | east
  /-- Increasing file and decreasing rank. -/
  | southeast
  /-- Decreasing rank. -/
  | south
  /-- Decreasing file and rank. -/
  | southwest
  /-- Decreasing file. -/
  | west
  /-- Decreasing file and increasing rank. -/
  | northwest
  deriving Repr, DecidableEq

/-- All eight directions in clockwise order, starting north. -/
def Direction.all : List Direction :=
  [.north, .northeast, .east, .southeast, .south, .southwest, .west, .northwest]

private def Direction.delta : Direction → Int × Int
  | .north => (0, 1)
  | .northeast => (1, 1)
  | .east => (1, 0)
  | .southeast => (1, -1)
  | .south => (0, -1)
  | .southwest => (-1, -1)
  | .west => (-1, 0)
  | .northwest => (-1, 1)

/-- The ray direction from the source to a distinct aligned target. -/
def Square.directionTo (source target : Square) : Option Direction :=
  if source == target then none
  else if source.file == target.file then
    some (if source.rank < target.rank then .north else .south)
  else if source.rank == target.rank then
    some (if source.file < target.file then .east else .west)
  else if decide (BishopAligned source target) then
    if source.file < target.file then
      some (if source.rank < target.rank then .northeast else .southeast)
    else some (if source.rank < target.rank then .northwest else .southwest)
  else none

/-- Squares on a ray, nearest first and excluding its origin. -/
def Square.ray (source : Square) (direction : Direction) : List Square :=
  let (dx, dy) := direction.delta
  (List.range 7).filterMap fun i =>
    let step := Int.ofNat (i + 1)
    let x := Int.ofNat source.file.val + step * dx
    let y := Int.ofNat source.rank.val + step * dy
    if x ≥ 0 && x < 8 && y ≥ 0 && y < 8 then
      some ⟨Fin.ofNat 8 x.toNat, Fin.ofNat 8 y.toNat⟩
    else none

/-- Strict interior of an aligned segment, nearest to the source first.
Returns an empty list for identical, adjacent, or unaligned endpoints. -/
def Square.between (source target : Square) : List Square :=
  match source.directionTo target with
  | none => []
  | some direction => (source.ray direction).takeWhile (· != target)

/-- Nearest occupied square on the given ray, excluding its origin. -/
def Board.firstOccupied (board : Board) (source : Square) (direction : Direction) : Option Square :=
  (source.ray direction).find? fun s => (board s).isSome

/-- Occupied interior squares on an aligned segment, nearest to the source first. -/
def Board.blockers (board : Board) (source target : Square) : List Square :=
  (source.between target).filter fun s => (board s).isSome

end ChessTheory
