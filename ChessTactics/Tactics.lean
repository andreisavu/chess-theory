import ChessTactics.Pins

/-! Observable tactical patterns, without a search for profitable continuations. -/
namespace ChessTheory

/-- Occupied opposing targets of a fork from the given square.
Returns an empty list unless at least two pieces are attacked. -/
def Board.forkTargets (board : Board) (source : Square) : List Square :=
  match board source with
  | none => []
  | some piece =>
    let targets := (board.attackedSquares source).filter fun t =>
      (board t).any (·.color == piece.color.opponent)
    if targets.length ≥ 2 then targets else []

/-- A slider lined up against two enemy pieces, with the more valuable target first. -/
structure Skewer where
  /-- The attacking slider. -/
  attacker : Square
  /-- The nearer target. -/
  front : Square
  /-- The farther target. -/
  rear : Square
  /-- The direction from attacker through both targets. -/
  direction : Direction
  deriving Repr, DecidableEq

/-- Skewer patterns from a square. The king always outranks other targets.
For other pieces the caller supplies values. The pattern alone does not guarantee gain. -/
def Board.skewers (board : Board) (source : Square) (value : PieceKind → Int) : List Skewer :=
  match board source with
  | none => []
  | some piece =>
    if !piece.kind.isSlider then [] else
      Direction.all.filterMap fun direction => do
        let front ← board.firstOccupied source direction
        let rear ← board.firstOccupied front direction
        let nearer ← board front
        let farther ← board rear
        guard (piece.attacks source front && nearer.color == piece.color.opponent &&
          farther.color == piece.color.opponent && farther.kind != .king &&
          (nearer.kind == .king || value nearer.kind > value farther.kind))
        return ⟨source, front, rear, direction⟩

/-- Stationary sliders that give a newly opened check after a legal move. -/
def Position.discoveredCheckers (pos : Position) (move : Move) : Except String (List Square) := do
  let attacks ← pos.discoveredAttacks move
  return attacks.filterMap fun (source, target) =>
    if pos.board target == some ⟨pos.turn.opponent, .king⟩ then some source else none

end ChessTheory
