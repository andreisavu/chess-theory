import ChessTheory.Move

/-! Absolute pins and lines opened by legal moves. -/
namespace ChessTheory

/-- A friendly piece shielding its king from an enemy slider. -/
structure AbsolutePin where
  /-- The shielded king. -/
  king : Square
  /-- The friendly piece between king and enemy slider. -/
  pinned : Square
  /-- The enemy slider at the far end of the pin. -/
  pinner : Square
  /-- Direction from the king toward the pinner. -/
  direction : Direction
  deriving Repr, DecidableEq

/-- Absolute pins for a side. A pinned piece may still move along the pin line. -/
def Board.absolutePins (board : Board) (color : Color) : List AbsolutePin :=
  let directions : List Direction :=
    [.north, .northeast, .east, .southeast, .south, .southwest, .west, .northwest]
  (Square.all.filter (fun s => board s == some ⟨color, .king⟩)).flatMap fun king =>
    directions.filterMap fun direction => do
      let pinned ← board.firstOccupied king direction
      let shield ← board pinned
      guard (shield.color == color && shield.kind != .king)
      let pinner ← board.firstOccupied pinned direction
      let slider ← board pinner
      guard (slider.color == color.opponent && slider.kind.isSlider && slider.attacks pinner king)
      return ⟨king, pinned, pinner, direction⟩

/-- Newly exposed attacks from stationary friendly sliders after a legal move.
Each pair gives the slider and target. Targets may be empty or occupied. -/
def Position.discoveredAttacks (pos : Position) (move : Move) :
    Except String (List (Square × Square)) := do
  let next ← pos.play move
  return Square.all.flatMap fun source =>
    match pos.board source with
    | some p =>
      if p.color == pos.turn && p.kind.isSlider && source != move.source &&
          next.board source == some p then
        (next.board.attackedSquares source).filterMap fun target =>
          if pos.board.attacksFrom source target then none else some (source, target)
      else []
    | none => []

end ChessTheory
