import Chess.Move

/-! Absolute pins and lines opened by legal moves. -/
namespace Chess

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
  (Square.all.filter (fun s => board s == some ⟨color, .king⟩)).flatMap fun king =>
    Direction.all.filterMap fun direction => do
      let pinned ← board.firstOccupied king direction
      let shield ← board pinned
      guard (shield.color == color && shield.kind != .king)
      let pinner ← board.firstOccupied pinned direction
      let slider ← board pinner
      guard (slider.color == color.opponent && slider.kind.isSlider && slider.attacksOnEmptyBoard pinner king)
      return ⟨king, pinned, pinner, direction⟩

end Chess
