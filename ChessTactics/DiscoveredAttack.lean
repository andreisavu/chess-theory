import Chess.Move

namespace Chess

/-- A line opened by a legal move. -/
structure DiscoveredAttack where
  /-- Slider whose attack was opened. -/
  stationarySlider : Square
  /-- Square now attacked. -/
  newlyAttackedSquare : Square
  deriving Repr, DecidableEq

/-- Newly exposed attacks from stationary friendly sliders after a legal move.
Each pair gives the slider and target. Targets may be empty or occupied. -/
def Position.discoveredAttacks (pos : Position) (move : Move) :
    Except String (List DiscoveredAttack) := do
  let next ← pos.play move
  return Square.all.flatMap fun source =>
    match pos.board source with
    | some p =>
      if p.color == pos.turn && p.kind.isSlider && source != move.source &&
          next.board source == some p then
        (next.board.attackedSquares source).filterMap fun target =>
          if pos.board.attacksFrom source target then none else some ⟨source, target⟩
      else []
    | none => []

/-- Stationary sliders that give a newly opened check after a legal move. -/
def Position.discoveredCheckers (pos : Position) (move : Move) : Except String (List Square) := do
  let attacks ← pos.discoveredAttacks move
  return attacks.filterMap fun attack =>
    if pos.board attack.newlyAttackedSquare == some ⟨pos.turn.opponent, .king⟩ then some attack.stationarySlider else none

end Chess
