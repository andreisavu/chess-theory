import Chess.Move

namespace Chess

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

/-- Stationary sliders that give a newly opened check after a legal move. -/
def Position.discoveredCheckers (pos : Position) (move : Move) : Except String (List Square) := do
  let attacks ← pos.discoveredAttacks move
  return attacks.filterMap fun (source, target) =>
    if pos.board target == some ⟨pos.turn.opponent, .king⟩ then some source else none

end Chess
