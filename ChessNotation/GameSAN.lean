import ChessTheory.GameState
import ChessNotation.SAN

/-! SAN input for live games. -/

namespace ChessTheory

/-- Resolve and apply SAN in a live game. -/
def GameState.playSAN (game : GameState) (token : String) : Except String (Move × GameState) := do
  game.requireLive
  let (move, _) ← SAN.play game.position token
  return (move, ← game.play move)

end ChessTheory
