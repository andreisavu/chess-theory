import Chess.GameState
import ChessNotation.SAN

/-! SAN input for live games. -/

namespace Chess

/-- Resolve and apply SAN in a live game. -/
def GameState.playSAN (game : GameState) (token : String) : Except String (Move × GameState) := do
  game.requireNoRecognizedEnding
  let (move, _) ← SAN.play game.position token
  return (move, ← game.play move)

end Chess
