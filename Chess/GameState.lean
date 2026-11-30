import Chess.History

/-! Live play and terminal states under the implemented rules. -/
namespace Chess

/-- A position with the repetition history observed before it. -/
structure GameState where
  /-- The current position. -/
  position : Position
  /-- Repetition keys before the current position, most recent first. -/
  prior : List RepetitionKey := []

/-- Check which board or history rule, if any, ends this game. -/
def GameState.status (game : GameState) : GameStatus :=
  game.position.gameStatus game.prior

/-- Reject moves on invalid boards and after recognized endings. -/
def GameState.requireNoRecognizedEnding (game : GameState) : Except String Unit :=
  match game.status with
  | .invalid => .error "invalid position"
  | .noRecognizedEnding => .ok ()
  | .ended ending => .error s!"game already ended by {repr ending}"

private def advance (game : GameState) (position : Position) : GameState :=
  ⟨position, game.position.repetitionKey :: game.prior⟩

/-- Apply a legal move in a live game and record the previous position. -/
def GameState.play (game : GameState) (move : Move) : Except String GameState := do
  game.requireNoRecognizedEnding
  let position ← game.position.play move
  return advance game position

/-- Reconcile the observed status with a result from a game record. -/
def GameStatus.resolve (status : GameStatus) (recorded : Option GameResult) :
    Except String GameOutcome :=
  match status with
  | .invalid => .error "invalid final position"
  | .noRecognizedEnding =>
    match recorded with
    | none => .ok .unfinished
    | some result => .ok (.finished result .unknown)
  | .ended ending =>
    if recorded == some ending.result then .ok (.finished ending.result ending.reason)
    else .error s!"recorded result contradicts {repr ending}"

/-- Claims a player could make before playing the specified legal move.
The projected board determines the thresholds even if playing the move would end the game. -/
def GameState.drawClaimsForIntendedMove (game : GameState) (move : Move) :
    Except String DrawClaims := do
  let pos := game.position
  let prior := game.prior
  if game.status != .noRecognizedEnding then
    throw "draw claims require a live game"
  let next ← pos.play move
  return next.claimThresholds (pos.repetitionKey :: prior)

end Chess
