import ChessTheory.History
import ChessTheory.SAN

/-! Live play and terminal states under the implemented rules. -/
namespace ChessTheory

/-- An ending established by the board or observed history. -/
inductive GameEnding where
  /-- The given side delivered checkmate. -/
  | checkmate (winner : Color)
  /-- The side to move has no legal move and is outside check. -/
  | stalemate
  /-- An automatic draw rule has taken effect. -/
  | automaticDraw (rule : AutomaticDraw)
  deriving Repr, DecidableEq

/-- The game result implied by an established ending. -/
def GameEnding.result : GameEnding → GameResult
  | .checkmate winner => .win winner
  | .stalemate | .automaticDraw _ => .draw

/-- The record's end reason implied by an established ending. -/
def GameEnding.reason : GameEnding → EndReason
  | .checkmate _ => .checkmate
  | .stalemate => .stalemate
  | .automaticDraw rule => .automaticDraw rule

/-- The status of a game under rules decidable from the board and observed history. -/
inductive GameStatus where
  /-- The position violates the local validity contract. -/
  | invalid
  /-- The game can continue. -/
  | live
  /-- The board or observed history determines the result. -/
  | ended (ending : GameEnding)
  deriving Repr, DecidableEq

/-- A position with the repetition history observed before it. -/
structure GameState where
  /-- The current position. -/
  position : Position
  /-- Repetition keys before the current position, most recent first. -/
  prior : List RepetitionKey := []

/-- Check which board or history rule, if any, ends this game. -/
def GameState.status (game : GameState) : GameStatus :=
  match game.position.status with
  | .invalid => .invalid
  | .checkmate winner => .ended (.checkmate winner)
  | .stalemate => .ended .stalemate
  | .playable =>
    match game.position.automaticDraw game.prior with
    | some rule => .ended (.automaticDraw rule)
    | none => .live

/-- Reject moves on invalid boards and after recognized endings. -/
def GameState.requireLive (game : GameState) : Except String Unit :=
  match game.status with
  | .invalid => .error "invalid position"
  | .live => .ok ()
  | .ended ending => .error s!"game already ended by {repr ending}"

private def advance (game : GameState) (position : Position) : GameState :=
  ⟨position, game.position.repetitionKey :: game.prior⟩

/-- Apply a legal move in a live game and record the previous position. -/
def GameState.play (game : GameState) (move : Move) : Except String GameState := do
  game.requireLive
  let position ← game.position.play move
  return advance game position

/-- Resolve and apply SAN in a live game, recording the previous position. -/
def GameState.playSAN (game : GameState) (token : String) : Except String (Move × GameState) := do
  game.requireLive
  let (move, position) ← SAN.play game.position token
  return (move, advance game position)

/-- Reconcile the observed status with a result from a game record. -/
def GameStatus.resolve (status : GameStatus) (recorded : Option GameResult) :
    Except String GameOutcome :=
  match status with
  | .invalid => .error "invalid final position"
  | .live =>
    match recorded with
    | none => .ok .unfinished
    | some result => .ok (.finished result .unknown)
  | .ended ending =>
    if recorded == some ending.result then .ok (.finished ending.result ending.reason)
    else .error s!"recorded result contradicts {repr ending}"

end ChessTheory
