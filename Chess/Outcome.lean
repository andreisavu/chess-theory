import Chess.Move

/-! Board status and recorded game results answer different questions. -/
namespace Chess

/-- Status derived from the side to move, check, and available legal moves. -/
inductive BoardStatus where
  /-- The position violates local chess invariants. -/
  | invalid
  /-- At least one legal move is available. -/
  | playable
  /-- The side to move is checked and has no legal move. -/
  | checkmate (winner : Color)
  /-- The side to move has no legal move and is outside check. -/
  | stalemate
  deriving Repr, DecidableEq

/-- Classify a position without consulting the game record or history. -/
def Position.status (pos : Position) : BoardStatus :=
  if !pos.validate.isOk then .invalid
  else if pos.hasLegalMove then .playable
  else if pos.inCheck pos.turn then .checkmate pos.turn.opponent
  else .stalemate

/-- The result of a completed game. -/
inductive GameResult where
  /-- One side won. -/
  | win (winner : Color)
  /-- Neither side won. -/
  | draw
  deriving Repr, DecidableEq

/-- Automatic draw rules recognized by game adjudication. -/
inductive AutomaticDraw where
  /-- A recognized dead position cannot reach checkmate. -/
  | deadPosition
  /-- The same position has occurred at least five times. -/
  | fivefoldRepetition
  /-- At least 150 plies have elapsed without a pawn move or capture. -/
  | seventyFiveMoves
  deriving Repr, DecidableEq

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

/-- Outcome of a game once all supplied moves have been validated. -/
inductive GameOutcome where
  /-- The record supplies no completed result. -/
  | unfinished
  /-- The record supplies a completed result with its supported explanation. -/
  | recordedWithUnknownReason (result : GameResult)
  /-- An ending established by the rules. -/
  | adjudicated (ending : GameEnding)
  deriving Repr, DecidableEq

/-- Combine a recorded result with board evidence and reject contradictions. -/
def BoardStatus.resolve (status : BoardStatus) (recorded : Option GameResult) :
    Except String GameOutcome :=
  match status, recorded with
  | .invalid, _ => .error "invalid final position"
  | .playable, none => .ok .unfinished
  | .playable, some result => .ok (.recordedWithUnknownReason result)
  | .checkmate winner, some (.win recordedWinner) =>
    if winner == recordedWinner then .ok (.adjudicated (.checkmate winner))
    else .error "recorded winner contradicts checkmate"
  | .checkmate _, _ => .error "checkmate requires a recorded win for the mating side"
  | .stalemate, some .draw => .ok (.adjudicated .stalemate)
  | .stalemate, _ => .error "stalemate requires a recorded draw"

end Chess
