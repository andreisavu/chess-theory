import ChessTheory.Move

/-! Board status and recorded game results answer different questions. -/
namespace ChessTheory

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
  else if !pos.legalMoves.isEmpty then .playable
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

/-- Explanation supported by the available evidence. -/
inductive EndReason where
  /-- The final board is checkmate. -/
  | checkmate
  /-- The final board is stalemate. -/
  | stalemate
  /-- A result was recorded, but the board does not establish why. -/
  | unknown
  /-- The rules ended the game in an automatic draw. -/
  | automaticDraw (rule : AutomaticDraw)
  deriving Repr, DecidableEq

/-- Outcome of a game once all supplied moves have been validated. -/
inductive GameOutcome where
  /-- The record supplies no completed result. -/
  | unfinished
  /-- The record supplies a completed result with its supported explanation. -/
  | finished (result : GameResult) (reason : EndReason)
  deriving Repr, DecidableEq

/-- Combine a recorded result with board evidence and reject contradictions. -/
def BoardStatus.resolve (status : BoardStatus) (recorded : Option GameResult) :
    Except String GameOutcome :=
  match status, recorded with
  | .invalid, _ => .error "invalid final position"
  | .playable, none => .ok .unfinished
  | .playable, some result => .ok (.finished result .unknown)
  | .checkmate winner, some (.win recordedWinner) =>
    if winner == recordedWinner then .ok (.finished (.win winner) .checkmate)
    else .error "recorded winner contradicts checkmate"
  | .checkmate _, _ => .error "checkmate requires a recorded win for the mating side"
  | .stalemate, some .draw => .ok (.finished .draw .stalemate)
  | .stalemate, _ => .error "stalemate requires a recorded draw"

end ChessTheory
