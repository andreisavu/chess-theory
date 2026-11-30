import ChessTheory.Outcome

/-! Forced moves and finite lines with no choices for either side. -/
namespace ChessTheory

/-- The legal move and successor when the side to move has exactly one option. -/
def Position.forcedMove (position : Position) : Option (Move × Position) :=
  match position.legalMoves with
  | [step] => some step
  | _ => none

/-- The board ending witnessed by a forced line. -/
inductive ForcedEnding where
  /-- The line ends in checkmate for the given winner. -/
  | checkmate (winner : Color)
  /-- The line ends in stalemate. -/
  | stalemate
  deriving Repr, DecidableEq

/-- A finite line whose every ply is the sole legal move, ending on a terminal board.
An empty line witnesses a board that is already checkmated or stalemated. -/
inductive ForcedLine : Position → List Move → ForcedEnding → Prop where
  /-- The current position is already checkmate. -/
  | checkmate {position : Position} {winner : Color}
      (status : position.status = .checkmate winner) :
      ForcedLine position [] (.checkmate winner)
  /-- The current position is already stalemate. -/
  | stalemate {position : Position} (status : position.status = .stalemate) :
      ForcedLine position [] .stalemate
  /-- Prepend the only legal move to a forced line from its successor. -/
  | step {position next : Position} {move : Move} {rest : List Move}
      {ending : ForcedEnding} (forced : position.forcedMove = some (move, next))
      (tail : ForcedLine next rest ending) : ForcedLine position (move :: rest) ending

/-- Check a supplied move list. Every move must be forced and the final board terminal. -/
def Position.checkForcedLine (position : Position) (moves : List Move) :
    Except String ForcedEnding :=
  match moves with
  | [] =>
    match position.status with
    | .checkmate winner => .ok (.checkmate winner)
    | .stalemate => .ok .stalemate
    | .invalid => .error "line ends on an invalid board"
    | .playable => .error "line ends on a playable board"
  | move :: rest => do
    let some (onlyMove, next) := position.forcedMove | throw "position has no unique legal move"
    if move != onlyMove then throw "supplied move differs from the forced move"
    next.checkForcedLine rest

end ChessTheory
