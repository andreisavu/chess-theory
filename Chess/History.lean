import Chess.Outcome

/-! History-dependent draw conditions for orthodox chess. -/
namespace Chess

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
  /-- The position violates the local consistency contract. -/
  | invalid
  /-- No ending was established by the implemented rules. -/
  | noRecognizedEnding
  /-- The board or observed history determines the result. -/
  | ended (ending : GameEnding)
  deriving Repr, DecidableEq

/-- An identity for repetition: placement, side to move, and legal move rights. -/
structure RepetitionKey where
  /-- Piece placement in rank-major order. -/
  placement : List (Option Piece)
  /-- Side to move. -/
  turn : Color
  /-- Castling rights, even when castling is temporarily blocked. -/
  castling : CastlingRights
  /-- En passant target only when a legal capture is available. -/
  enPassant : Option Square
  deriving DecidableEq

/-- Compute repetition identity, ignoring clocks and unusable en passant targets. -/
def Position.repetitionKey (pos : Position) : RepetitionKey :=
  let ep := pos.enPassant.filter fun target =>
    Square.all.any fun source =>
      pos.board source == some ⟨pos.turn, .pawn⟩ &&
      (Piece.attacks ⟨pos.turn, .pawn⟩ source target) &&
      (pos.play ⟨source, target, none⟩).isOk
  ⟨Square.all.map pos.board, pos.turn, pos.castling, ep⟩

/-- Count occurrences of the current position, including the current occurrence. -/
def Position.repetitions (pos : Position) (prior : List RepetitionKey) : Nat :=
  let key := pos.repetitionKey
  1 + (prior.filter (· == key)).length

/-- Recognize common dead positions by material alone. This is conservative. -/
def Position.deadByMaterial (pos : Position) : Bool :=
  let material : List (Square × PieceKind) := Square.all.filterMap fun s =>
    (pos.board s).filter (·.kind != .king) |>.map fun p => (s, p.kind)
  match material with
  | [] => true
  | [(_, kind)] => kind == .bishop || kind == .knight
  | (first, .bishop) :: rest =>
    rest.all fun (s, kind) => kind == .bishop && s.parity == first.parity
  | _ => false

/-- Draw claims available on a live position. Claims do not end a game on their own. -/
structure DrawClaims where
  /-- At least three occurrences of the same position. -/
  threefold : Bool
  /-- At least 100 plies without a pawn move or capture. -/
  fiftyMoves : Bool
  deriving Repr, DecidableEq

private def drawRule (pos : Position) (prior : List RepetitionKey) : Option AutomaticDraw :=
  if pos.deadByMaterial then some .deadPosition
  else if pos.halfmove ≥ 150 then some .seventyFiveMoves
  else if pos.repetitions prior ≥ 5 then some .fivefoldRepetition
  else none

/-- Classify a position with the history observed before it. Board endings take precedence. -/
def Position.gameStatus (pos : Position) (prior : List RepetitionKey) : GameStatus :=
  match pos.status with
  | .invalid => .invalid
  | .checkmate winner => .ended (.checkmate winner)
  | .stalemate => .ended .stalemate
  | .playable =>
    match drawRule pos prior with
    | some rule => .ended (.automaticDraw rule)
    | none => .noRecognizedEnding

/-- Detect an automatic draw, giving mate and stalemate precedence. -/
def Position.automaticDraw (pos : Position) (prior : List RepetitionKey) :
    Option AutomaticDraw :=
  match drawRule pos prior with
  | some rule => if pos.status == .playable then some rule else none
  | none => none

private def claimThresholds (pos : Position) (prior : List RepetitionKey) : DrawClaims :=
  ⟨pos.repetitions prior ≥ 3, pos.halfmove ≥ 100⟩

/-- Claims based on the current position of a live game. -/
def Position.drawClaims (pos : Position) (prior : List RepetitionKey) : DrawClaims :=
  if pos.gameStatus prior != .noRecognizedEnding then ⟨false, false⟩
  else claimThresholds pos prior

/-- Claims a player could make before playing the specified legal move.
The projected board determines the thresholds even if playing the move would end the game. -/
def Position.drawClaimsAfter (pos : Position) (prior : List RepetitionKey) (move : Move) :
    Except String DrawClaims := do
  if pos.gameStatus prior != .noRecognizedEnding then
    throw "draw claims require a live game"
  let next ← pos.play move
  return claimThresholds next (pos.repetitionKey :: prior)

end Chess
