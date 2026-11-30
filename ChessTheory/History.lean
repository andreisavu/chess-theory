import ChessTheory.Outcome

/-! History-dependent draw conditions for orthodox chess. -/
namespace ChessTheory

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

/-- Detect an automatic draw. Checkmate on the last move takes precedence. -/
def Position.automaticDraw (pos : Position) (prior : List RepetitionKey) :
    Option AutomaticDraw :=
  let candidate :=
    if pos.deadByMaterial then some .deadPosition
    else if pos.halfmove ≥ 150 then some .seventyFiveMoves
    else if pos.repetitions prior ≥ 5 then some .fivefoldRepetition
    else none
  candidate.filter fun _ => pos.status == .playable

private def claimThresholds (pos : Position) (prior : List RepetitionKey) : DrawClaims :=
  ⟨pos.repetitions prior ≥ 3, pos.halfmove ≥ 100⟩

/-- Claims based on the current position of a live game. -/
def Position.drawClaims (pos : Position) (prior : List RepetitionKey) : DrawClaims :=
  if pos.status != .playable || (pos.automaticDraw prior).isSome then ⟨false, false⟩
  else claimThresholds pos prior

/-- Claims a player could make before playing the specified legal move.
The projected board determines the thresholds even if playing the move would end the game. -/
def Position.drawClaimsAfter (pos : Position) (prior : List RepetitionKey) (move : Move) :
    Except String DrawClaims := do
  if pos.status != .playable || (pos.automaticDraw prior).isSome then
    throw "draw claims require a live game"
  let next ← pos.play move
  return claimThresholds next (pos.repetitionKey :: prior)

end ChessTheory
