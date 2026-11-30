import ChessTheory.Move

/-! Explanations of check and legal board replies. -/
namespace ChessTheory

/-- Enemy pieces attacking a king of the given side, listed once in board order. -/
def Position.checkers (pos : Position) (color : Color) : List Square :=
  let kings := Square.all.filter fun s => pos.board s == some ⟨color, .king⟩
  Square.all.filter fun source =>
    (pos.board source).any (·.color == color.opponent) &&
      kings.any (pos.board.attacksFrom source)

/-- Whether at least two enemy pieces check the given side. -/
def Position.inDoubleCheck (pos : Position) (color : Color) : Bool :=
  (pos.checkers color).length ≥ 2

/-- How a legal reply gets the side to move out of check. -/
inductive EvasionKind where
  /-- The king moves, possibly capturing a checker. -/
  | kingMove
  /-- A non-king piece captures a checker, including en passant. -/
  | captureChecker
  /-- A non-king piece blocks the line of check. The move can also capture a non-checker. -/
  | interposition
  deriving Repr, DecidableEq

/-- All legal board replies to check, classified with king moves taking precedence.
Returns an empty list when the side to move is outside check or has no legal reply. -/
def Position.evasions (pos : Position) : List (Move × EvasionKind) :=
  let checkers := pos.checkers pos.turn
  if checkers.isEmpty then [] else
    pos.legalMoves.map fun (move, next) =>
      let kind :=
        if pos.board move.source == some ⟨pos.turn, .king⟩ then .kingMove
        else if checkers.any (fun s => pos.board s != next.board s) then .captureChecker
        else .interposition
      (move, kind)

end ChessTheory
