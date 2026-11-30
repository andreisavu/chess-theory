import ChessTheory.MoveQueries

/-! Material accounting and legal mobility. -/
namespace ChessTheory

/-- Count pieces of the given side and kind. -/
def Board.pieceCount (board : Board) (color : Color) (kind : PieceKind) : Nat :=
  (Square.all.filter fun s => board s == some ⟨color, kind⟩).length

/-- Signed material from the given side's perspective.
The value function is applied to all pieces, including kings. -/
def Board.materialBalance (board : Board) (color : Color) (value : PieceKind → Int) : Int :=
  Square.all.foldl (fun total s =>
    match board s with
    | none => total
    | some piece =>
      if piece.color == color then total + value piece.kind else total - value piece.kind) 0

/-- Legal move count from one square. Promotion choices are counted separately. -/
def Position.mobilityFrom (pos : Position) (source : Square) : Nat :=
  (pos.legalMovesFrom source).length

/-- Legal move counts for pieces of the side to move, in board order, including zero counts.
The whole report uses one move enumeration. -/
def Position.mobilityByPiece (pos : Position) : List (Square × Nat) :=
  let moves := pos.legalMoves
  Square.all.filterMap fun source =>
    if (pos.board source).any (·.color == pos.turn) then
      some (source, (moves.filter fun (move, _) => move.source == source).length)
    else none

end ChessTheory
