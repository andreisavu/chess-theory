import ChessTheory.Move

/-! Filters on legal board transitions. -/
namespace ChessTheory

/-- Legal moves originating on the given square, with their successors. -/
def Position.legalMovesFrom (pos : Position) (source : Square) : List (Move × Position) :=
  pos.legalMoves.filter fun (move, _) => move.source == source

/-- Legal moves landing on the given square, with their successors. -/
def Position.legalMovesTo (pos : Position) (target : Square) : List (Move × Position) :=
  pos.legalMoves.filter fun (move, _) => move.to == target

/-- Legal captures, including en passant. -/
def Position.legalCaptures (pos : Position) : List (Move × Position) :=
  pos.legalMoves.filter fun (move, _) =>
    (pos.board move.to).isSome ||
      ((pos.board move.source).any (·.kind == .pawn) && move.source.file != move.to.file)

/-- Legal moves that leave the opposing king in check, including checkmate. -/
def Position.checkingMoves (pos : Position) : List (Move × Position) :=
  pos.legalMoves.filter fun (_, next) => next.inCheck next.turn

/-- Legal promotions, with a separate entry for each available choice. -/
def Position.promotionMoves (pos : Position) : List (Move × Position) :=
  pos.legalMoves.filter fun (move, _) => move.promotion.isSome

/-- Legal moves that give checkmate immediately. This is a board-level query. -/
def Position.matesInOne (pos : Position) : List (Move × Position) :=
  pos.checkingMoves.filter fun (_, next) => !next.hasLegalMove

end ChessTheory
