import Chess.Attack
import Chess.MoveCandidates

namespace Chess

/-- Facts determined by an ordinary lone-king move. -/
structure LoneKingTransition (pos next : Position) (m : Move) (king : Square) : Prop where
  /-- Origin of the king step. -/
  origin : m.source = king
  /-- King moves carry no promotion. -/
  noPromotion : m.promotion = none
  /-- The destination is a king step away. -/
  step : (Piece.mk pos.turn .king).attacksOnEmptyBoard king m.to = true
  /-- Successor placement. -/
  board : next.board = (pos.board.place king none).place m.to (some ⟨pos.turn, .king⟩)
  /-- The moving king stays safe. -/
  safe : next.inCheck pos.turn = false
  /-- The opponent moves next. -/
  turn : next.turn = pos.turn.opponent
  /-- Empty rights remain empty. -/
  preservesEmptyCastling : pos.castling = {} → next.castling = {}

  /-- A king move clears the en passant target. -/
  noEnPassant : next.enPassant = none

end Chess
