import ChessKingRookKing.WinningStrategy

namespace Chess.KRK

/-- A legal capture of a black pawn converts to a board-level win when exactly
KRK remains and Black is mated or can move but cannot capture the rook. -/
theorem winsAfterLastPawnCapture {p q : Position} {capture : Move} {w r k : Square}
    (white : p.turn = .white) (pawn : p.board capture.to = some ⟨.black, .pawn⟩)
    (played : p.play capture = .ok q) (pieces : Placement q.board w r k)
    (black : q.turn = .black) (rights : q.castling = {})
    (ending : q.status = .checkmate .white ∨ q.status = .playable)
    (safe : (q.play ⟨k,r,none⟩).isOk = false) (fallback : Position → Move) :
    ∃ next, p.turn = .white ∧ p.board capture.to = some ⟨.black, .pawn⟩ ∧
      p.play capture = .ok next ∧ ForcesMate .white (strategy fallback) next := by
  refine ⟨q, white, pawn, played, ?_⟩
  rcases ending with mate | live
  · exact .mate mate
  · apply ForcesMate.defend black live
    intro reply next legal
    exact (pieces.start_after_safe_reply black rights safe legal).1.forcesMate fallback

end Chess.KRK
