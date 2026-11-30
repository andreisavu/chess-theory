import ChessTheory

/-! Move-clock claims and en passant in repetition keys. -/
namespace ChessTheory.Tests

#guard match FEN.parse "7k/8/8/8/8/8/8/KR6 w - - 149 76" with
  | .ok pos => (pos.drawClaims []).fiftyMoves && (pos.automaticDraw []).isNone
  | .error _ => false

#guard match FEN.parse "4r1k1/8/8/3pP3/8/8/8/4K3 w - d6 0 2",
    FEN.parse "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 2" with
  | .ok pinned, .ok free =>
    pinned.repetitionKey == ({ pinned with enPassant := none }).repetitionKey &&
    free.repetitionKey != ({ free with enPassant := none }).repetitionKey
  | _, _ => false

end ChessTheory.Tests
