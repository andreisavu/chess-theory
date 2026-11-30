import ChessTheory

/-! Starting position and malformed FEN records. -/
namespace ChessTheory.Tests

private def initialFEN := "rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1"

#guard match FEN.parse initialFEN with
  | .ok p => Square.all.all (fun s => p.board s == Position.initial.board s) &&
      p.turn == .white && p.castling == Position.initial.castling &&
      p.enPassant.isNone && p.halfmove == 0 && p.fullmove == 1
  | .error _ => false

#guard (FEN.parse "8/8/8/8/8/8/8/8 w - - 0 1").isOk == false

#guard !(FEN.parse "4k3/44/8/8/8/8/8/4K3 w - - 0 1").isOk
#guard !(FEN.parse "8/8/8/8/8/8/4k3/4K3 w - - 0 1").isOk

end ChessTheory.Tests
