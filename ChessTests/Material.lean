import Chess

/-! Material valuation and legal mobility by source square. -/
namespace Chess.Tests

#guard Position.initial.board.pieceCount .white .pawn == 8
#guard Position.initial.board.pieceCount .black .rook == 2
#guard Position.initial.board.materialBalance .white (fun _ => 3) == 0
#guard (Position.initial.mobilityByPiece.lookup (square "a1")) == some 0
#guard (Position.initial.mobilityByPiece.lookup (square "e2")) == some 2
#guard (Position.initial.mobilityByPiece.lookup (square "e7")).isNone
#guard (Position.initial.mobilityByPiece.map Prod.snd).sum == Position.initial.legalMoves.length

#guard match FEN.parse "4k3/P7/8/8/8/8/8/4K3 w - - 0 1" with
  | .ok pos =>
    let value : PieceKind → Int := fun kind => if kind == .pawn then 7 else 1
    pos.board.materialBalance .white value == 7 &&
      pos.board.materialBalance .black value == -7 &&
      pos.mobilityFrom (square "a7") == 4 &&
      pos.mobilityByPiece.lookup (square "a7") == some 4
  | .error _ => false

end Chess.Tests
