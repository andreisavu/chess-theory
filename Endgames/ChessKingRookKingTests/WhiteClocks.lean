import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.whiteLegalMoves_withClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.whiteLegalMoves_withClocks

-- White's king and rook both have moves. At the last valid halfmove for
-- move 76, their order and successor placements agree with the first move.
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  let early := p.legalMoves
  let late := ({p with halfmove := 150, fullmove := 76} : Position).legalMoves
  early.any (fun (m,_) => m.source == square "a3") &&
    early.any (fun (m,_) => m.source == square "c4") &&
    early.map Prod.fst == late.map Prod.fst &&
    (early.zip late).all fun ((_,a),(_,b)) =>
      a.halfmove == 1 && b.halfmove == 151 && b.fullmove == 76 &&
      Square.all.all fun s => a.board s == b.board s

-- One ply beyond the elapsed-time bound makes the source invalid.
#guard (FEN.parse "8/8/5k2/8/2R5/K7/8/8 w - - 0 1").toOption.any fun p =>
  ({p with halfmove := 151, fullmove := 76} : Position).legalMoves.isEmpty

end Chess.Tests
