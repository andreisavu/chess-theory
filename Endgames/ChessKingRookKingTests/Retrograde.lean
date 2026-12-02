import Chess
import ChessKingRookKing

namespace Chess.Tests

-- The largest first-move regret and an extremal full-policy regret. Replay
-- the original selector independently of the table's indexed rule evaluator.
private def selects (fen : String) (source target : Square) : Bool :=
  (FEN.parse fen).toOption.any fun p =>
    let fallback := fun _ => Move.mk source source none
    KRK.strategy fallback p == ⟨source,target,none⟩

#guard selects "8/8/8/8/4R3/1k6/8/2K5 w - - 0 1" (square "e4") (square "e2")
#guard selects "8/8/8/8/8/k7/8/K6R w - - 0 1" (square "h1") (square "h2")

end Chess.Tests
