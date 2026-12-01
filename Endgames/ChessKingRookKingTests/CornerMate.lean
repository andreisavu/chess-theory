import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.cornerMate_in_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.cornerMate_in_two

-- The white king may also start on the back rank. With 88 elapsed
-- halfmoves the same two-move board proof applies.
example (fallback : Position → Move) :
    RoundProgress .white (KRK.strategy fallback) (fun _ => False) 2
      (KRK.startPosition (square "e8") (square "g6") (square "h7") 88 45) :=
  KRK.cornerMate_in_two false false false (square "e8") (by decide) (by decide)
    fallback 88 45 (by decide) (by decide)

-- Reflection gives Kc3/Rb3 against Ka2. Kc2 forces ...Ka1 and Ra3#.
-- Rb2 fails to give check, while ...Ka3 would step directly into the rook's ray.
#guard (FEN.parse "8/8/8/8/8/1RK5/k7/8 w - - 42 30").toOption.any fun p =>
  let verify := KRK.cornerFinish p (square "c3") (square "b3") (square "a2") (square "c2")
  verify (square "a1") (square "a3") && !verify (square "a1") (square "b2") &&
    !verify (square "a3") (square "a4")

private def followsToMate (p : Position) : List (Move × Square) → Move → Bool
  | [], finish =>
    let chosen := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩) p
    chosen == finish && (p.play chosen).toOption.any fun q => q.status == .checkmate .white
  | (move,replyTo) :: tail, finish =>
    let chosen := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩) p
    chosen == move && (p.play chosen).toOption.any fun q =>
      q.forcedMove.any fun (reply,next) => reply.to == replyTo && followsToMate next tail finish

-- The earlier edge test sent the king from f6 back to f5 and repeated
-- the initial board. The full selector now mates against every reply.
#guard (FEN.parse "8/7k/6R1/5K2/8/8/8/8 w - - 0 1").toOption.any fun p =>
  followsToMate p [(⟨square "f5",square "f6",none⟩,square "h8"),
    (⟨square "f6",square "f7",none⟩,square "h7"),(⟨square "g6",square "a6",none⟩,square "h8")]
    ⟨square "a6",square "h6",none⟩

end Chess.Tests
