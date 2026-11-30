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

end Chess.Tests
