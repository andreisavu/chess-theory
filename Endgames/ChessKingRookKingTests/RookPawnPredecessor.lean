import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.forcesMate_of_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KRK.Start.forcesMate_of_agrees

/-- info: 'Chess.KRK.RookPawn.predecessor_forcesMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms KRK.RookPawn.predecessor_forcesMate

private def move (src dst : Square) : Move := ⟨src,dst,none⟩

-- Exercise all three replies and the chosen capture through ordinary board play.
#guard [(move (square "a8") (square "a7"),square "h7"),
        (move (square "h7") (square "h6"),square "h6"),
        (move (square "h7") (square "h5"),square "h5")].all fun (reply,dest) =>
  (KRK.RookPawn.predecessor.play reply).toOption.any fun q =>
    let capture := KRK.RookPawn.choose (fun _ => reply) q
    capture == move (square "h2") dest && (q.play capture).isOk

-- Move the defending king to g6. Now ...h5 Rxh5 Kxh5 leaves bare kings.
#guard (FEN.parse "8/2K4p/6k1/8/8/8/7R/8 b - - 0 1").toOption.any fun p =>
  (p.play (move (square "h7") (square "h5"))).toOption.any fun q =>
    (q.play (move (square "h2") (square "h5"))).toOption.any fun r =>
      (r.play (move (square "g6") (square "h5"))).toOption.any fun last => last.deadByMaterial

end Chess.Tests
