import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.BasicRun.rank_lt_of_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.BasicRun.rank_lt_of_exposed

/-- info: 'Chess.KRK.Start.rook_recovery_of_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.rook_recovery_of_exposed

-- Ka3 is three steps from Rd4 while Ke5 is only one step away. Even
-- moving first, White cannot catch up with a king move. Rb4 recovers.
#guard (FEN.parse "8/8/8/4k3/3R4/K7/8/8 w - - 0 1").toOption.any fun p =>
  decide (KRK.rookExposed .white (square "a3") (square "d4") (square "e5")) &&
    (KRK.selectKingManeuver? p).isNone && (KRK.selectSqueeze? p).isNone &&
    KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩) p == ⟨square "d4",square "b4",none⟩

-- On b3 the king is exactly one tempo behind Black. That is enough:
-- Kc4 defends the rook, and the king move is the actual strategy choice.
#guard (FEN.parse "8/8/8/4k3/3R4/1K6/8/8 w - - 0 1").toOption.any fun p =>
  !decide (KRK.rookExposed .white (square "b3") (square "d4") (square "e5")) &&
    KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩) p == ⟨square "b3",square "c4",none⟩

-- Here the exposed rook can recover while squeezing: Rd2 shortens
-- the room and leaves the rook within reach after every Black reply.
#guard (FEN.parse "8/8/8/8/8/5k2/6R1/1K6 w - - 0 1").toOption.any fun p =>
  let w := square "b1"
  let r := square "g2"
  let k := square "f3"
  decide (KRK.rookExposed .white w r k) &&
    (KRK.selectSqueeze? p).any fun (m,q) =>
      m == ⟨r,square "d2",none⟩ && q.hasLegalMove && q.legalMoves.all fun (reply,next) =>
        !decide (KRK.rookExposed .white w m.to reply.to) && KRK.progressRank next < KRK.progressRank p

end Chess.Tests
