import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.forcesMate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.forcesMate

/-- info: 'Chess.KRK.no_escape_home_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.no_escape_home_escape

-- The tempting rook-home move is lower priority. Rc4 confines Black
-- to Ka1, then Rc1 mates. The setup itself must leave a legal reply.
#guard (FEN.parse "8/8/8/8/7R/K7/8/1k6 w - - 0 1").toOption.any fun p =>
  let w := square "a3"
  let r := square "h4"
  let k := square "b1"
  let choose := KRK.strategy (fun _ => ⟨k,k,none⟩)
  let homeAvailable := (KRK.selectRookManeuver? p).any fun (rule,_,_) => rule == .home
  KRK.hasRookPreparation w r k && homeAvailable &&
    choose p == ⟨r,square "c4",none⟩ &&
    (p.play ⟨r,square "c4",none⟩).toOption.any fun q =>
      KRK.readyToMate q && q.forcedMove.any fun (reply,next) =>
        reply.to == square "a1" && choose next == ⟨square "c4",square "c1",none⟩ &&
          (next.play (choose next)).toOption.any fun last =>
            last.status == .checkmate .white

end Chess.Tests
