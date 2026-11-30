import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.mateInTwoFirst_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.mateInTwoFirst_progress

-- Kb6 forces ...Kb8, after which Rh8 mates. Test the selector with a useless fallback.
#guard (FEN.parse "k7/8/2K5/8/8/8/8/7R w - - 0 1").toOption.any fun p =>
  let choose := KRK.mateInTwoFirst (fun _ => ⟨square "a1", square "a1", none⟩)
  (KRK.immediateMate? p).isNone &&
    (p.play (choose p)).toOption.any fun q =>
      q.status == .playable && q.legalMoves.all fun (_, next) =>
        (next.play (choose next)).toOption.any (fun last => last.status == .checkmate .white)

-- At b8 Black has a losing reply to a8 but can escape immediate mate via c8.
#guard (FEN.parse "1k6/8/1K6/8/8/8/8/7R b - - 0 1").toOption.any fun q =>
  !KRK.readyToMate q &&
  (q.play ⟨square "b8",square "a8",none⟩).toOption.any (fun r => (KRK.immediateMate? r).isSome) &&
  (q.play ⟨square "b8",square "c8",none⟩).toOption.any (fun r => (KRK.immediateMate? r).isNone)

-- An empty reply list alone would incorrectly accept this stalemate.
#guard (FEN.parse "7k/6R1/5K2/8/8/8/8/8 b - - 0 1").toOption.any fun q =>
  q.status == .stalemate && q.legalMoves.isEmpty && !KRK.readyToMate q

end Chess.Tests
