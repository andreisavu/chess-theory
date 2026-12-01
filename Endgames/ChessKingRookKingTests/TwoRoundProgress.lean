import Chess
import ChessKingRookKing

namespace Chess.Tests

/-- info: 'Chess.KRK.Start.twoRound_basicProgress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.Start.twoRound_basicProgress

/-- info: 'Chess.KRK.selectKingManeuver_waitBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectKingManeuver_waitBound

/-- info: 'Chess.KRK.selectSqueeze_below_checkpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.KRK.selectSqueeze_below_checkpoint

-- Kc4 spends one point waiting. Against ...Kf5 White regains two with
-- Kd5. Against ...Ke6 or ...Kf6 White squeezes the room with the rook.
#guard (FEN.parse "8/8/8/2K1k3/3R4/8/8/8 w - - 0 1").toOption.any fun p =>
  let choose := KRK.strategy (fun _ => ⟨square "a1",square "a1",none⟩)
  let wait := choose p
  KRK.progressRank p == 122 && wait == ⟨square "c5",square "c4",none⟩ &&
    (p.play wait).toOption.any fun q =>
      q.legalMoves.map (fun (reply,_) => reply.to.algebraic) == ["f5","e6","f6"] &&
        q.legalMoves.all fun (reply,next) =>
          let move := choose next
          let score := if reply.to == square "f5" then 121 else 109
          KRK.progressRank next == 123 && KRK.basicBelow next move (KRK.progressRank p) &&
            (next.play move).toOption.any fun afterMove =>
              KRK.progressRank afterMove == score && afterMove.hasLegalMove &&
                afterMove.legalMoves.all fun (_,last) => KRK.progressRank last == score

end Chess.Tests
