import ChessTraps
import Chess

open Chess

/-- The queen grab in Légal's trap loses at exactly three plies.
Taking the knight instead avoids that horizon. -/
private def legalFork (n : Nat) (swap : Bool) : Bool := Id.run do
  let .ok p := FEN.parse "rn1qkbnr/ppp2p1p/3p2p1/4p3/2B1P1b1/2N2N2/PPPP1PPP/R1BQK2R w KQkq - 0 5"
    | return false
  let goal := fun (q : Position) => q.turn == .black && q.inCheck .black && !q.hasLegalMove
  let bait : Move := ⟨square "g4", square "d1", none⟩
  let escape : Move := ⟨square "d6", square "e5", none⟩
  return Traps.checkFork p goal n ⟨square "f3", square "e5", none⟩ (if swap then escape else bait)
    (if swap then bait else escape)

#guard legalFork 2 false
#guard !legalFork 0 false
#guard !legalFork 2 true

/-- info: 'Chess.Traps.checkFork_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.checkFork_sound
