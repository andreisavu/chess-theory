import Chess
import ChessTraps

open Chess

-- The unchecked native search must agree with these bounded labels on the French fixture.
private def french (source target : Square) (depth : Nat) : Bool := Id.run do
  let .ok p := FEN.parse "r1b1r1k1/p2n1ppp/2pb4/q2p4/1p1PnB2/3B1Q2/PPP1NPPP/1K1NR2R w - - 4 14"
    | return false
  let .ok q := p.play ⟨source, target, none⟩ | return false
  return retrogradeLayer .black (Traps.liveMaterial .black 2) depth q

#guard french (square "f4") (square "d6") 3
#guard !french (square "f4") (square "d6") 2
#guard !french (square "a2") (square "a3") 3

/-- info: 'Chess.Traps.mem_decisionProfile_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.mem_decisionProfile_true

/-- info: 'Chess.Traps.replayAttack_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Chess.Traps.replayAttack_sound
