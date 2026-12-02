import ChessTraps.Certificate
import ChessTraps.OpeningMaterial
import ChessNotation.SAN

open Chess

/-- Replay from the initial position and check a material strategy against all defenses.
The final arguments nominate attacking moves by their source and destination squares
(as one four-character token per move, without promotion). Acceptance proves a delayed gain within the supplied bound. -/
def main (args : List String) : IO UInt32 := do
  let prefixSan :: offer :: bait :: depth :: gain :: tokens := args | return 2
  let result : Except String Bool := do
    let start ← ((prefixSan.splitOn " ").filter (· != "")).foldlM
      (fun q san => Prod.snd <$> SAN.play q san) Position.initial
    let (_, choice) ← SAN.play start offer
    let (_, triggered) ← SAN.play choice bait
    let some n := depth.toNat? | throw "invalid depth"
    let some (g + 1) := gain.toNat? | throw "expected positive gain"
    let moves ← tokens.mapM fun s => do
      let [a,b,c,d] := s.toList | throw "expected four-character move"
      let some src := Square.fromAlgebraic (String.ofList [a,b]) | throw "invalid source"
      let some dst := Square.fromAlgebraic (String.ofList [c,d]) | throw "invalid destination"
      return Move.mk src dst none
    let goal := Traps.liveMaterial start.turn (Traps.openingThreshold start (g + 1))
    let mate := fun (q : Position) => q.status == .checkmate start.turn
    if retrogradeLayer start.turn goal 1 triggered || retrogradeLayer start.turn mate 1 triggered then
      return false
    return Traps.checkTactic start.turn goal (fun _ => moves) n triggered
  match result with
  | .ok true => IO.println "forced material verified"; return 0
  | .ok false => IO.eprintln "candidate strategy failed"; return 1
  | .error err => IO.eprintln err; return 2
