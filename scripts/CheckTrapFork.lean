import ChessTraps.OpeningMaterial
import ChessNotation.SAN
import Chess.FEN

open Chess

/-- Replay a SAN prefix from the initial position or a FEN and check a fork.
Arguments are origin, space-separated prefix, offer, capture, escape and exact depth.
An optional positive gain selects consolidated material and excludes mate within the horizon. -/
def main (args : List String) : IO UInt32 := do
  let origin :: prefixSan :: offer :: bait :: escape :: depth :: mode := args | return 2
  let result : Except String Bool := do
    let start ← if origin == "start" then pure Position.initial else FEN.parse origin
    let p ← ((prefixSan.splitOn " ").filter (· != "")).foldlM
      (fun q san => Prod.snd <$> SAN.play q san) start
    let (move, choice) ← SAN.play p offer
    let (take, triggered) ← SAN.play choice bait
    let (avoid, escaped) ← SAN.play choice escape
    let some (n + 1) := depth.toNat? | throw "expected a positive depth"
    let mate := fun (q : Position) => q.turn != p.turn && q.inCheck q.turn && !q.hasLegalMove
    match mode with
    | [] => return Traps.checkFork p mate n move take avoid
    | [gain] =>
      let some (g + 1) := gain.toNat? | throw "expected a positive material gain"
      if retrogradeLayer p.turn mate (n + 1) triggered ||
          retrogradeLayer p.turn mate (n + 1) escaped then return false
      let goal := Traps.liveMaterial p.turn (Traps.openingThreshold p (g + 1))
      return Traps.checkFork p goal n move take avoid
    | _ => throw "expected at most one material gain"
  match result with
  | .ok true => IO.println "verified"; return 0
  | .ok false => IO.eprintln "fork rejected"; return 1
  | .error err => IO.eprintln err; return 2
