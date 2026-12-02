import ChessTraps.Fork
import ChessNotation.SAN
import Chess.FEN

open Chess

/-- Replay a SAN prefix from the initial position or a FEN and check a mate fork.
Arguments are origin, space-separated prefix, offer, capture, escape, exact depth. -/
def main (args : List String) : IO UInt32 := do
  let [origin, prefixSan, offer, bait, escape, depth] := args | return 2
  let result : Except String Bool := do
    let start ← if origin == "start" then pure Position.initial else FEN.parse origin
    let p ← ((prefixSan.splitOn " ").filter (· != "")).foldlM
      (fun q san => Prod.snd <$> SAN.play q san) start
    let (move, choice) ← SAN.play p offer
    let (take, _) ← SAN.play choice bait
    let (avoid, _) ← SAN.play choice escape
    let some (n + 1) := depth.toNat? | throw "expected a positive depth"
    let goal := fun (q : Position) => q.turn != p.turn && q.inCheck q.turn && !q.hasLegalMove
    return Traps.checkFork p goal n move take avoid
  match result with
  | .ok true => IO.println "verified"; return 0
  | .ok false => IO.eprintln "fork rejected"; return 1
  | .error err => IO.eprintln err; return 2
