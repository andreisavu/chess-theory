import Lean.Data.Json
import ChessTraps.Certificate
import Chess.FEN
import ChessTraps.Decision
import ChessTraps.OpeningMaterial

open Chess

private def uci (m : Move) : String :=
  m.source.algebraic ++ m.to.algebraic ++ match m.promotion with
  | none => ""
  | some .queen => "q"
  | some .rook => "r"
  | some .bishop => "b"
  | some .knight => "n"

private def profile (args : List String) (certificate : Option Lean.Json) : IO UInt32 := do
  let fen :: depth :: objective :: mode := args | return 2
  let .ok p := FEN.parse fen | return 2
  let some h := depth.toNat? | return 2
  let (p, mode) ← match mode with
    | "offer" :: offer :: rest =>
      let some (_, choice) := p.legalMoves.find? (fun (m,_) => uci m == offer) | return 2
      pure (choice, rest)
    | _ => pure (p, mode)
  let side := p.turn.opponent
  let mate := fun (q : Position) => q.status == .checkmate side
  let goal ← if objective == "mate" then pure mate else do
    let some threshold := objective.toInt? | return 2
    pure (Traps.liveMaterial side threshold)
  let attack := mode.head? == some "attack"
  let moves := if attack then mode.drop 1 else mode
  if let [escape] := moves then
    let some (_, root) := p.legalMoves.find? (fun (m,_) => uci m == escape) | return 2
    let json ← match certificate with
      | some json => pure json
      | none =>
        let .ok json := Lean.Json.parse (← (← IO.getStdin).getLine) | return 2
        pure json
    let .ok rows := Lean.fromJson? (α := List (List String)) json | return 2
    let allows := fun (path : List Move) (m : Move) =>
      rows.contains (((m :: path).reverse.map uci))
    let verified := if attack then Traps.replayAttack side goal allows h root []
      else Traps.replayDefense side (fun q => goal q || mate q) allows h root []
    if verified then
      if certificate.isNone then IO.println "verified"
      return 0
    return 1
  unless mode.isEmpty && certificate.isNone do return 2
  for (m, allowed) in Traps.decisionProfile p goal h do
    let .ok q := p.play m | return 2
    let status := if allowed then "allows_goal"
      else if objective != "mate" && retrogradeLayer side mate h q then "allows_mate" else "avoids"
    IO.println s!"{uci m} {status}"
  return 0

private structure ReplayRequest where
  args : List String
  rows : Lean.Json
  deriving Lean.FromJson

private def serve : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let code ← match Lean.Json.parse line >>= Lean.fromJson? (α := ReplayRequest) with
      | .error _ => pure 2
      | .ok req => profile req.args (some req.rows)
    output.putStrLn (toString code)
    output.flush
  return 0

/-- Print a decision profile, verify a certificate, or serve sequential replay requests. -/
def main (args : List String) : IO UInt32 :=
  if args == ["--serve"] then serve else profile args none
