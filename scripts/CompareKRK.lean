import ChessKingRookKing.Retrograde

/-- Run the full castling-free KRK comparison. -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => Chess.KRK.Table.compare
  | ["audit", lo, hi] =>
    let some start := lo.toNat? | throw (IO.userError "expected starting key")
    let some stop := hi.toNat? | throw (IO.userError "expected ending key")
    Chess.KRK.Table.audit start stop
  | _ => throw (IO.userError "usage: compareKRK [audit START STOP]")
