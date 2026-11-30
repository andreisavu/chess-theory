import ChessTheory

/-! Forced move and terminal line examples. -/
namespace ChessTheory.Tests

private def soleReply := "7k/5K2/8/6Q1/8/8/8/8 b - - 0 1"

#guard Position.initial.forcedMove.isNone
#guard !(Position.initial.checkForcedLine []).isOk

#guard match FEN.parse soleReply with
  | .ok pos =>
    match pos.forcedMove with
    | some (m, _) => m.source.algebraic == "h8" && m.to.algebraic == "h7" &&
        !(pos.checkForcedLine [m]).isOk
    | none => false
  | .error _ => false

#guard match FEN.parse "7k/5K2/6Q1/8/8/8/8/8 b - - 0 1" with
  | .ok pos => pos.forcedMove.isNone &&
      (pos.checkForcedLine []).toOption == some .stalemate
  | .error _ => false

end ChessTheory.Tests
