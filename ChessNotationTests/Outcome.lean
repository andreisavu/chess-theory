import ChessNotation

/-! Board endings and recorded game outcomes. -/
namespace ChessTheory.Tests

private def pgnOutcome (text : String) : Except String (Option GameOutcome) := do
  let replay ← PGN.load text
  (← replay.finish).outcome

#guard (PGN.load "1. e4 1-0" >>= PGN.Replay.outcome).toOption == some none
#guard (pgnOutcome "1. e4 *").toOption == some (some .unfinished)
#guard (pgnOutcome "1. e4 1-0").toOption == some (some (.finished (.win .white) .unknown))
#guard (pgnOutcome "1. e4 1/2-1/2").toOption == some (some (.finished .draw .unknown))
#guard (pgnOutcome "1. f3 e5 2. g4 Qh4# 0-1").toOption ==
  some (some (.finished (.win .black) .checkmate))
#guard !(pgnOutcome "1. f3 e5 2. g4 Qh4# 1-0").isOk
#guard !(pgnOutcome "1. f3 e5 2. g4 Qh4# *").isOk

private def stalematePGN :=
  "[SetUp \"1\"]\n[FEN \"7k/5K2/6Q1/8/8/8/8/8 b - - 0 1\"]\n"

#guard (pgnOutcome (stalematePGN ++ "1/2-1/2")).toOption ==
  some (some (.finished .draw .stalemate))
#guard !(pgnOutcome (stalematePGN ++ "1-0")).isOk

end ChessTheory.Tests
