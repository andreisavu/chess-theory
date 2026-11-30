import ChessTheory
import ChessNotation

/-! Main-line parsing and incremental game replay. -/
namespace ChessTheory.Tests

private def sq (s : String) : Square := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard match PGN.load "[Result \"0-1\"]\n\n1.f3 (1. e4 e5) e5 {main} 2. g4?! Qh4# 0-1" >>= PGN.Replay.finish with
  | .ok r => r.ply == 4 && r.position.inCheck .white && r.position.legalMoves.isEmpty
  | .error _ => false

#guard match PGN.load "1. e4 e5 2. Qh8 *" with
  | .ok r => match r.step with
    | .ok (some (_, next)) => next.ply == 1 && next.position.enPassant == some (sq "e3") &&
        !next.finish.isOk
    | _ => false
  | .error _ => false

#guard !(PGN.load "99.e4 *").isOk
#guard match PGN.load "% skipped\n[ Event \"Test\" ]\n1 . e4$1$14 e5*" >>= PGN.Replay.finish with
  | .ok r => r.ply == 2 && r.position.fullmove == 2 &&
      r.position.enPassant == some (sq "e6")
  | .error _ => false

#guard match PGN.load ("[SetUp \"1\"]\n[FEN \"4k3/8/8/8/8/8/8/R3K3 b - - 5 42\"]\n" ++
    "42... Kf7 *") >>= PGN.Replay.finish with
  | .ok r => r.position.fullmove == 43 && r.position.halfmove == 6
  | .error _ => false

#guard match PGN.load "1. f3 e5 2. g4 Qh4# 0-1" >>= PGN.Replay.finish with
  | .ok replay => (replay.position.checkForcedLine []).toOption == some (.checkmate .black)
  | .error _ => false

end ChessTheory.Tests
