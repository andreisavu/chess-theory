import ChessTheory

/-! Replay after automatic endings, claims, and repetition identity. -/
namespace ChessTheory.Tests

private def setup (fen moves : String) : String :=
  "[SetUp \"1\"]\n[FEN \"" ++ fen ++ "\"]\n" ++ moves

private def finish (pgn : String) : Except String PGN.Replay :=
  PGN.load pgn >>= PGN.Replay.finish

private def outcome (pgn : String) : Except String (Option GameOutcome) :=
  finish pgn >>= PGN.Replay.outcome

private def cycle := "Nf3 Nf6 Ng1 Ng8 "
private def cycles (n : Nat) := String.join (List.replicate n cycle)

#guard match finish (cycles 2 ++ "*") with
  | .ok r => (r.position.drawClaims r.prior).threefold &&
      (r.position.automaticDraw r.prior).isNone
  | .error _ => false

#guard (outcome (cycles 4 ++ "1/2-1/2")).toOption ==
  some (some (.finished .draw (.automaticDraw .fivefoldRepetition)))
#guard !(finish (cycles 4 ++ "e4 1-0")).isOk

private def bareKings := "7k/8/8/8/8/8/8/K7 w - - 0 1"
#guard !(finish (setup bareKings "1. Kb1 1-0")).isOk
#guard (outcome (setup bareKings "1/2-1/2")).toOption ==
  some (some (.finished .draw (.automaticDraw .deadPosition)))

private def rookClock := "7k/8/8/8/8/8/8/KR6 w - - 149 76"
#guard match PGN.load (setup rookClock "76. Rb2 Kh7 *") >>= PGN.Replay.step with
  | .ok (some (_, next)) =>
    next.ply == 1 && (match next.step with
      | .error msg => msg.startsWith "ply 2:"
      | .ok _ => false)
  | _ => false
#guard (outcome (setup rookClock "76. Rb2 1/2-1/2")).toOption ==
  some (some (.finished .draw (.automaticDraw .seventyFiveMoves)))

#guard match FEN.parse rookClock with
  | .ok pos => (pos.drawClaims []).fiftyMoves && (pos.automaticDraw []).isNone
  | .error _ => false

#guard (outcome (setup "rnbqkbnr/pppp1ppp/8/4p3/6P1/5P2/PPPPP2P/RNBQKBNR b KQkq - 149 76"
    "76... Qh4# 0-1")).toOption == some (some (.finished (.win .black) .checkmate))

#guard match FEN.parse "4r1k1/8/8/3pP3/8/8/8/4K3 w - d6 0 2",
    FEN.parse "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 2" with
  | .ok pinned, .ok free =>
    pinned.repetitionKey == ({ pinned with enPassant := none }).repetitionKey &&
    free.repetitionKey != ({ free with enPassant := none }).repetitionKey
  | _, _ => false

#guard match FEN.parse "7k/5K2/8/6Q1/8/8/8/8 w - - 99 76" with
  | .ok pos => match SAN.play pos "Qg7#" with
    | .ok (move, next) => next.status == .checkmate .white &&
        (pos.drawClaimsAfter [] move).toOption == some ⟨false, true⟩
    | .error _ => false
  | .error _ => false

end ChessTheory.Tests
