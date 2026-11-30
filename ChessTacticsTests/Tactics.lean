import Chess
import ChessTactics

/-! Geometric motifs and legally opened checks. -/
namespace Chess.Tests

#guard match FEN.parse "7k/8/2r1q3/8/3N4/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.board.forkTargets (square "d4") == [square "c6", square "e6"] &&
      (pos.board.forkTargets (square "h8")).isEmpty
  | .error _ => false

private def value : PieceKind → Int
  | .queen => 9
  | .rook => 5
  | _ => 1

#guard match FEN.parse "7k/8/8/8/r7/8/q7/R3K3 b - - 0 1" with
  | .ok pos =>
    let board := pos.board
    board.skewers (square "a1") value == [⟨square "a1", square "a2", square "a4", .north⟩] &&
      ((board.place (square "a2") (some ⟨.black, .pawn⟩)).skewers (square "a1") value).isEmpty &&
      ((board.place (square "a3") (some ⟨.white, .pawn⟩)).skewers (square "a1") value).isEmpty
  | .error _ => false

#guard match FEN.parse "8/8/8/R2pP2k/8/8/8/4K3 w - d6 0 2" with
  | .ok pos => (pos.discoveredCheckers ⟨square "e5", square "d6", none⟩).toOption == some [square "a5"]
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/8/R3K3 w - - 0 1" with
  | .ok pos => (pos.discoveredCheckers ⟨square "a1", square "a8", none⟩).toOption == some []
  | .error _ => false

end Chess.Tests
