import ChessTheory
import ChessTactics

/-! Geometric motifs and legally opened checks. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard match FEN.parse "7k/8/2r1q3/8/3N4/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.board.forkTargets (sq "d4") == [sq "c6", sq "e6"] &&
      (pos.board.forkTargets (sq "h8")).isEmpty
  | .error _ => false

private def value : PieceKind → Int
  | .queen => 9
  | .rook => 5
  | _ => 1

#guard match FEN.parse "7k/8/8/8/r7/8/q7/R3K3 b - - 0 1" with
  | .ok pos =>
    let board := pos.board
    board.skewers (sq "a1") value == [⟨sq "a1", sq "a2", sq "a4", .north⟩] &&
      ((board.place (sq "a2") (some ⟨.black, .pawn⟩)).skewers (sq "a1") value).isEmpty &&
      ((board.place (sq "a3") (some ⟨.white, .pawn⟩)).skewers (sq "a1") value).isEmpty
  | .error _ => false

#guard match FEN.parse "8/8/8/R2pP2k/8/8/8/4K3 w - d6 0 2" with
  | .ok pos => (pos.discoveredCheckers ⟨sq "e5", sq "d6", none⟩).toOption == some [sq "a5"]
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/8/R3K3 w - - 0 1" with
  | .ok pos => (pos.discoveredCheckers ⟨sq "a1", sq "a8", none⟩).toOption == some []
  | .error _ => false

end ChessTheory.Tests
