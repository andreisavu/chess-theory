import ChessTheory
import ChessTactics

/-! Absolute pins and attacks opened by a move. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard match FEN.parse "k3r3/8/8/8/8/8/4R3/4K3 w - - 0 1" with
  | .ok pos => pos.board.absolutePins .white == [⟨sq "e1", sq "e2", sq "e8", .north⟩] &&
      (pos.play ⟨sq "e2", sq "e8", none⟩).isOk &&
      !(pos.play ⟨sq "e2", sq "d2", none⟩).isOk
  | .error _ => false

#guard match FEN.parse "k3r3/8/8/8/4P3/8/4R3/4K3 w - - 0 1" with
  | .ok pos => (pos.board.absolutePins .white).isEmpty
  | .error _ => false

#guard match FEN.parse "8/8/8/R2pP2k/8/8/8/4K3 w - d6 0 2" with
  | .ok pos =>
    let revealed := pos.discoveredAttacks ⟨sq "e5", sq "d6", none⟩
    (revealed.toOption.any (·.contains (sq "a5", sq "h5"))) &&
      !(pos.discoveredAttacks ⟨sq "e5", sq "d7", none⟩).isOk
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/8/R3K3 w - - 0 1" with
  | .ok pos => (pos.discoveredAttacks ⟨sq "a1", sq "a2", none⟩).toOption == some []
  | .error _ => false

end ChessTheory.Tests
