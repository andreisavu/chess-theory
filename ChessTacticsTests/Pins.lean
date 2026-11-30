import Chess
import ChessTactics

/-! Absolute pins and attacks opened by a move. -/
namespace Chess.Tests

#guard match FEN.parse "k3r3/8/8/8/8/8/4R3/4K3 w - - 0 1" with
  | .ok pos => pos.board.absolutePins .white == [⟨square "e1", square "e2", square "e8", .north⟩] &&
      (pos.play ⟨square "e2", square "e8", none⟩).isOk &&
      !(pos.play ⟨square "e2", square "d2", none⟩).isOk
  | .error _ => false

#guard match FEN.parse "k3r3/8/8/8/4P3/8/4R3/4K3 w - - 0 1" with
  | .ok pos => (pos.board.absolutePins .white).isEmpty
  | .error _ => false

#guard match FEN.parse "8/8/8/R2pP2k/8/8/8/4K3 w - d6 0 2" with
  | .ok pos =>
    let revealed := pos.discoveredAttacks ⟨square "e5", square "d6", none⟩
    (revealed.toOption.any (·.contains (square "a5", square "h5"))) &&
      !(pos.discoveredAttacks ⟨square "e5", square "d7", none⟩).isOk
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/8/R3K3 w - - 0 1" with
  | .ok pos => (pos.discoveredAttacks ⟨square "a1", square "a2", none⟩).toOption == some []
  | .error _ => false

end Chess.Tests
