import Chess
import ChessTactics

/-! Check explanations, including en passant as an evasion. -/
namespace Chess.Tests

#guard Position.initial.evasions.isEmpty

#guard match FEN.parse "4r2k/8/8/8/1b6/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.checkers .white == [square "b4", square "e8"] &&
      pos.inDoubleCheck .white && !pos.evasions.isEmpty &&
      pos.evasions.all (fun (_, kind) => kind == .kingMove)
  | .error _ => false

#guard match FEN.parse "k7/8/8/3pP3/4K3/8/8/8 w - d6 0 2" with
  | .ok pos => pos.checkers .white == [square "d5"] &&
      pos.evasions.contains (⟨square "e5", square "d6", none⟩, .captureChecker)
  | .error _ => false

#guard match FEN.parse "4r2k/8/8/8/8/8/2B5/4K3 w - - 0 1" with
  | .ok pos => pos.evasions.contains (⟨square "c2", square "e4", none⟩, .interposition)
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/4r3/4K3 w - - 0 1" with
  | .ok pos => pos.evasions.contains (⟨square "e1", square "e2", none⟩, .kingMove)
  | .error _ => false

#guard match FEN.parse "3r3k/8/8/8/8/1b6/2B5/3K4 w - - 0 1" with
  | .ok pos => pos.checkers .white == [square "d8"] &&
      !(pos.evasions.any (fun (m, _) => m.source == square "c2" && m.to == square "d3"))
  | .error _ => false

end Chess.Tests
