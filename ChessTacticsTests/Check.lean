import ChessTheory
import ChessTactics

/-! Check explanations, including en passant as an evasion. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard Position.initial.evasions.isEmpty

#guard match FEN.parse "4r2k/8/8/8/1b6/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.checkers .white == [sq "b4", sq "e8"] &&
      pos.inDoubleCheck .white && !pos.evasions.isEmpty &&
      pos.evasions.all (fun (_, kind) => kind == .kingMove)
  | .error _ => false

#guard match FEN.parse "k7/8/8/3pP3/4K3/8/8/8 w - d6 0 2" with
  | .ok pos => pos.checkers .white == [sq "d5"] &&
      pos.evasions.contains (⟨sq "e5", sq "d6", none⟩, .captureChecker)
  | .error _ => false

#guard match FEN.parse "4r2k/8/8/8/8/8/2B5/4K3 w - - 0 1" with
  | .ok pos => pos.evasions.contains (⟨sq "c2", sq "e4", none⟩, .interposition)
  | .error _ => false

#guard match FEN.parse "7k/8/8/8/8/8/4r3/4K3 w - - 0 1" with
  | .ok pos => pos.evasions.contains (⟨sq "e1", sq "e2", none⟩, .kingMove)
  | .error _ => false

#guard match FEN.parse "3r3k/8/8/8/8/1b6/2B5/3K4 w - - 0 1" with
  | .ok pos => pos.checkers .white == [sq "d8"] &&
      !(pos.evasions.any (fun (m, _) => m.source == sq "c2" && m.to == sq "d3"))
  | .error _ => false

end ChessTheory.Tests
