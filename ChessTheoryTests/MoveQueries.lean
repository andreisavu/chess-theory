import ChessTheory

/-! Filtered move queries reuse legal board transitions. -/
namespace ChessTheory.Tests

private def sq (s : String) := (Square.fromAlgebraic s).getD ⟨0, 0⟩

#guard (Position.initial.legalMovesFrom (sq "e2")).map (·.1.to) == [sq "e3", sq "e4"]
#guard (Position.initial.legalMovesTo (sq "e4")).map (·.1.source) == [sq "e2"]
#guard Position.initial.legalCaptures.isEmpty

#guard match FEN.parse "4k3/8/3n4/3pP3/8/8/8/4K3 w - - 0 2" with
  | .ok pos => pos.legalCaptures.map (·.1) == [⟨sq "e5", sq "d6", none⟩]
  | .error _ => false

#guard match FEN.parse "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 2" with
  | .ok pos => pos.legalCaptures.map (·.1) == [⟨sq "e5", sq "d6", none⟩]
  | .error _ => false

#guard match FEN.parse "4k3/P7/8/8/8/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.promotionMoves.map (·.1.promotion) ==
      [some .queen, some .rook, some .bishop, some .knight]
  | .error _ => false

#guard match FEN.parse "7k/5K2/8/6Q1/8/8/8/8 w - - 149 76" with
  | .ok pos =>
    let mate : Move := ⟨sq "g5", sq "g7", none⟩
    let stale : Move := ⟨sq "g5", sq "g6", none⟩
    (pos.matesInOne.map (·.1)).contains mate &&
      (pos.checkingMoves.map (·.1)).contains mate &&
      (match pos.play stale with
       | .ok next => next.status == .stalemate && !(pos.matesInOne.map (·.1)).contains stale
       | .error _ => false)
  | .error _ => false

end ChessTheory.Tests
