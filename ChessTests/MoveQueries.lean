import Chess

/-! Filtered move queries reuse legal board transitions. -/
namespace Chess.Tests

#guard (Position.initial.legalMovesFrom (square "e2")).map (·.1.to) == [square "e3", square "e4"]
#guard (Position.initial.legalMovesTo (square "e4")).map (·.1.source) == [square "e2"]
#guard Position.initial.legalCaptures.isEmpty

#guard match FEN.parse "4k3/8/3n4/3pP3/8/8/8/4K3 w - - 0 2" with
  | .ok pos => pos.legalCaptures.map (·.1) == [⟨square "e5", square "d6", none⟩]
  | .error _ => false

#guard match FEN.parse "4k3/8/8/3pP3/8/8/8/4K3 w - d6 0 2" with
  | .ok pos => pos.legalCaptures.map (·.1) == [⟨square "e5", square "d6", none⟩]
  | .error _ => false

#guard match FEN.parse "4k3/P7/8/8/8/8/8/4K3 w - - 0 1" with
  | .ok pos => pos.promotionMoves.map (·.1.promotion) ==
      [some .queen, some .rook, some .bishop, some .knight]
  | .error _ => false

#guard match FEN.parse "7k/5K2/8/6Q1/8/8/8/8 w - - 149 76" with
  | .ok pos =>
    let mate : Move := ⟨square "g5", square "g7", none⟩
    let stale : Move := ⟨square "g5", square "g6", none⟩
    (pos.matesInOne.map (·.1)).contains mate &&
      (pos.checkingMoves.map (·.1)).contains mate &&
      (match pos.play stale with
       | .ok next => next.status == .stalemate && !(pos.matesInOne.map (·.1)).contains stale
       | .error _ => false)
  | .error _ => false

end Chess.Tests
