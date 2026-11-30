import ChessKingRookKing.Coverage

namespace Chess.KRK

/-- On every admitted board the strategy itself supplies a legal move, for
every possible fallback. The same move and successor witness all fallbacks. -/
theorem Start.strategyStep {p : Position} (start : Start p) :
    ∃ m q, p.play m = .ok q ∧ ∀ fallback, strategy fallback p = m := by
  have covered := Start.hasStrategyMove p start
  obtain ⟨w,r,k,h⟩ := start.pieces
  cases mate : immediateMate? p
  case some entry =>
    refine ⟨entry.1,entry.2,(immediateMate_sound mate).2.1,?_⟩
    intro fallback
    simp [strategy, kingManeuverFirst, squeezeFirst, mateInTwoFirst, mateFirst, mate]
  cases prep : prepareMate? p
  case some entry =>
    refine ⟨entry.1,entry.2,?_,?_⟩
    · simp only [prepareMate?,start.whiteTurn,↓reduceIte] at prep
      exact Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some prep)
    · intro fallback
      simp [strategy, kingManeuverFirst, squeezeFirst, mateInTwoFirst, mateFirst, mate, prep]
  cases squeeze : selectSqueeze? p
  case some entry =>
    refine ⟨entry.1,entry.2,(selectSqueeze_optimal h start.whiteTurn squeeze).1,?_⟩
    intro fallback
    simp [strategy, kingManeuverFirst, squeezeFirst, mateInTwoFirst, mateFirst, mate, prep, squeeze]
  cases king : selectKingManeuver? p
  case some entry =>
    refine ⟨entry.2.1,entry.2.2,(selectKingManeuver_priority h start.whiteTurn king).1,?_⟩
    intro fallback
    simp [strategy, kingManeuverFirst, squeezeFirst, mateInTwoFirst, mateFirst, mate, prep, squeeze, king]
  cases rook : selectRookManeuver? p
  case some entry =>
    exact ⟨entry.2.1,entry.2.2,(selectRookManeuver_priority h start.whiteTurn rook).1,
      fun fallback => strategy_plays_rook fallback mate prep squeeze king rook⟩
  case none => simp [KRK.hasStrategyMove,mate,prep,squeeze,king,rook] at covered

end Chess.KRK
