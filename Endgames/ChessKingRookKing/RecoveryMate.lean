import ChessKingRookKing.EscapeContinuation

namespace Chess.KRK

/-- Immediate mate, preparation, and basic play are winning. It suffices
to win the landing of every actual recovery round from this start. -/
theorem Start.forcesMate_of_recovery {p : Position} (s : Start p) (fallback : Position → Move)
    (win : ∀ {rule next}, RecoveryRound p rule next → ForcesMate .white (strategy fallback) next) :
    ForcesMate .white (strategy fallback) p := by
  have early (available : (∃ m q, p.play m = .ok q ∧ q.status = .checkmate .white) ∨
      (∃ m q, p.play m = .ok q ∧ readyToMate q = true)) : ForcesMate .white (strategy fallback) p :=
    (mateInTwoFirst_progress _ s.whiteTurn available).forcesMate (fun _ => False.elim)
  cases mate : immediateMate? p
  case some entry =>
    obtain ⟨_,played,ending⟩ := immediateMate_sound mate
    exact early (.inl ⟨_,_,played,ending⟩)
  cases prep : prepareMate? p
  case some entry =>
    simp only [prepareMate?,s.whiteTurn,↓reduceIte] at prep
    exact early (.inr ⟨_,_,Position.mem_legalMoves_iff.mp (List.mem_of_find?_eq_some prep),
      List.find?_some (p := fun e : Move × Position => readyToMate e.2) prep⟩)
  cases squeeze : selectSqueeze? p
  case some => exact s.forcesMate_of_basic_available (.inl (by simp [squeeze])) fallback
  cases king : selectKingManeuver? p
  case some => exact s.forcesMate_of_basic_available (.inr (by simp [king])) fallback
  cases rook : selectRookManeuver? p with
  | none =>
    have covered := Start.hasStrategyMove p s
    simp [KRK.hasStrategyMove,mate,prep,squeeze,king,rook] at covered
  | some entry =>
    obtain ⟨rule,m,q⟩ := entry
    obtain ⟨w,r,k,h⟩ := s.pieces
    obtain ⟨played,live,_⟩ := selectRookManeuver_survival h s.whiteTurn s.noCastling rook
    have chosen := strategy_plays_rook fallback mate prep squeeze king rook
    apply ForcesMate.attack s.whiteTurn (chosen ▸ played)
    apply ForcesMate.defend (h.after_whiteMove s.whiteTurn s.noCastling played).1 live
    exact fun reply next legal => win ⟨s,mate,prep,squeeze,king,m,q,reply,rook,legal⟩

/-- Recovery leaves an admitted White turn after any legal reply. -/
theorem RecoveryRound.landing_start {p rule next} (round : RecoveryRound p rule next) : Start next := by
  obtain ⟨w,r,k,h⟩ := round.start.pieces
  obtain ⟨_,_,reply,found,legal⟩ := round.moves
  exact ((selectRookManeuver_survival h round.start.whiteTurn round.start.noCastling found).2.2 reply next legal).1

/-- Excluding escape-home-escape suffices for the complete board theorem.
After an escape, further recovery must consist of two homes; an initial
home either pairs with another home or leads to the escape case. -/
theorem Start.forcesMate_of_no_escape_home_escape
    (excluded : ∀ {a b c d}, RecoveryRound a .safe b → RecoveryRound b .home c →
      RecoveryRound c .safe d → False)
    {p : Position} (s : Start p) (fallback : Position → Move) : ForcesMate .white (strategy fallback) p := by
  have afterEscape {a b} (escape : RecoveryRound a .safe b) : ForcesMate .white (strategy fallback) b := by
    apply escape.landing_start.forcesMate_of_recovery fallback
    intro rule c second
    cases escape.home_after_escape second
    apply second.landing_start.forcesMate_of_recovery fallback
    intro thirdRule d third
    cases thirdRule with
    | home => exact (second.two_home_mate third).2.2 fallback
    | safe => exact False.elim (excluded escape second third)
  apply s.forcesMate_of_recovery fallback
  intro rule b first
  cases rule with
  | safe => exact afterEscape first
  | home =>
    apply first.landing_start.forcesMate_of_recovery fallback
    intro secondRule c second
    cases secondRule with
    | safe => exact afterEscape second
    | home => exact (first.two_home_mate second).2.2 fallback

end Chess.KRK
