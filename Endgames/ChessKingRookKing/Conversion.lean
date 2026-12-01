import ChessKingRookKing.WinningStrategy

namespace Chess.KRK

/-- A conversion strategy can choose freely outside KRK. Once an admitted
White turn is reached, agreement with the KRK selector suffices. -/
theorem Start.forcesMate_of_agrees {choose : Position → Move} (fallback : Position → Move)
    (agrees : ∀ p, Start p → choose p = strategy fallback p) {p : Position} (start : Start p) :
    ForcesMate .white choose p := by
  have win := start.forcesMate fallback
  suffices lift : (Start p ∨ (p.turn = .black ∧ ∀ m q, p.play m = .ok q → Start q)) →
      ForcesMate .white choose p from lift (.inl start)
  clear start
  induction win with
  | mate ending => exact fun _ => .mate ending
  | @attack p q turn played _ ih =>
    rintro (s | ⟨black,_⟩)
    · obtain ⟨m,next,legal,fixed,finish⟩ := s.strategyRound
      rw [fixed fallback] at played
      rw [played] at legal
      cases legal
      apply ForcesMate.attack turn (by rwa [agrees p s,fixed fallback])
      rcases finish with mate | ⟨black,_,replies⟩
      · exact .mate mate
      · exact ih (.inr ⟨black,replies⟩)
    · simp [turn] at black
  | defend turn live _ ih =>
    rintro (s | ⟨_,replies⟩)
    · have white := s.whiteTurn
      simp [white,Color.opponent] at turn
    · exact .defend turn live fun m q legal => ih m q legal (.inl (replies m q legal))

/-- A fixed strategy has already converted on a playable Black turn when
only KRK remains and the black king cannot capture the rook. -/
theorem Placement.forcesMate_afterConversion {p : Position} {w r k} (h : Placement p.board w r k)
    (black : p.turn = .black) (rights : p.castling = {}) (live : p.status = .playable)
    (safe : (p.play ⟨k,r,none⟩).isOk = false) {choose : Position → Move}
    (fallback : Position → Move) (agrees : ∀ q, Start q → choose q = strategy fallback q) :
    ForcesMate .white choose p :=
  .defend black live fun _ _ legal =>
    (h.start_after_safe_reply black rights safe legal).1.forcesMate_of_agrees fallback agrees

end Chess.KRK
