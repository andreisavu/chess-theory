import ChessKingRookKing.PlacementValidation

/-! Board-level White-to-move domain for the strategy. Sections 2–4 of
[Marić, Janičić and Maliković](https://poincare.matf.bg.ac.rs/~janicic/papers/2015-cade-krk.pdf)
start from a legal position with the rook present. Here the board has eight
files and ranks, no special rights, and locally consistent move clocks. -/
namespace Chess.KRK

/-- Starting positions, including those where White must first save the rook. -/
structure Start (p : Position) : Prop where
  /-- White chooses the first move. -/
  whiteTurn : p.turn = .white
  /-- Castling is outside the endgame model. -/
  noCastling : p.castling = {}
  /-- The position has no en passant target. -/
  noEnPassant : p.enPassant = none
  /-- The ordinary board validator accepts this position. -/
  consistent : p.LocallyConsistent
  /-- Exactly the two kings and White's rook occupy the board. -/
  pieces : ∃ w r k, Placement p.board w r k

/-- Under the material, turn and special-rights hypotheses, the starting
condition amounts to admissible clocks and neither white piece checking Black.
A rook behind its own king can be aligned with the black king. -/
theorem start_iff_of_placement {p : Position} {w r k : Square}
    (h : Placement p.board w r k) (turn : p.turn = .white)
    (rights : p.castling = {}) (ep : p.enPassant = none) :
    Start p ↔ 0 < p.fullmove ∧ p.halfmove ≤ 2 * (p.fullmove - 1) ∧
      p.board.attacksFrom w k = false ∧ p.board.attacksFrom r k = false := by
  constructor
  · intro start
    obtain ⟨positive, elapsed⟩ := start.consistent.clockBounds
    have safe := start.consistent.previousMover_not_inCheck
    simp [turn, Color.opponent] at safe
    have noAttack {s : Square} {kind : PieceKind} (occ : p.board s = some ⟨.white, kind⟩) :
        p.board.attacksFrom s k = false := by
      cases attack : p.board.attacksFrom s k with
      | false => rfl
      | true =>
        have check := Position.inCheck_of_attacksFrom h.blackKing occ attack
        simp [safe] at check
    exact ⟨positive, by simpa [turn] using elapsed, noAttack h.whiteKing, noAttack h.whiteRook⟩
  · rintro ⟨positive, elapsed, kings, rook⟩
    refine ⟨turn, rights, ep, h.valid_of_safe rights ep positive (by simpa [turn] using elapsed) ?_,
      ⟨w,r,k,h⟩⟩
    rw [turn]
    apply List.any_eq_false.mpr
    intro king _
    by_cases occ : p.board king = some ⟨.black,.king⟩
    · have eq := (h.onlyBlack occ rfl).1
      subst king
      suffices p.board.attacked .white k = false by simpa [h.blackKing, Color.opponent] using this
      apply List.any_eq_false.mpr
      intro s _
      change ¬((p.board s).any (·.color == .white) && p.board.attacksFrom s k) = true
      by_cases sw : s = w <;> by_cases sr : s = r <;> by_cases sk : s = k <;>
        simp_all [h.blackKing, h.empty]
    · simp [Color.opponent, occ]

end Chess.KRK
