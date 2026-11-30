import Chess.Move

namespace Chess

/-- A lone king cannot move if every ordinary king step would leave its side in
check and both castling rights are absent. The hypothetical placement removes the old
king and overwrites the destination, accounting for discovered rays and captures. -/
theorem Position.loneKing_hasLegalMove_false (pos : Position) (king : Square)
    (onlyKing : ∀ s pc, pos.board s = some pc → pc.color = pos.turn →
      s = king ∧ pc.kind = .king)
    (rights : ∀ wing, pos.castling.has pos.turn wing = false)
    (covered : ∀ t, (Piece.mk pos.turn .king).attacksOnEmptyBoard king t = true →
      ({pos with board := (pos.board.place king none).place t (some ⟨pos.turn, .king⟩)}
        : Position).inCheck pos.turn = true) : pos.hasLegalMove = false := by
  cases available : pos.hasLegalMove with
  | false => rfl
  | true =>
    obtain ⟨move, next, played⟩ := Position.exists_play_of_hasLegalMove available
    have transition := Position.loneKing_step onlyKing rights played
    have checked := covered move.to transition.step
    have safe := transition.safe
    simp only [Position.inCheck, transition.board] at checked safe
    simp [safe] at checked

end Chess
