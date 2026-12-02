import Chess.Move

namespace Chess.KPK

/-- Board, turn, and special rights agree. Validity is required separately. -/
def SameState (p q : Position) : Prop :=
  p.board = q.board ∧ p.turn = q.turn ∧ p.castling = q.castling ∧ p.enPassant = q.enPassant

theorem SameState.symm {p q : Position} (h : SameState p q) : SameState q p :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem SameState.trans {p q r : Position} (a : SameState p q) (b : SameState q r) : SameState p r :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩

/-- A consistent board can be transferred to another admissible clock setting. -/
theorem SameState.valid {p q : Position} (h : SameState p q) (valid : p.LocallyConsistent)
    (ep : p.enPassant = none) (pos : 0 < q.fullmove)
    (bound : q.halfmove ≤ 2*(q.fullmove-1) + (if q.turn == .black then 1 else 0)) :
    q.LocallyConsistent := by
  have eq : q = {p with halfmove := q.halfmove, fullmove := q.fullmove} := by
    cases p; cases q; simp_all [SameState]
  have good := valid.withClocks ep q.halfmove q.fullmove pos (by simpa only [h.2.1] using bound)
  rwa [← eq] at good

/-- Ordinary king moves transfer between valid clock settings. -/
theorem SameState.kingPlay {p q t : Position} {m : Move} (same : SameState p t)
    (valid : t.LocallyConsistent) (rights : p.castling = {})
    (source : p.board m.source = some ⟨p.turn,.king⟩) (played : p.play m = .ok q) :
    ∃ u, t.play m = .ok u ∧ SameState q u := by
  have tr := Position.king_step_of_play source rights played
  have own : t.board m.source = some ⟨t.turn,.king⟩ := by rw [← same.1, ← same.2.1]; exact source
  have target : (p.board m.to).any (fun pc => pc.color == p.turn || pc.kind == .king) = false := by
    cases dst : (p.board m.to).any _ with
    | false => rfl
    | true =>
      have core := Position.moveCore_of_play played
      simp [Position.moveCore,source,dst,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at core
  let u := {t with board := (t.board.place m.source none).place m.to (some ⟨t.turn,.king⟩)
                   turn := t.turn.opponent, enPassant := none
                   halfmove := if (t.board m.to).isSome then 0 else t.halfmove+1
                   fullmove := t.fullmove + (if t.turn == Color.black then 1 else 0)}
  have eq : SameState q u := ⟨by simp [u,tr.board,same.1,same.2.1],
    by simp [u,tr.turn,same.2.1],by simp [u,tr.preservesEmptyCastling rights,← same.2.2.1,rights],
    tr.noEnPassant⟩
  obtain ⟨pos,elapsed⟩ := valid.clockBounds
  have good : u.LocallyConsistent := by
    apply eq.valid (Position.play_preserves_localConsistency played) tr.noEnPassant
    · dsimp [u]; omega
    · cases color : t.turn <;> simp [u,color,Color.opponent] at elapsed ⊢ <;> split <;> omega
  refine ⟨u,?_,eq⟩
  have moveEq : m = ⟨m.source,m.to,none⟩ := by have hp := tr.noPromotion; cases m; simp_all
  rw [moveEq]
  exact t.play_king_step _ _ (same.2.2.1 ▸ rights) own (same.1 ▸ same.2.1 ▸ target)
    (same.2.1 ▸ tr.step) valid good

end Chess.KPK
