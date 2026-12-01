import ChessKingKnightKing.Flight

namespace Chess.KNK

private theorem checked_iff {p : Position} {c : Color} :
    p.inCheck c = true ↔ ∃ s t kind, p.board s = some ⟨c,.king⟩ ∧
      p.board t = some ⟨c.opponent,kind⟩ ∧ p.board.attacksFrom t s = true := by
  constructor
  · intro check
    obtain ⟨s,_,hit⟩ := List.any_eq_true.mp check
    obtain ⟨king,threat⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨t,_,src⟩ := List.any_eq_true.mp threat
    change ((p.board t).any (·.color == c.opponent) && p.board.attacksFrom t s) = true at src
    obtain ⟨color,attack⟩ := Bool.and_eq_true_iff.mp src
    cases occ : p.board t with
    | none => simp [occ] at color
    | some pc =>
      rcases pc with ⟨side,kind⟩
      simp [occ] at color
      subst side
      exact ⟨s,t,kind,by simpa using king,occ,attack⟩
  · rintro ⟨_,_,_,king,attacker,hit⟩
    exact Position.inCheck_of_attacksFrom king attacker hit

/-- The only possible attacks on the defending king come from the other king
or from the surviving knight. -/
theorem defenderCheck {p : Position} {side a b n} (layout : p.board = board side a b n)
    (ab : a ≠ b) (na : n ≠ some a) (nb : n ≠ some b) :
    p.inCheck side.opponent = true ↔ kingStep a b = true ∨ ∃ t, n = some t ∧ jump t b = true := by
  rw [checked_iff]
  simp only [Color.opponent_opponent]
  constructor
  · rintro ⟨s,t,kind,king,attacker,hit⟩
    rw [Board.attacksFrom,attacker] at hit
    rw [layout] at king attacker
    simp only [board] at king attacker
    cases side <;> split at king <;> simp_all [Color.opponent] <;>
      repeat' first | split at king | split at attacker
    all_goals simp_all [PieceKind.isSlider,kingStep,jump,Piece.attacksOnEmptyBoard] <;> subst kind <;> simp_all
  · intro h
    have kb : p.board b = some ⟨side.opponent,.king⟩ := by simp [layout,board,ab.symm]
    rcases h with adj | ⟨t,rfl,attack⟩
    · have ka : p.board a = some ⟨side,.king⟩ := by simp [layout,board]
      exact ⟨b,a,.king,kb,ka,by simpa [Board.attacksFrom,ka,PieceKind.isSlider,kingStep,Piece.attacksOnEmptyBoard] using adj⟩
    · have nd : t ≠ a ∧ t ≠ b := by simpa using And.intro na nb
      have kn : p.board t = some ⟨side,.knight⟩ := by simp [layout,board,nd.1,nd.2]
      exact ⟨b,t,.knight,kb,kn,by simpa [Board.attacksFrom,kn,PieceKind.isSlider,jump,Piece.attacksOnEmptyBoard] using attack⟩

/-- The lone defending king can check only by adjacency. -/
theorem attackerCheck {p : Position} {side a b n} (layout : p.board = board side a b n)
    (ab : a ≠ b) : p.inCheck side = true ↔ kingStep a b = true := by
  rw [checked_iff]
  have dx : fileGap b a = fileGap a b := Nat.add_comm _ _
  have dy : rankGap b a = rankGap a b := Nat.add_comm _ _
  constructor
  · rintro ⟨s,t,kind,king,attacker,hit⟩
    rw [Board.attacksFrom,attacker] at hit
    rw [layout] at king attacker
    simp only [board] at king attacker
    cases side <;> repeat' first | split at king | split at attacker
    all_goals simp_all [Color.opponent,PieceKind.isSlider,kingStep,Piece.attacksOnEmptyBoard] <;> subst kind <;> simp_all
  · intro adj
    have ka : p.board a = some ⟨side,.king⟩ := by simp [layout,board]
    have kb : p.board b = some ⟨side.opponent,.king⟩ := by simp [layout,board,ab.symm]
    exact ⟨a,b,.king,ka,kb,by simpa [Board.attacksFrom,kb,PieceKind.isSlider,kingStep,
      Piece.attacksOnEmptyBoard,dx,dy] using adj⟩

end Chess.KNK
