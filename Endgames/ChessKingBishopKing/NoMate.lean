import ChessKingBishopKing.Check
import ChessKingBishopKing.Validation
import Chess.Outcome

namespace Chess.KBK

private theorem canEscape {p : Position} {side a b n} (layout : p.board = board side a b (some n))
    (ab : a ≠ b) (na : n ≠ a) (nb : n ≠ b) (turn : p.turn = side.opponent)
    (rights : p.castling = {}) (valid : p.LocallyConsistent)
    (apart : kingStep a b = false) (check : diagonal n b = true) : p.hasLegalMove = true := by
  obtain ⟨d,step,db,dn,da,far,miss⟩ := flight apart ab check
  have empty : p.board d = none := by simp [layout,board,da,db,dn.symm]
  have king : p.board b = some ⟨p.turn,.king⟩ := by simp [layout,board,ab.symm,turn]
  let q : Position := {p with
    board := (p.board.place b none).place d (some ⟨p.turn,.king⟩)
    turn := p.turn.opponent, enPassant := none, halfmove := p.halfmove + 1
    fullmove := p.fullmove + (if p.turn == .black then 1 else 0)}
  have post : q.board = board side a d (some n) := by
    funext s; simp only [q,layout,Board.place,board,turn]; grind
  have quiet : q.inCheck side.opponent = false := by
    cases h : q.inCheck side.opponent with
    | false => rfl
    | true =>
      have hit := (defenderCheck post da.symm (by simpa) (by simpa using dn.symm)).mp h
      simp [far,miss] at hit
  obtain ⟨positive,elapsed⟩ := valid.clockBounds
  have consistent : q.LocallyConsistent := by
    apply validFlight post na da dn rights rfl
    · dsimp [q]; omega
    · cases t : p.turn <;> simp [q,t,Color.opponent] at elapsed ⊢ <;> omega
    · simpa [q,turn] using quiet
  exact (Position.locallyConsistent_and_hasLegalMove_of_play
    (p.play_quiet_king b d rights king empty step valid consistent)).2

/-- Neither side can be checkmated with this material, for either side to move. -/
theorem Material.noMate {p side} (h : Material p side) (winner : Color) :
    p.status ≠ .checkmate winner := by
  obtain ⟨a,b,n,ab,na,nb,layout⟩ := h.placement
  intro ending
  simp only [Position.status] at ending
  split at ending <;> try contradiction
  rename_i accepted
  have valid : p.LocallyConsistent := by
    cases v : p.validate with
    | ok u => cases u; exact v
    | error msg => simp [v,Except.isOk,Except.toBool] at accepted
  split at ending <;> try contradiction
  rename_i noMove
  split at ending <;> try contradiction
  rename_i checked
  have previous := valid.previousMover_not_inCheck
  by_cases own : p.turn = side
  · rw [own] at previous checked
    have adj := (attackerCheck layout ab).mp checked
    have both := (defenderCheck layout ab na nb).mpr (.inl adj)
    simp [previous] at both
  · have turn : p.turn = side.opponent := by cases t : p.turn <;> cases side <;> simp_all [Color.opponent]
    rw [turn,Color.opponent_opponent] at previous
    have apart : kingStep a b = false := by
      cases adj : kingStep a b with
      | false => rfl
      | true => exact absurd ((attackerCheck layout ab).mpr adj) (by simp [previous])
    rw [turn] at checked
    obtain adj | ⟨t,rfl,diagonalHit,_⟩ := (defenderCheck layout ab na nb).mp checked
    · simp [apart] at adj
    · exact noMove (canEscape layout ab (by simpa using na) (by simpa using nb) turn h.rights valid apart diagonalHit)

/-- A finite sequence of legal board moves, even if game adjudication would
already have stopped play. -/
inductive Line : Position → Position → Prop where
  /-- The empty line includes the starting board. -/
  | nil (p) : Line p p
  /-- Prefix any legal move to a continuation. -/
  | cons {p q r m} (played : p.play m = .ok q) (tail : Line q r) : Line p r

/-- No legal continuation, even with cooperation, can reach mate for either player. -/
theorem neverMate {p q side} (material : Material p side) (line : Line p q) (winner : Color) :
    q.status ≠ .checkmate winner := by
  induction line with
  | nil => exact material.noMate winner
  | cons played _ ih => exact ih (material.afterPlay played)

/-- A legal last-pawn capture leaving the two kings and the capturing side's
bishop starts a continuation in which checkmate is impossible. -/
theorem afterLastPawnCapture {p q r : Position} {m : Move} {a b n : Square}
    (capture : p.board m.to = some ⟨p.turn.opponent,.pawn⟩ ∧ p.play m = .ok q)
    (rights : q.castling = {}) (ab : a ≠ b) (na : n ≠ a) (nb : n ≠ b)
    (layout : q.board = board p.turn a b (some n)) (line : Line q r) (winner : Color) :
    ∃ next, p.play m = .ok next ∧ Line next r ∧ r.status ≠ .checkmate winner := by
  exact ⟨q,capture.2,line,neverMate (side := p.turn)
    ⟨rights,a,b,some n,ab,by simpa,by simpa,layout⟩ line winner⟩

end Chess.KBK
