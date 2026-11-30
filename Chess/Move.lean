import Chess.Castling
import Chess.Validation
import Chess.LoneKingTransition

/-! Orthodox legal transitions and their enumeration. -/
namespace Chess

private def playCore (pos : Position) (m : Move) : Except String Position := do
  let some p := pos.board m.source | throw "no piece on the origin square"
  if p.color != pos.turn then throw "wrong side to move"
  let target := pos.board m.to
  if target.any (fun q => q.color == p.color || q.kind == .king) then
    throw "cannot capture a friendly piece or a king"
  let promoting := p.kind == .pawn && m.to.rank == p.color.opponent.homeRank
  let kind ← match promoting, m.promotion with
    | false, none => pure p.kind
    | true, some k => pure k.kind
    | _, _ => throw "invalid or missing promotion"
  let mut enPassant := none
  let mut captured := target.isSome
  let mut board := pos.board.place m.source none
  let castling := p.kind == .king && fileGap m.source m.to == 2
  if castling then
    board ← pos.castleBoard m
  else
    if p.kind == .pawn then
      if p.attacksOnEmptyBoard m.source m.to then
        if target.isNone then
          let victim : Square := ⟨m.to.file, m.source.rank⟩
          if pos.enPassant != some m.to ||
              m.to.rank != (if p.color == .white then 5 else 2) ||
              pos.board victim != some ⟨p.color.opponent, .pawn⟩ then
            throw "no en passant capture on that square"
          board := board.place victim none
          captured := true
      else
        let some steps := pawnAdvance p.color m.source m.to | throw "invalid pawn move"
        if target.isSome then throw "pawn advance is blocked"
        if steps == 2 then
          let passed : Square := ⟨m.source.file, if p.color == .white then 2 else 5⟩
          if (pos.board passed).isSome then throw "double pawn advance is blocked"
          enPassant := some passed
    else if !p.attacksOnEmptyBoard m.source m.to || (p.kind.isSlider && !pos.board.hasUnobstructedLine m.source m.to) then
      throw "invalid movement or blocked path"
    board := board.place m.to (some ⟨p.color, kind⟩)
  let next := { pos with
    board := board
    turn := p.color.opponent
    castling := Position.castlingAfter pos m p
    enPassant := enPassant
    halfmove := if p.kind == .pawn || captured then 0 else pos.halfmove + 1
    fullmove := pos.fullmove + (if p.color == .black then 1 else 0) }
  if next.inCheck p.color then throw "move leaves the king in check"
  return next

private def checkedSuccessor (pos : Position) (m : Move) : Except String Position :=
  match playCore pos m with
  | .error msg => .error msg
  | .ok next =>
    match next.validate with
    | .error msg => .error msg
    | .ok () => .ok next

/-- Validate the position, then validate and apply a coordinate move. -/
def Position.play (pos : Position) (m : Move) : Except String Position :=
  match pos.validate with
  | .error msg => .error msg
  | .ok () => checkedSuccessor pos m

/-- Every successful move returns a locally consistent position. -/
theorem Position.play_preserves_localConsistency {pos next : Position} {m : Move}
    (h : pos.play m = .ok next) : next.LocallyConsistent := by
  unfold Position.play checkedSuccessor at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp_all [Position.LocallyConsistent]

/-- A quiet White rook move with no castling rights. The successor keeps the fullmove
number and increments the halfmove clock. -/
theorem Position.play_quiet_white_rook (p : Position) (a b : Square)
    (turn : p.turn = .white) (rights : p.castling = {})
    (source : p.board a = some ⟨.white, .rook⟩) (empty : p.board b = none)
    (pattern : (Piece.mk .white .rook).attacksOnEmptyBoard a b = true)
    (clear : p.board.hasUnobstructedLine a b = true) (valid : p.LocallyConsistent) :
    let q : Position := { p with
      board := (p.board.place a none).place b (some ⟨.white, .rook⟩)
      turn := .black, enPassant := none, halfmove := p.halfmove + 1 }
    q.LocallyConsistent → p.play ⟨a, b, none⟩ = .ok q := by
  intro q nextValid
  have safe : q.inCheck .white = false := nextValid.previousMover_not_inCheck
  have kept : Position.castlingAfter p ⟨a, b, none⟩ ⟨.white, .rook⟩ = p.castling := by
    simp [Position.castlingAfter, rights, List.foldl_cons, CastlingRights.clear]
  have moved : playCore p ⟨a, b, none⟩ = .ok q := by
    simp [playCore, source, turn, empty, pattern, clear, PieceKind.isSlider, kept,
      bind, Except.bind, pure, Except.pure]
    change (if q.inCheck .white then _ else _) = _
    rw [safe]
    rfl
  simp [Position.play, show p.validate = .ok () from valid, checkedSuccessor, moved,
    show q.validate = .ok () from nextValid]

/-- An ordinary king step, including captures, with empty castling rights, for either side. -/
theorem Position.play_king_step (p : Position) (a b : Square)
    (rights : p.castling = {}) (source : p.board a = some ⟨p.turn, .king⟩)
    (target : (p.board b).any (fun pc => pc.color == p.turn || pc.kind == .king) = false) (step : (Piece.mk p.turn .king).attacksOnEmptyBoard a b = true)
    (valid : p.LocallyConsistent) :
    let q : Position := { p with
      board := (p.board.place a none).place b (some ⟨p.turn, .king⟩)
      turn := p.turn.opponent, enPassant := none, halfmove := if (p.board b).isSome then 0 else p.halfmove + 1
      fullmove := p.fullmove + (if p.turn == .black then 1 else 0) }
    q.LocallyConsistent → p.play ⟨a, b, none⟩ = .ok q := by
  intro q nextValid
  have safe : q.inCheck p.turn = false := by simpa [q] using nextValid.previousMover_not_inCheck
  have narrow : (fileGap a b == 2) = false := by
    simp [Piece.attacksOnEmptyBoard] at step
    simp only [beq_eq_false_iff_ne]; omega
  have kept : Position.castlingAfter p ⟨a, b, none⟩ ⟨p.turn, .king⟩ = p.castling := by
    cases side : p.turn <;> simp [Position.castlingAfter, rights, List.foldl_cons, CastlingRights.clear]
  have moved : playCore p ⟨a, b, none⟩ = .ok q := by
    simp [playCore, source, target, step, narrow, kept, PieceKind.isSlider,
      bind, Except.bind, pure, Except.pure]
    change (if q.inCheck p.turn then _ else _) = _
    rw [safe]
    simp [q]
  simp [Position.play, show p.validate = .ok () from valid, checkedSuccessor, moved,
    show q.validate = .ok () from nextValid]

/-- A quiet king step with empty castling rights, for either side. -/
theorem Position.play_quiet_king (p : Position) (a b : Square)
    (rights : p.castling = {}) (source : p.board a = some ⟨p.turn, .king⟩)
    (empty : p.board b = none) (step : (Piece.mk p.turn .king).attacksOnEmptyBoard a b = true)
    (valid : p.LocallyConsistent) :
    let q : Position := { p with
      board := (p.board.place a none).place b (some ⟨p.turn, .king⟩)
      turn := p.turn.opponent, enPassant := none, halfmove := p.halfmove + 1
      fullmove := p.fullmove + (if p.turn == .black then 1 else 0) }
    q.LocallyConsistent → p.play ⟨a, b, none⟩ = .ok q := by
  simpa [empty] using p.play_king_step a b rights source (by simp [empty]) step valid

/-- A successful White rook move relocates that rook, passes the turn, and
preserves empty castling rights. The destination may initially be occupied. -/
theorem Position.whiteRook_transition {p q : Position} {m : Move}
    (played : p.play m = .ok q) (turn : p.turn = .white) (rights : p.castling = {})
    (source : p.board m.source = some ⟨.white, .rook⟩) :
    q.board = (p.board.place m.source none).place m.to (some ⟨.white, .rook⟩) ∧
    q.turn = .black ∧ q.castling = {} := by
  unfold Position.play checkedSuccessor at played
  split at played <;> try contradiction
  split at played <;> try contradiction
  rename_i result core
  split at played <;> try contradiction
  cases played
  have kept : p.castlingAfter m ⟨.white, .rook⟩ = {} := by
    simp [Position.castlingAfter, rights, List.foldl_cons, CastlingRights.clear]
  cases promo : m.promotion <;>
    simp [playCore, source, turn, promo, PieceKind.isSlider, kept,
      bind, Except.bind, pure, Except.pure] at core
  all_goals repeat' split at core
  all_goals first | contradiction | cases core; exact ⟨rfl,rfl,rfl⟩

private def accepted (pos : Position) (m : Move) : Option (Move × Position) :=
  match checkedSuccessor pos m with
  | .ok next => some (m, next)
  | .error _ => none

/-- All legal moves paired with their resulting positions. -/
def Position.legalMoves (pos : Position) : List (Move × Position) :=
  match pos.validate with
  | .error _ => []
  | .ok () => Move.candidates.filterMap (accepted pos)

/-- Whether any legal move exists, stopping at the first accepted candidate. -/
def Position.hasLegalMove (pos : Position) : Bool :=
  match pos.validate with
  | .error _ => false
  | .ok () => Move.candidates.any fun move => (accepted pos move).isSome

/-- Enumeration yields exactly the moves and successors accepted by the validator. -/
theorem Position.mem_legalMoves_iff {pos next : Position} {m : Move} :
    (m, next) ∈ pos.legalMoves ↔ pos.play m = .ok next := by
  unfold Position.legalMoves Position.play
  split
  · simp
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨candidate, _, h⟩
      unfold accepted at h
      split at h
      · rename_i successor hs
        cases h
        exact hs
      · contradiction
    · intro h
      exact ⟨m, m.mem_candidates, by simp [accepted, h]⟩

/-- An accepted move witnesses local consistency and a nonempty set of legal moves. -/
theorem Position.locallyConsistent_and_hasLegalMove_of_play {p q : Position} {m : Move}
    (played : p.play m = .ok q) : p.LocallyConsistent ∧ p.hasLegalMove = true := by
  unfold Position.play at played
  cases valid : p.validate with
  | error msg => simp [valid] at played
  | ok result =>
    cases result
    refine ⟨valid, ?_⟩
    simp only [valid] at played
    unfold Position.hasLegalMove
    rw [valid]
    exact List.any_eq_true.mpr ⟨m, m.mem_candidates, by simp [accepted, played]⟩

/-- The destination of an accepted move never held a king. -/
theorem Position.play_target_ne_king {p q : Position} {m : Move} {c : Color}
    (played : p.play m = .ok q) : p.board m.to ≠ some ⟨c, .king⟩ := by
  intro king
  unfold Position.play checkedSuccessor at played
  split at played <;> try contradiction
  split at played <;> try contradiction
  rename_i result core
  cases source : p.board m.source with
  | none => simp [playCore, source] at core
  | some pc =>
    by_cases side : pc.color = p.turn <;> simp [playCore, source, side, king] at core <;> contradiction

private theorem loneKing_core_step {pos next : Position} {m : Move} {king : Square}
    (onlyKing : ∀ s pc, pos.board s = some pc → pc.color = pos.turn →
      s = king ∧ pc.kind = .king)
    (rights : ∀ wing, pos.castling.has pos.turn wing = false)
    (played : playCore pos m = .ok next) :
    m.source = king ∧ m.promotion = none ∧ (Piece.mk pos.turn .king).attacksOnEmptyBoard king m.to = true ∧
    next.board = (pos.board.place king none).place m.to (some ⟨pos.turn, .king⟩) ∧
    next.inCheck pos.turn = false ∧ next.turn = pos.turn.opponent ∧
    (pos.castling = {} → next.castling = {}) ∧ next.enPassant = none := by
  cases source : pos.board m.source with
  | none => simp [playCore, source] at played
  | some pc =>
    by_cases side : pc.color = pos.turn
    · obtain ⟨origin, kind⟩ := onlyKing _ _ source side
      have piece : pc = ⟨pos.turn, .king⟩ := by cases pc; simp_all
      subst pc
      subst king
      have noCastle : pos.castleBoard m = .error "castling unavailable or obstructed" := by
        simp [Position.castleBoard, rights]
        rfl
      cases target : (pos.board m.to).any (fun q => q.color == pos.turn || q.kind == .king)
      · cases promotion : m.promotion with
        | some k => simp [playCore, source, target, promotion] at played; contradiction
        | none =>
          by_cases castling : fileGap m.source m.to = 2
          · simp [playCore, source, target, promotion, castling, noCastle] at played
            contradiction
          · cases step : (Piece.mk pos.turn .king).attacksOnEmptyBoard m.source m.to
            · simp [playCore, source, target, promotion, castling, step] at played
              contradiction
            · refine ⟨rfl, rfl, rfl, ?_⟩
              simp [playCore, source, target, promotion, castling, step, PieceKind.isSlider,
                bind, Except.bind, pure, Except.pure] at played
              let board := (pos.board.place m.source none).place m.to (some ⟨pos.turn, .king⟩)
              change (if ({pos with board} : Position).inCheck pos.turn then Except.error _
                else Except.ok _) = Except.ok next at played
              cases safe : ({pos with board} : Position).inCheck pos.turn <;> rw [safe] at played
              · rw [← Except.ok.inj played]
                refine ⟨rfl, safe, rfl, ?_, rfl⟩
                intro empty
                cases pos.turn <;> simp [Position.castlingAfter, empty, List.foldl_cons, CastlingRights.clear]
              · contradiction
      · simp [playCore, source, target] at played; contradiction
    · simp [playCore, source, side] at played; contradiction

/-- A lone king's ordinary reply switches turns and preserves empty castling rights. -/
theorem Position.loneKing_step {pos next : Position} {m : Move} {king : Square}
    (onlyKing : ∀ s pc, pos.board s = some pc → pc.color = pos.turn →
      s = king ∧ pc.kind = .king)
    (rights : ∀ wing, pos.castling.has pos.turn wing = false)
    (played : pos.play m = .ok next) :
    LoneKingTransition pos next m king := by
  unfold Position.play checkedSuccessor at played
  split at played <;> try contradiction
  split at played <;> try contradiction
  split at played <;> try contradiction
  cases played
  obtain ⟨origin, promo, step, board, safe, turn, rightsKept, noEP⟩ := loneKing_core_step onlyKing rights (by assumption)
  exact ⟨origin, promo, step, board, safe, turn, rightsKept, noEP⟩

theorem Position.exists_play_of_hasLegalMove {pos : Position} (available : pos.hasLegalMove = true) :
    ∃ m next, pos.play m = .ok next := by
  unfold Position.hasLegalMove at available
  split at available
  · contradiction
  · obtain ⟨m, _, acceptedMove⟩ := List.any_eq_true.mp available
    unfold accepted at acceptedMove
    cases result : checkedSuccessor pos m with
    | error msg => simp [result] at acceptedMove
    | ok next => exact ⟨m, next, by simp [Position.play, ‹pos.validate = .ok ()›, result]⟩

end Chess
