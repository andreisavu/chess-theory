import Chess.Move

namespace Chess

private def moveShape (piece : Piece) (source target : Square) : Bool :=
  piece.attacksOnEmptyBoard source target ||
    (piece.kind == .pawn && (pawnAdvance piece.color source target).isSome) ||
    (piece.kind == .king && fileGap source target == 2)

private def analysisCandidates (p : Position) : List Move :=
  Square.all.flatMap fun source =>
    match p.board source with
    | none => []
    | some piece =>
      if piece.color != p.turn then [] else
        (Square.all.filter (moveShape piece source)).flatMap fun target =>
          [none, some .queen, some .rook, some .bishop, some .knight].map fun kind =>
            ⟨source, target, kind⟩

private theorem play_shape {p q : Position} {m : Move} (played : p.play m = .ok q) :
    ∃ piece, p.board m.source = some piece ∧ piece.color = p.turn ∧
      moveShape piece m.source m.to = true := by
  have core := Position.moveCore_of_play played
  cases source : p.board m.source with
  | none => simp [Position.moveCore, source] at core
  | some piece =>
    by_cases turn : piece.color = p.turn
    · refine ⟨piece, rfl, turn, ?_⟩
      by_cases h : moveShape piece m.source m.to = true
      · exact h
      exfalso
      simp [moveShape] at h
      obtain ⟨⟨attack, advance⟩, castle⟩ := h
      have noAttack : piece.attacksOnEmptyBoard m.source m.to = false := by
        cases eq : piece.attacksOnEmptyBoard m.source m.to <;> simp_all
      have noCastle : ¬ (piece.kind = .king ∧ fileGap m.source m.to = 2) :=
        fun h => castle h.1 h.2
      by_cases pawn : piece.kind = .pawn
      · have noAdvance : pawnAdvance piece.color m.source m.to = none := by
          cases step : pawnAdvance piece.color m.source m.to <;> simp_all
        cases promo : m.promotion <;>
          cases promotes : (m.to.rank == piece.color.opponent.homeRank) <;>
          simp [Position.moveCore, source, ← turn, pawn, noAttack, noAdvance, promo,
            promotes, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at core <;>
          split at core <;> contradiction
      · have noPawn : (piece.kind == .pawn) = false := by simp [pawn]
        cases promo : m.promotion <;>
          simp [Position.moveCore, source, ← turn, noPawn, noAttack, noCastle, promo,
            bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at core <;>
          split at core <;> contradiction
    · simp [Position.moveCore, source, turn, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at core

-- Search repeatedly reads each board. Materializing the squares avoids walking
-- an increasingly long chain of overlays from earlier moves.
@[noinline] private def snapshot (p : Position) : Position :=
  let ranks : Vector (Vector (Option Piece) 8) 8 :=
    Vector.ofFn fun rank => Vector.ofFn fun file => p.board ⟨file, rank⟩
  { p with board := fun square => ranks[square.rank.val][square.file.val] }

private theorem snapshot_eq (p : Position) : snapshot p = p := by
  cases p
  simp [snapshot]

private def checkedMove (p : Position) (m : Move) : Option (Move × Position) := do
  let q ← (p.moveCore m).toOption
  match q.validate with
  | .ok () => some (m, snapshot q)
  | .error _ => none

private theorem checkedMove_iff {p q : Position} {m : Move} (valid : p.LocallyConsistent) :
    checkedMove p m = some (m, q) ↔ p.play m = .ok q := by
  constructor
  · intro h
    cases core : p.moveCore m with
    | error _ => simp [checkedMove, core, Except.toOption] at h
    | ok next =>
      cases checked : next.validate with
      | error _ => simp [checkedMove, core, checked, Except.toOption, snapshot_eq] at h
      | ok result =>
        cases result
        simp [checkedMove, core, checked, Except.toOption, snapshot_eq] at h
        subst q
        exact Position.play_of_moveCore valid core checked
  · intro played
    have core := Position.moveCore_of_play played
    have checked : q.validate = .ok () := Position.play_preserves_localConsistency played
    simp [checkedMove, core, checked, Except.toOption, snapshot_eq]

/-- Enumerate legal moves after discarding coordinate pairs that cannot match
the moving piece. Intended for finite game-tree searches. -/
def Position.analysisMoves (p : Position) : List (Move × Position) :=
  match p.validate with
  | .error _ => []
  | .ok () => (analysisCandidates p).filterMap (checkedMove p)

/-- The geometric prefilter preserves all and only legal moves. -/
theorem Position.mem_analysisMoves_iff {p q : Position} {m : Move} :
    (m, q) ∈ p.analysisMoves ↔ p.play m = .ok q := by
  cases valid : p.validate with
  | error _ => simp [Position.analysisMoves, Position.play, valid]
  | ok result =>
    cases result
    simp only [Position.analysisMoves, valid, List.mem_filterMap]
    constructor
    · rintro ⟨move, _, h⟩
      cases core : p.moveCore move with
      | error _ => simp [checkedMove, core, Except.toOption] at h
      | ok next =>
        cases checked : next.validate with
        | error _ => simp [checkedMove, core, checked, Except.toOption, snapshot_eq] at h
        | ok result =>
          cases result
          simp [checkedMove, core, checked, Except.toOption, snapshot_eq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Position.play_of_moveCore valid core checked
    · intro played
      obtain ⟨piece, source, turn, shape⟩ := play_shape played
      refine ⟨m, ?_, (checkedMove_iff valid).mpr played⟩
      apply List.mem_flatMap.mpr
      refine ⟨m.source, Square.mem_all _, ?_⟩
      simp only [source, turn, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_flatMap.mpr
      refine ⟨m.to, List.mem_filter.mpr ⟨Square.mem_all _, shape⟩, ?_⟩
      apply List.mem_map.mpr
      refine ⟨m.promotion, ?_, rfl⟩
      cases m.promotion with
      | none => simp
      | some kind => cases kind <;> simp

end Chess
