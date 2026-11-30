import Chess.Attack

/-! Local position consistency for orthodox chess. -/
namespace Chess

private def checkEnPassant (pos : Position) : Except String Unit := do
  if let some target := pos.enPassant then
    let (targetRank, pawnRank, originRank) : Fin 8 × Fin 8 × Fin 8 :=
      if pos.turn == .white then (5, 4, 6) else (2, 3, 1)
    if target.rank != targetRank || (pos.board target).isSome ||
        (pos.board ⟨target.file, originRank⟩).isSome ||
        pos.board ⟨target.file, pawnRank⟩ != some ⟨pos.turn.opponent, .pawn⟩ ||
        pos.halfmove != 0 || (pos.turn == .white && pos.fullmove == 1) then
      throw "en passant target is inconsistent with a double pawn advance"
    -- Before the claimed advance, the current side had just moved and its king
    -- must have been safe. The advancing side itself may have been in check.
    let previous : Position := { pos with
      board := (pos.board.place ⟨target.file, pawnRank⟩ none).place
        ⟨target.file, originRank⟩ (some ⟨pos.turn.opponent, .pawn⟩) }
    if previous.inCheck pos.turn then
      throw "side to move was already in check before the double pawn advance"

private def Position.validateSetup (pos : Position) : Except String Unit := do
  if pos.fullmove == 0 then throw "fullmove number must be positive"
  let elapsed := 2 * (pos.fullmove - 1) + (if pos.turn == .black then 1 else 0)
  if pos.halfmove > elapsed then throw "halfmove clock exceeds elapsed plies"
  for color in [Color.white, .black] do
    let pieces := Square.all.filterMap fun s => (pos.board s).filter (·.color == color)
    if (pieces.filter (·.kind == .king)).length != 1 then
      throw s!"expected one {repr color} king"
    if (pieces.filter (·.kind == .pawn)).length > 8 || pieces.length > 16 then
      throw s!"too many pieces or pawns for {repr color}"
    for wing in [CastlingSide.kingSide, .queenSide] do
      if pos.castling.has color wing &&
          (pos.board ⟨4, color.homeRank⟩ != some ⟨color, .king⟩ ||
           pos.board ⟨if wing == .kingSide then 7 else 0, color.homeRank⟩ != some ⟨color, .rook⟩) then
        throw "castling right requires a king and rook on their home squares"
  if Square.all.any (fun s =>
      (s.rank == 0 || s.rank == 7) && (pos.board s).any (·.kind == .pawn)) then
    throw "pawn on a promotion rank"
  checkEnPassant pos

/-- Check local invariants required by legal play, independent of reachability. -/
def Position.validate (pos : Position) : Except String Unit := do
  pos.validateSetup
  if pos.inCheck pos.turn.opponent then throw "side that just moved cannot be in check"

/-- The implemented local consistency checks pass. This does not establish
reachability from the orthodox starting position. -/
def Position.LocallyConsistent (pos : Position) : Prop := pos.validate = .ok ()

instance (p : Position) : Decidable p.LocallyConsistent :=
  match h : p.validate with
  | .ok () => isTrue h
  | .error _ => isFalse (by simp [Position.LocallyConsistent, h])

/-- A locally consistent position leaves the king of the side that just moved safe. -/
theorem Position.LocallyConsistent.previousMover_not_inCheck {p : Position} (valid : p.LocallyConsistent) :
    p.inCheck p.turn.opponent = false := by
  cases setup : p.validateSetup with
  | error msg => simp [Position.LocallyConsistent, Position.validate, setup] at valid; contradiction
  | ok u =>
    cases checked : p.inCheck p.turn.opponent
    · rfl
    · simp [Position.LocallyConsistent, Position.validate, setup, checked] at valid; contradiction

/-- With no en passant target, changing the clocks preserves local consistency whenever
the new fullmove number is positive and the halfmove count fits the elapsed plies. -/
theorem Position.LocallyConsistent.withClocks {p : Position} (valid : p.LocallyConsistent) (noEP : p.enPassant = none)
    (half full : Nat) (positive : 0 < full)
    (elapsed : half ≤ 2 * (full - 1) + (if p.turn == .black then 1 else 0)) :
    ({p with halfmove := half, fullmove := full} : Position).LocallyConsistent := by
  by_cases zero : p.fullmove = 0
  · simp [Position.LocallyConsistent, Position.validate, Position.validateSetup, zero] at valid
    contradiction
  by_cases late : p.halfmove > 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0)
  · simp only [Position.LocallyConsistent, Position.validate, Position.validateSetup, checkEnPassant, beq_iff_eq, zero, ↓reduceIte] at valid
    simp only [beq_iff_eq] at late
    simp only [late, ↓reduceIte] at valid
    contradiction
  simp only [beq_iff_eq] at late elapsed
  simp only [Position.LocallyConsistent, Position.validate, Position.validateSetup, checkEnPassant, beq_iff_eq, zero, late, Nat.ne_of_gt positive,
    Nat.not_lt_of_ge elapsed, ↓reduceIte, noEP] at valid ⊢
  exact valid

/-- Successful validation supplies both move-clock bounds. -/
theorem Position.LocallyConsistent.clockBounds {p : Position} (h : p.LocallyConsistent) :
    0 < p.fullmove ∧ p.halfmove ≤ 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0) := by
  by_cases zero : p.fullmove = 0
  · simp [Position.LocallyConsistent, Position.validate, Position.validateSetup, zero, bind, Except.bind] at h
  by_cases late : p.halfmove > 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0)
  · simp only [Position.LocallyConsistent, Position.validate, Position.validateSetup, zero,
      beq_iff_eq, ↓reduceIte] at h
    simp only [beq_iff_eq] at late
    simp [late, bind, Except.bind] at h
  exact ⟨by omega, Nat.le_of_not_gt late⟩

/-- Validate a pawnless position with empty special rights from its material inventory. -/
theorem Position.locallyConsistent_of_pawnless {p : Position}
    (rights : p.castling = {}) (ep : p.enPassant = none) (positive : 0 < p.fullmove)
    (elapsed : p.halfmove ≤ 2 * (p.fullmove - 1) + (if p.turn == .black then 1 else 0))
    (material : ∀ c, let pcs := Square.all.filterMap fun s => (p.board s).filter (·.color == c)
      (pcs.filter (·.kind == .king)).length = 1 ∧ (pcs.filter (·.kind == .pawn)).length = 0 ∧
        pcs.length ≤ 16)
    (pawnless : ∀ s, (p.board s).any (·.kind == .pawn) = false)
    (safe : p.inCheck p.turn.opponent = false) : p.LocallyConsistent := by
  simp only [beq_iff_eq] at elapsed
  obtain ⟨wk, wp, wt⟩ := material .white
  obtain ⟨bk, bp, bt⟩ := material .black
  simp [Position.LocallyConsistent, Position.validate, Position.validateSetup, checkEnPassant,
    safe, rights, CastlingRights.has, ep, Nat.ne_of_gt positive, Nat.not_lt_of_ge elapsed,
    wk, wp, bk, bp, Nat.not_lt_of_ge wt, Nat.not_lt_of_ge bt, pawnless,
    bind, Except.bind, pure, Except.pure]

end Chess
