import ChessKingRookKing.StartGeometry
import ChessKingRookKing.MateClocks
import ChessKingRookKing.RookManeuver

namespace Chess.KRK

private def reclock (half full : Nat) (entry : Move × Position) : Move × Position :=
  (entry.1, {entry.2 with halfmove := half + 1, fullmove := full})

-- Equal scores must retain the same first minimum, including ties.
private theorem min_map (xs : List α) (f : α → β) (score : β → Nat) :
    (xs.map f).minOn? score = (xs.minOn? (score ∘ f)).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.minOn?_cons, ih]
    cases xs.minOn? (score ∘ f) with
    | none => rfl
    | some y =>
      simp [Option.elim, minOn]
      split <;> rfl

private theorem filterMap_congr_on {xs : List α} {f g : α → Option β}
    (agree : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, agree x (by simp), ih (fun y mem => agree y (by simp [mem]))]

/-- Clock changes preserve the first minimum-room squeeze and update its successor. -/
theorem Start.squeeze_withClocks {p : Position} (start : Start p) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    selectSqueeze? {p with halfmove := half, fullmove := full} =
      (selectSqueeze? p).map (fun (m,q) => (m,{q with halfmove := half + 1, fullmove := full})) := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  let late := {p with halfmove := half, fullmove := full}
  have turn : late.turn = .white := start.whiteTurn
  have pieces : pieceSquares? late.board = some (w,r,k) := h.pieceSquares
  change selectSqueeze? late = _
  simp only [selectSqueeze?, turn, pieces, start.whiteTurn, h.pieceSquares]
  let qualifies := fun e : Move × Position => squeezeCondition w r k e.1 e.2
  let score := fun e : Move × Position => room e.1.to k
  change (late.legalMoves.filter qualifies).minOn? score =
    ((p.legalMoves.filter qualifies).minOn? score).map (reclock half full)
  have moves : late.legalMoves = p.legalMoves.map (reclock half full) :=
    start.whiteLegalMoves_withClocks half full positive elapsed
  rw [moves, List.filter_map, min_map]
  have same : p.legalMoves.filter (qualifies ∘ reclock half full) = p.legalMoves.filter qualifies := by
    apply List.filter_congr
    rintro ⟨m,q⟩ mem
    simp [qualifies, reclock, squeezeCondition, squeezeConditionForStatus,
      start.successorStatus_withClocks (Position.mem_legalMoves_iff.mp mem) half full positive elapsed]
    rfl
  rw [same]
  rfl

private theorem classified_min {p : Position} (start : Start p) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1))
    (classify : Move → Position → Option α) (score : α × Move × Position → Nat)
    (same : ∀ m q, p.play m = .ok q → classify m ((reclock half full (m,q)).2) = classify m q)
    (unchanged : ∀ e, score (e.1,reclock half full e.2) = score e) :
    let tag := fun e : Move × Position => (classify e.1 e.2).map (·,e)
    let late := {p with halfmove := half, fullmove := full}
    (late.legalMoves.filterMap tag).minOn? score =
      ((p.legalMoves.filterMap tag).minOn? score).map (fun e => (e.1,reclock half full e.2)) := by
  intro tag late
  let adjust := fun e : α × Move × Position => (e.1,reclock half full e.2)
  have moves : late.legalMoves = p.legalMoves.map (reclock half full) :=
    start.whiteLegalMoves_withClocks half full positive elapsed
  have tags : late.legalMoves.filterMap tag = (p.legalMoves.filterMap tag).map adjust := by
    rw [moves, List.filterMap_map, List.map_filterMap]
    apply filterMap_congr_on
    rintro ⟨m,q⟩ mem
    change (classify m _).map _ = ((classify m q).map _).map _
    rw [same m q (Position.mem_legalMoves_iff.mp mem)]
    cases classify m q <;> rfl
  rw [tags, min_map, show score ∘ adjust = score from funext unchanged]

/-- The selected king maneuver preserves both rule and move at every valid clock setting. -/
theorem Start.kingManeuver_withClocks {p : Position} (start : Start p) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    selectKingManeuver? {p with halfmove := half, fullmove := full} =
      (selectKingManeuver? p).map (fun (rule,m,q) => (rule,m,{q with halfmove := half + 1, fullmove := full})) := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  let late := {p with halfmove := half, fullmove := full}
  have turn : late.turn = .white := start.whiteTurn
  have pieces : pieceSquares? late.board = some (w,r,k) := h.pieceSquares
  change selectKingManeuver? late = _
  simp only [selectKingManeuver?, turn, pieces, start.whiteTurn, h.pieceSquares]
  apply classified_min start half full positive elapsed (kingRule? w r k)
    (fun e => e.1.priority) _ (fun _ => rfl)
  intro m q played
  unfold kingRule? reclock
  rw [start.successorStatus_withClocks played half full positive elapsed]

/-- The selected rook maneuver preserves both rule and move at every valid clock setting. -/
theorem Start.rookManeuver_withClocks {p : Position} (start : Start p) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) :
    selectRookManeuver? {p with halfmove := half, fullmove := full} =
      (selectRookManeuver? p).map (fun (rule,m,q) => (rule,m,{q with halfmove := half + 1, fullmove := full})) := by
  obtain ⟨w,r,k,h⟩ := start.pieces
  let late := {p with halfmove := half, fullmove := full}
  have turn : late.turn = .white := start.whiteTurn
  have pieces : pieceSquares? late.board = some (w,r,k) := h.pieceSquares
  change selectRookManeuver? late = _
  simp only [selectRookManeuver?, turn, pieces, start.whiteTurn, h.pieceSquares]
  apply classified_min start half full positive elapsed (rookRule? w r k)
    (fun e => e.1.priority e.2.1.to k) _ (fun _ => rfl)
  intro m q played
  unfold rookRule? reclock
  rw [start.successorStatus_withClocks played half full positive elapsed]

/-- The nine priorities choose the same move for any valid clocks. The caller's
fallback must agree at the two inputs in case all selectors decline. -/
theorem Start.strategy_withClocks {p : Position} (start : Start p) (half full : Nat)
    (positive : 0 < full) (elapsed : half ≤ 2 * (full - 1)) (fallback : Position → Move)
    (fallbackEq : fallback {p with halfmove := half, fullmove := full} = fallback p) :
    strategy fallback {p with halfmove := half, fullmove := full} = strategy fallback p := by
  unfold strategy kingManeuverFirst squeezeFirst mateInTwoFirst mateFirst
  simp only [start.immediateMate_withClocks half full positive elapsed,
    start.prepareMate_withClocks half full positive elapsed, start.squeeze_withClocks half full positive elapsed,
    start.kingManeuver_withClocks half full positive elapsed, start.rookManeuver_withClocks half full positive elapsed]
  cases immediateMate? p <;> try rfl
  cases prepareMate? p <;> try rfl
  cases selectSqueeze? p <;> try rfl
  cases selectKingManeuver? p <;> try rfl
  cases selectRookManeuver? p <;> first | rfl | exact fallbackEq

/-- At least one published strategy rule supplies a move. Coverage tests
availability only, so the two-move mate search can be checked last. -/
def hasStrategyMove (p : Position) : Bool :=
  (selectRookManeuver? p).isSome || (selectKingManeuver? p).isSome || (selectSqueeze? p).isSome ||
    (immediateMate? p).isSome || (prepareMate? p).isSome

/-- Coverage on all starts is equivalent to coverage on admissible square
triples with the single clock setting (0,1). -/
theorem coverage_iff_coordinates :
    (∀ p, Start p → hasStrategyMove p = true) ↔
    ∀ w r k, admissible w r k = true → hasStrategyMove (startPosition w r k 0 1) = true := by
  have canonical {w r k} (ok : admissible w r k = true) : Start (startPosition w r k 0 1) :=
    (start_iff_coordinates _).mpr ⟨w,r,k,ok,Nat.zero_lt_one,Nat.zero_le _,rfl⟩
  constructor
  · intro allStarts w r k ok
    exact allStarts _ (canonical ok)
  · intro allTriples p start
    obtain ⟨w,r,k,ok,pos,bound,eq⟩ := (start_iff_coordinates p).mp start
    have base := canonical ok
    have same : hasStrategyMove (startPosition w r k p.halfmove p.fullmove) =
        hasStrategyMove (startPosition w r k 0 1) := by
      change hasStrategyMove {startPosition w r k 0 1 with halfmove := p.halfmove, fullmove := p.fullmove} = _
      simp only [hasStrategyMove, base.rookManeuver_withClocks _ _ pos bound,
        base.kingManeuver_withClocks _ _ pos bound, base.squeeze_withClocks _ _ pos bound,
        base.immediateMate_withClocks _ _ pos bound, base.prepareMate_withClocks _ _ pos bound,
        Option.isSome_map]
    exact (congrArg hasStrategyMove eq).trans (same.trans (allTriples w r k ok))

end Chess.KRK
