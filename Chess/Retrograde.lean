import Chess.AnalysisMoves
import Chess.BoundedStrategy

namespace Chess

/-- A predecessor qualifies when the attacker can enter the old layer or the
defender must enter it. The caller handles terminal positions before this update. -/
def winningPredecessor {α : Type} (attack : Bool) (children : List α) (won : α → Bool) : Bool :=
  if attack then children.any won else children.all won

/-- One simultaneous retrograde update, using an array, a table lookup, or a
recursive predicate as the previous layer. The goal remains won at every depth. -/
def retrogradeStep (side : Color) (goal previous : Position → Bool) (p : Position) : Bool :=
  goal p || (p.status == .playable &&
    winningPredecessor (p.turn == side) p.analysisMoves fun e => previous e.2)

/-- Cumulative winning layers indexed by the number of plies available. -/
def retrogradeLayer (side : Color) (goal : Position → Bool) : Nat → Position → Bool
  | 0 => goal
  | n + 1 => retrogradeStep side goal (retrogradeLayer side goal n)

/-- Any representation of the previous layer can be used for one update. -/
theorem retrogradeStep_correct {side : Color} {goal previous : Position → Bool} {n : Nat}
    (correct : ∀ q, previous q = true ↔ ForcesWithin side (fun r => goal r = true) n q)
    (p : Position) : retrogradeStep side goal previous p = true ↔
      ForcesWithin side (fun r => goal r = true) (n + 1) p := by
  by_cases turn : p.turn = side <;>
    simp [retrogradeStep, winningPredecessor, ForcesWithin, turn, List.any_eq_true, List.all_eq_true,
      Prod.exists, Prod.forall, Position.mem_analysisMoves_iff, correct]

/-- Layer membership is equivalent to reaching the goal against every defense. -/
theorem retrogradeLayer_correct (side : Color) (goal : Position → Bool) (n : Nat) (p : Position) :
    retrogradeLayer side goal n p = true ↔ ForcesWithin side (fun r => goal r = true) n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact retrogradeStep_correct ih p

private theorem within_succ {side : Color} {goal : Position → Prop} {n : Nat} {p : Position}
    (won : ForcesWithin side goal n p) : ForcesWithin side goal (n + 1) p := by
  induction n generalizing p with
  | zero => exact Or.inl won
  | succ n ih =>
    obtain done | ⟨live,next⟩ := won
    · exact Or.inl done
    refine Or.inr ⟨live,?_⟩
    by_cases turn : p.turn = side <;> simp only [turn, ite_true, ite_false] at next ⊢
    · obtain ⟨m,q,played,win⟩ := next
      exact ⟨m,q,played,ih win⟩
    · exact fun m q played => ih (next m q played)

/-- First entry at a positive depth is exactly the least sufficient ply budget. -/
theorem retrogradeLayer_exact (side : Color) (goal : Position → Bool) (n : Nat) (p : Position) :
    (retrogradeLayer side goal (n + 1) p = true ∧ retrogradeLayer side goal n p ≠ true) ↔
      ForcesWithin side (fun r => goal r = true) (n + 1) p ∧
        ∀ k ≤ n, ¬ ForcesWithin side (fun r => goal r = true) k p := by
  simp only [ne_eq, retrogradeLayer_correct]
  constructor
  · rintro ⟨win,lower⟩
    refine ⟨win,fun k le earlier => lower ?_⟩
    clear win lower
    induction le with
    | refl => exact earlier
    | step _ ih => exact within_succ ih
  · rintro ⟨win,lower⟩
    exact ⟨win,lower n (Nat.le_refl _)⟩

/-- Evaluate a graph update simultaneously at every index. -/
def nextLayer {size : Nat} (step : (Fin size → Bool) → Fin size → Bool)
    (previous : Vector Bool size) : Vector Bool size :=
  Vector.ofFn (step (fun i => previous[i]))

/-- Cumulative reachability update on a move graph with explicit terminal status. -/
def graphUpdate {α : Type} (seed live attack : α → Bool) (children : α → List α)
    (old : α → Bool) (i : α) : Bool :=
  seed i || (live i && winningPredecessor (attack i) (children i) old)

/-- An indexed Boolean layer. The next layer reads only the previous vector. -/
def tabulateLayers {size : Nat} (seed : Fin size → Bool)
    (step : (Fin size → Bool) → Fin size → Bool) : Nat → Vector Bool size
  | 0 => Vector.ofFn seed
  | n + 1 =>
    nextLayer step (tabulateLayers seed step n)

/-- Once two consecutive layers coincide, all larger budgets yield that same
layer. This justifies stopping even when some positions never reach the goal. -/
theorem tabulateLayers_stable {size : Nat} {seed : Fin size → Bool}
    {step : (Fin size → Bool) → Fin size → Bool} {n : Nat}
    (stable : tabulateLayers seed step (n + 1) = tabulateLayers seed step n) (extra : Nat) :
    tabulateLayers seed step (n + extra) = tabulateLayers seed step n := by
  induction extra with
  | zero => rfl
  | succ k ih =>
    change nextLayer step (tabulateLayers seed step (n + k)) = _
    rw [ih]
    exact stable

/-- Transfer a finite chess graph to board semantics. Every stored edge must
replay and every legal move must be represented, including material exits.
Different positions with the same key may have different clocks. -/
theorem tabulateLayers_correct {size : Nat} {seed live attack : Fin size → Bool}
    {children : Fin size → List (Fin size)} {represents : Fin size → Position → Prop}
    {side : Color} {goal : Position → Bool}
    (initial : ∀ i p, represents i p → seed i = goal p)
    (playable : ∀ i p, represents i p → live i = (p.status == .playable))
    (attacker : ∀ i p, represents i p → attack i = (p.turn == side))
    (sound : ∀ i p, represents i p → ∀ j ∈ children i,
      ∃ m q, p.play m = .ok q ∧ represents j q)
    (complete : ∀ i p, represents i p → ∀ m q, p.play m = .ok q →
      ∃ j ∈ children i, represents j q)
    (n : Nat) (i : Fin size) (p : Position) (h : represents i p) :
    (tabulateLayers seed (graphUpdate seed live attack children) n)[i] = true ↔
        ForcesWithin side (fun r => goal r = true) n p := by
  induction n generalizing i p with
  | zero => simp [tabulateLayers, initial i p h, ForcesWithin]
  | succ n ih =>
    simp only [tabulateLayers, nextLayer, graphUpdate, Fin.getElem_fin, Vector.getElem_ofFn, ForcesWithin, Bool.or_eq_true,
      Bool.and_eq_true, initial i p h, playable i p h, attacker i p h, beq_iff_eq]
    apply or_congr_right
    apply and_congr_right
    intro _
    by_cases turn : p.turn = side
    · simp [winningPredecessor, turn, List.any_eq_true]
      constructor
      · rintro ⟨j, mem, won⟩
        obtain ⟨m,q,played,rep⟩ := sound i p h j mem
        exact ⟨m,q,played,(ih j q rep).mp won⟩
      · rintro ⟨m,q,played,won⟩
        obtain ⟨j,mem,rep⟩ := complete i p h m q played
        exact ⟨j,mem,(ih j q rep).mpr won⟩
    · simp [winningPredecessor, turn, List.all_eq_true]
      constructor
      · intro all m q played
        obtain ⟨j,mem,rep⟩ := complete i p h m q played
        exact (ih j q rep).mp (all j mem)
      · intro all j mem
        obtain ⟨m,q,played,rep⟩ := sound i p h j mem
        exact (ih j q rep).mpr (all m q played)

end Chess
