import Chess.RetrogradeTable

namespace Chess.Retrograde

/-- Local obligations at one represented board. Reached objectives and
certified losing sinks can stop even when concrete chess play continues. -/
inductive Row (g : Graph) (side : Color) (seed : Nat → Bool) (goal : Position → Bool)
    (rep : Nat → Position → Prop) (i : Fin g.edges.size) (p : Position) : Prop where
  /-- The objective already holds. -/
  | reached (marked : seed i = true) (done : goal p = true)
  /-- No budget permits forcing this objective. -/
  | unreachable (clear : seed i = false) (empty : g.edges[i] = [])
      (never : ∀ n, ¬ ForcesWithin side (fun q => goal q = true) n p)
  /-- Ordinary legal play continues. -/
  | ordinary (initial : seed i = goal p) (turn : g.attacking i = (p.turn == side))
      (live : (!g.edges[i].isEmpty) = (p.status == .playable))
      (sound : ∀ m j, (m,j) ∈ g.edges[i] → ∃ q, p.play m = .ok q ∧ rep j q)
      (complete : ∀ m q, p.play m = .ok q → ∃ j, (m,j) ∈ g.edges[i] ∧ rep j q)

/-- A representation may stop at precisely justified objective boundaries. -/
structure ObjectiveModel (g : Graph) (side : Color) (seed : Nat → Bool)
    (goal : Position → Bool) (rep : Nat → Position → Prop) : Prop where
  /-- Every represented key lies in the graph. -/
  bounded : ∀ j q, rep j q → j < g.edges.size
  /-- Each represented board discharges one of the three row contracts. -/
  row : ∀ i p, rep i.val p → Row g side seed goal rep i p

/-- An existing closed-graph correspondence remains usable for any agreeing seed. -/
theorem Represents.toObjectiveModel {g side rep} (closed : Represents g side rep)
    {seed : Nat → Bool} {goal : Position → Bool} (agrees : ∀ i p, rep i p → seed i = goal p) :
    ObjectiveModel g side seed goal rep := by
  refine ⟨closed.bounded,fun i p h => .ordinary (agrees _ _ h) (closed.turn _ _ h) ?_ ?_ ?_⟩
  · simpa using closed.live _ _ h
  · intro m j mem
    exact closed.sound _ _ h m j (by simpa using mem)
  · intro m q ok
    simpa using closed.complete _ _ h m q ok

/-- Absorption preserves the concrete bounded objective at every budget. -/
theorem ObjectiveModel.layers {g side seed goal rep} (model : ObjectiveModel g side seed goal rep)
    (n : Nat) (i : Fin g.edges.size) (p : Position) (h : rep i.val p) :
    (g.layer seed n)[i] = true ↔ ForcesWithin side (fun q => goal q = true) n p := by
  induction n generalizing i p with
  | zero =>
    cases model.row i p h with
    | reached marked done => simp [Graph.layer,tabulateLayers,ForcesWithin,marked,done]
    | unreachable clear _ never => simpa [Graph.layer,tabulateLayers,clear] using never 0
    | ordinary initial _ _ _ _ => simp [Graph.layer,tabulateLayers,ForcesWithin,initial]
  | succ n ih =>
    simp [Graph.layer] at ih
    simp only [Graph.layer,tabulateLayers,nextLayer,Fin.getElem_fin,Vector.getElem_ofFn,graphUpdate]
    cases model.row i p h with
    | reached marked done => simp [marked,ForcesWithin,done]
    | unreachable clear empty never => simp only [Fin.getElem_fin] at empty; simpa [clear,empty] using never (n+1)
    | ordinary initial turn live sound complete =>
      simp only [Fin.getElem_fin] at live
      simp only [getElem!_pos g.edges i.val i.isLt,initial,live,turn,ForcesWithin,Bool.or_eq_true,
        Bool.and_eq_true,beq_iff_eq]
      apply or_congr_right
      apply and_congr_right
      intro _
      by_cases ht : p.turn = side
      · simp [winningPredecessor,ht,List.any_eq_true]
        constructor
        · rintro ⟨j,mem,yes⟩
          obtain ⟨m,edge⟩ := Graph.mem_successors.mp mem
          obtain ⟨q,played,r⟩ := sound _ _ edge
          exact ⟨m,q,played,(ih j q r).mp yes⟩
        · rintro ⟨m,q,played,yes⟩
          obtain ⟨j,edge,r⟩ := complete _ _ played
          let t : Fin g.edges.size := ⟨j,model.bounded _ _ r⟩
          exact ⟨t,Graph.mem_successors.mpr ⟨m,edge⟩,(ih t q r).mpr yes⟩
      · simp [winningPredecessor,ht,List.all_eq_true]
        constructor
        · intro all m q played
          obtain ⟨j,edge,r⟩ := complete _ _ played
          let t : Fin g.edges.size := ⟨j,model.bounded _ _ r⟩
          exact (ih t q r).mp (all t (Graph.mem_successors.mpr ⟨m,edge⟩))
        · intro all j mem
          obtain ⟨m,edge⟩ := Graph.mem_successors.mp mem
          obtain ⟨q,played,r⟩ := sound _ _ edge
          exact (ih j q r).mpr (all m q played)

/-- A playable position has a successor and every accepted move witnesses playability. -/
theorem playable_iff_exists (p : Position) :
    p.status = .playable ↔ ∃ m q, p.play m = .ok q := by
  constructor
  · intro live
    by_cases yes : p.hasLegalMove = true
    · exact p.exists_play_of_hasLegalMove yes
    · simp [Position.status,yes] at live
      split at live <;> simp_all
      split at live <;> contradiction
  · rintro ⟨m,q,played⟩
    obtain ⟨valid,yes⟩ := Position.locallyConsistent_and_hasLegalMove_of_play played
    simp [Position.status,show p.validate = .ok () from valid,yes,Except.isOk]
    rfl

/-- A move-closed invariant disjoint from the goal proves the losing-boundary obligation. -/
theorem unreachable_of_invariant {side : Color} {safe goal : Position → Prop}
    (outside : ∀ p, safe p → ¬goal p)
    (closed : ∀ p m q, safe p → p.play m = .ok q → safe q) (n : Nat) (p : Position)
    (h : safe p) : ¬ ForcesWithin side goal n p := by
  induction n generalizing p with
  | zero => exact outside p h
  | succ n ih =>
    rintro (done | ⟨live,step⟩)
    · exact outside p h done
    split at step
    · obtain ⟨m,q,played,win⟩ := step
      exact ih q (closed p m q h played) win
    · obtain ⟨m,q,played⟩ := (playable_iff_exists p).mp live
      exact ih q (closed p m q h played) (step m q played)

end Chess.Retrograde
