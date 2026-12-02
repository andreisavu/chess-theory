import Chess.Retrograde

namespace Chess.Retrograde

/-- A zero result excludes every budget. A positive result records first entry. -/
def FirstEntry (member : Nat → Prop) : Nat → Prop
  | 0 => ∀ k, ¬ member k
  | d+1 => member d ∧ ∀ k < d, ¬ member k

private def Through (member : Nat → Prop) (n : Nat) : Nat → Prop
  | 0 => ∀ k ≤ n, ¬ member k
  | d+1 => member d ∧ ∀ k < d, ¬ member k

private theorem advanceDepth {member : Nat → Prop} {n d : Nat} {hit : Bool}
    (before : Through member n d) (after : hit = true ↔ member (n+1)) :
    Through member (n+1) (if d = 0 && hit then n+2 else d) := by
  cases d with
  | zero =>
    cases hit with
    | true =>
      exact ⟨after.mp rfl,fun k lt => before k (by omega)⟩
    | false =>
      intro k le yes
      by_cases h : k = n+1
      · subst k; exact Bool.noConfusion (after.mpr yes)
      · exact before k (by omega) yes
  | succ d => exact before

/-- Cumulative reachability layers only gain members. -/
theorem graphLayers_increasing {size : Nat} (seed live attack : Fin size → Bool)
    (children : Fin size → List (Fin size)) (n : Nat) (i : Fin size) :
    (tabulateLayers seed (graphUpdate seed live attack children) n)[i] = true →
    (tabulateLayers seed (graphUpdate seed live attack children) (n+1))[i] = true := by
  induction n generalizing i with
  | zero =>
    intro h
    simp [tabulateLayers] at h
    simp [tabulateLayers,nextLayer,graphUpdate,h]
  | succ n ih =>
    let old := tabulateLayers seed (graphUpdate seed live attack children) n
    let new := nextLayer (graphUpdate seed live attack children) old
    have carry (i : Fin size) : old[i] = true → new[i] = true := ih i
    change (nextLayer _ old)[i] = true → (nextLayer _ new)[i] = true
    simp only [nextLayer,Fin.getElem_fin,Vector.getElem_ofFn,graphUpdate,
      Bool.or_eq_true,Bool.and_eq_true]
    rintro (done | ⟨play,prev⟩)
    · exact Or.inl done
    refine Or.inr ⟨play,?_⟩
    cases turn : attack i <;> simp [winningPredecessor,turn] at prev ⊢
    · exact fun j mem => carry j (prev j mem)
    · obtain ⟨j,mem,hit⟩ := prev
      exact ⟨j,mem,carry j hit⟩

private def missing {n : Nat} (xs : Vector Bool n) :=
  (List.finRange n).filter fun i => !xs[i]

private theorem filterSub {α : Type} {p q : α → Bool} (implies : ∀ i, p i = true → q i = true)
    (xs : List α) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq]
    · exact ih
    · exact ih.cons x
    · have := implies x hp; simp_all
    · exact ih

private theorem missing_decreases {n : Nat} {a b : Vector Bool n}
    (mono : ∀ i : Fin n, a[i] = true → b[i] = true) (different : b ≠ a) :
    (missing b).length < (missing a).length := by
  apply Nat.lt_of_not_ge
  intro bound
  have sub : (missing b).Sublist (missing a) := filterSub (fun i hb => by
    cases ha : a[i] <;> simp_all) _
  have eq := sub.eq_of_length_le bound
  apply different
  apply Vector.ext
  intro i hi
  have mem : (⟨i,hi⟩ : Fin n) ∈ missing b ↔ (⟨i,hi⟩ : Fin n) ∈ missing a := by rw [eq]
  simpa [missing,List.mem_finRange] using mem

/-- Compute first entries by simultaneous updates. The returned vector carries
a kernel proof for every index, including positions omitted at stabilization. -/
def firstEntries {size : Nat} (seed : Fin size → Bool)
    (step : (Fin size → Bool) → Fin size → Bool) :
    (increasing : ∀ n (i : Fin size), (tabulateLayers seed step n)[i] = true →
      (tabulateLayers seed step (n+1))[i] = true) →
    {depth : Vector Nat size //
      ∀ i : Fin size, FirstEntry (fun k => (tabulateLayers seed step k)[i] = true) depth[i]} :=
  fun increasing => loop increasing 0 (Vector.ofFn seed) rfl (Vector.ofFn (fun i => (seed i).toNat)) (by
    intro i
    simp only [Fin.getElem_fin,Vector.getElem_ofFn]
    cases h : seed i with
    | true => exact ⟨by simp [tabulateLayers,h],by intro k lt; exact False.elim (Nat.not_lt_zero _ lt)⟩
    | false =>
      intro k le
      obtain rfl : k = 0 := by omega
      simp [tabulateLayers,h])
where
  loop (increasing : ∀ n (i : Fin size), (tabulateLayers seed step n)[i] = true →
      (tabulateLayers seed step (n+1))[i] = true) (n : Nat) (layer : Vector Bool size) (atLayer : layer = tabulateLayers seed step n)
      (depth : Vector Nat size)
      (known : ∀ i : Fin size, Through (fun k => (tabulateLayers seed step k)[i] = true) n depth[i]) :
      {out : Vector Nat size //
        ∀ i : Fin size, FirstEntry (fun k => (tabulateLayers seed step k)[i] = true) out[i]} :=
      let next := nextLayer step layer
      have atNext : next = tabulateLayers seed step (n+1) := congrArg (nextLayer step) atLayer
      if eq : next = layer then
        ⟨depth,by
          intro i
          have prior := known i
          cases e : depth[i] with
          | succ d => rw [e] at prior; exact prior
          | zero =>
            rw [e] at prior
            intro k
            by_cases le : k ≤ n
            · exact prior k le
            · obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
              change ¬(tabulateLayers seed step (n+extra))[i] = true
              rw [tabulateLayers_stable (atNext.symm.trans (eq.trans atLayer))]
              exact prior n (Nat.le_refl n)⟩
      else
        let updated := Vector.ofFn fun (i : Fin size) =>
          if depth[i] = 0 && next[i] then n+2 else depth[i]
        loop increasing (n+1) next atNext updated (by
          intro i
          simpa only [updated,Fin.getElem_fin,Vector.getElem_ofFn] using
            advanceDepth (known i) (hit := next[i.val]) (by simp only [atNext,Fin.getElem_fin]))
  termination_by (missing layer).length
  decreasing_by
    apply missing_decreases _ eq
    intro i hi
    rw [atNext]
    exact increasing n i (atLayer ▸ hi)

end Chess.Retrograde
