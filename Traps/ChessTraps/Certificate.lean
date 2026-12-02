import Chess.BoundedStrategy

namespace Chess.Traps

/-- Check a bounded tactic by searching only the supplied attacking moves and
checking every legal defensive move. The goal test establishes the checkpoint. -/
def checkTactic (side : Color) (goal : Position → Bool)
    (candidates : Position → List Move) : Nat → Position → Bool
  | 0, p => goal p
  | n + 1, p => goal p ||
    (if p.status != .playable then false
     else if p.turn == side then
       (candidates p).any fun m =>
         (p.play m).toOption.any fun q => checkTactic side goal candidates n q
     else p.legalMoves.all fun (_, q) => checkTactic side goal candidates n q)

/-- An accepted tactic forces the checkpoint against every legal defense. -/
theorem checkTactic_sound (side : Color) (goal : Position → Bool)
    (candidates : Position → List Move) (target : Position → Prop)
    (checkpoint : ∀ q, goal q = true → target q) (n : Nat) (p : Position)
    (accepted : checkTactic side goal candidates n p = true) :
    ForcesWithin side target n p := by
  induction n generalizing p with
  | zero => exact checkpoint p accepted
  | succ n ih =>
    by_cases reached : goal p = true
    · exact Or.inl (checkpoint p reached)
    by_cases live : p.status = .playable
    · apply Or.inr
      refine ⟨live, ?_⟩
      by_cases turn : p.turn = side
      · simp [checkTactic, reached, live, turn, List.any_eq_true] at accepted
        obtain ⟨m, _, step⟩ := accepted
        cases played : p.play m with
        | error err => simp [played, Except.toOption] at step
        | ok q =>
          simp [played, Except.toOption] at step
          simpa [turn] using (show ∃ m q, p.play m = .ok q ∧
              ForcesWithin side target n q from ⟨m, q, played, ih q step⟩)
      · simp [checkTactic, reached, live, turn, List.all_eq_true] at accepted
        simp only [ite_eq_right turn]
        intro m q played
        exact ih q (accepted m q (Position.mem_legalMoves_iff.mpr played))
    · simp [checkTactic, reached, live] at accepted

/-- Check a bounded refutation of an attacking objective. Only the defender's
move choices may be restricted. The attacker is allowed every legal move. -/
def checkDefense (side : Color) (goal : Position → Bool)
    (replies : Position → List (Move × Position)) : Nat → Position → Bool
  | 0, p => !goal p
  | n + 1, p => !goal p &&
    (if p.turn == side then
       (replies p).all fun (_, q) => checkDefense side goal replies n q
     else match replies p with
       | [] => p.status != .playable
       | first :: rest => (first :: rest).any fun (_, q) => checkDefense side goal replies n q)

/-- An accepted defense refutes the bounded attack when its move enumeration
covers every attacker move and contains only legal defender replies. -/
theorem checkDefense_sound (side : Color) (goal : Position → Bool)
    (replies : Position → List (Move × Position))
    (covers : ∀ p m q, p.turn = side → p.play m = .ok q → (m, q) ∈ replies p)
    (legal : ∀ p m q, p.turn ≠ side → (m, q) ∈ replies p → p.play m = .ok q)
    (target : Position → Prop) (checkpoint : ∀ p, target p → goal p = true)
    (n : Nat) (p : Position) (accepted : checkDefense side goal replies n p = true) :
    ¬ ForcesWithin side target n p := by
  induction n generalizing p with
  | zero =>
    intro reached
    simp [checkDefense, checkpoint p reached] at accepted
  | succ n ih =>
    rintro (reached | ⟨live, attack⟩)
    · simp [checkDefense, checkpoint p reached] at accepted
    · by_cases turn : p.turn = side
      · simp [checkDefense, turn, List.all_eq_true] at accepted
        simp [turn] at attack
        obtain ⟨m, q, played, rest⟩ := attack
        exact ih q (accepted.2 m q (covers p m q turn played)) rest
      · cases moves : replies p with
        | nil => simp [checkDefense, live, turn, moves] at accepted
        | cons first rest =>
          simp only [checkDefense, turn, beq_iff_eq, moves, Bool.and_eq_true] at accepted
          have witness : (first :: rest).any (fun (_, q) => checkDefense side goal replies n q) = true :=
            accepted.2
          obtain ⟨⟨m, q⟩, mem, next⟩ := List.any_eq_true.mp witness
          simp only [ite_eq_right turn] at attack
          exact ih q next (attack m q (legal p m q turn (moves.symm ▸ mem)))

/-- Replay one nominated defense per history while enumerating all legal attacks.
Histories are stored most recent move first. -/
def replayDefense (side : Color) (goal : Position → Bool)
    (allows : List Move → Move → Bool) : Nat → Position → List Move → Bool
  | 0, p, _ => !goal p
  | n + 1, p, path => !goal p && (p.status != .playable ||
    (if p.turn == side then p.legalMoves.all fun (m,q) =>
       replayDefense side goal allows n q (m :: path)
     else p.legalMoves.any fun (m,q) =>
       allows path m && replayDefense side goal allows n q (m :: path)))

/-- A successful replay refutes bounded forcing for the entire supplied objective. -/
theorem replayDefense_sound (side : Color) (goal : Position → Bool)
    (allows : List Move → Move → Bool) (n : Nat) (p : Position) (path : List Move)
    (ok : replayDefense side goal allows n p path = true) :
    ¬ ForcesWithin side (fun q => goal q = true) n p := by
  induction n generalizing p path with
  | zero =>
    intro hit
    simp [ForcesWithin] at hit
    simp [replayDefense, hit] at ok
  | succ n ih =>
    rintro (hit | ⟨live, forced⟩)
    · simp [replayDefense, hit] at ok
    · by_cases turn : p.turn = side
      · simp [replayDefense, live, turn, List.all_eq_true] at ok
        simp [turn] at forced
        obtain ⟨m,q,played,rest⟩ := forced
        exact ih q _ (ok.2 m q (Position.mem_legalMoves_iff.mpr played)) rest
      · simp [replayDefense, live, turn, List.any_eq_true] at ok
        obtain ⟨m,q,mem,_,step⟩ := ok.2
        simp [turn] at forced
        exact ih q _ step (forced m q (Position.mem_legalMoves_iff.mp mem))

/-- Replay nominated attacking moves and independently enumerate every defense. -/
def replayAttack (side : Color) (goal : Position → Bool)
    (allows : List Move → Move → Bool) : Nat → Position → List Move → Bool
  | 0, p, _ => goal p
  | n + 1, p, path => goal p || (p.status == .playable &&
    (if p.turn == side then p.legalMoves.any fun (m,q) =>
       allows path m && replayAttack side goal allows n q (m :: path)
     else p.legalMoves.all fun (m,q) =>
       replayAttack side goal allows n q (m :: path)))

/-- Successful attack replay establishes the bounded objective. -/
theorem replayAttack_sound (side : Color) (goal : Position → Bool)
    (allows : List Move → Move → Bool) (n : Nat) (p : Position) (path : List Move)
    (ok : replayAttack side goal allows n p path = true) :
    ForcesWithin side (fun q => goal q = true) n p := by
  induction n generalizing p path with
  | zero => exact ok
  | succ n ih =>
    by_cases hit : goal p = true
    · exact Or.inl hit
    · simp only [replayAttack, hit, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at ok
      refine Or.inr ⟨ok.1, ?_⟩
      by_cases turn : p.turn = side
      · simpa only [ite_eq_left turn] using (show ∃ m q, p.play m = .ok q ∧
            ForcesWithin side (fun q => goal q = true) n q from by
          have choice := ok.2
          simp [turn, List.any_eq_true] at choice
          obtain ⟨m,q,mem,_,step⟩ := choice
          exact ⟨m,q,Position.mem_legalMoves_iff.mp mem,ih q _ step⟩)
      · simp only [ite_eq_right turn]
        intro m q played
        have branches := ok.2
        simp [turn, List.all_eq_true] at branches
        exact ih q _ (branches m q (Position.mem_legalMoves_iff.mpr played))

end Chess.Traps
