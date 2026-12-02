import Chess.Retrograde

namespace Chess.Traps

/-- Compare two legal replies to one offer at the same objective and horizon.
The accepted reply first enters the winning layer at exactly depth n + 1. -/
def checkFork (start : Position) (goal : Position → Bool) (n : Nat)
    (offer bait escape : Move) : Bool := Id.run do
  let .ok choice := start.play offer | return false
  let .ok taken := choice.play bait | return false
  let .ok declined := choice.play escape | return false
  let layer := retrogradeLayer start.turn goal
  return layer (n + 1) taken && !layer n taken && !layer (n + 1) declined

/-- Successful replay witnesses both the exact punishment and a bounded escape. -/
theorem checkFork_sound {start : Position} {goal : Position → Bool} {n : Nat}
    {offer bait escape : Move} (ok : checkFork start goal n offer bait escape = true) :
    ∃ choice taken declined, start.play offer = .ok choice ∧
      choice.play bait = .ok taken ∧ choice.play escape = .ok declined ∧
      ForcesWithin start.turn (fun q => goal q = true) (n + 1) taken ∧
      (∀ k ≤ n, ¬ ForcesWithin start.turn (fun q => goal q = true) k taken) ∧
      ¬ ForcesWithin start.turn (fun q => goal q = true) (n + 1) declined := by
  cases a : start.play offer with
  | error => simp [checkFork, a] at ok
  | ok choice =>
    cases b : choice.play bait with
    | error => simp [checkFork, a, b] at ok
    | ok taken =>
      cases c : choice.play escape with
      | error => simp [checkFork, a, b, c] at ok
      | ok declined =>
        simp only [checkFork, a, b, c, Id.run, pure, Bool.and_eq_true, Bool.not_eq_true'] at ok
        have exactDepth := (retrogradeLayer_exact start.turn goal n taken).mp
          ⟨ok.1.1, by simpa using ok.1.2⟩
        refine ⟨choice, taken, declined, rfl, b, c, exactDepth.1, exactDepth.2, ?_⟩
        intro win
        have hit := (retrogradeLayer_correct start.turn goal (n + 1) declined).mpr win
        simp [hit] at ok

end Chess.Traps
