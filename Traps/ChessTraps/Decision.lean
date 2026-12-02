import Chess.Retrograde

namespace Chess.Traps

/-- Whether each legal reply allows the other side to force a board objective.
Depth starts after the reply. The caller supplies an already-bound objective. -/
def decisionProfile (choice : Position) (goal : Position → Bool) (depth : Nat) :
    List (Move × Bool) :=
  choice.analysisMoves.map fun (m, q) => (m, retrogradeLayer choice.turn.opponent goal depth q)

/-- The exhaustive profile contains a positive entry exactly for legal triggering moves. -/
theorem mem_decisionProfile_true (choice : Position) (goal : Position → Bool) (depth : Nat)
    (m : Move) : (m, true) ∈ decisionProfile choice goal depth ↔
      ∃ q, choice.play m = .ok q ∧
        ForcesWithin choice.turn.opponent (fun r => goal r = true) depth q := by
  simp [decisionProfile, List.mem_map, Prod.exists, Position.mem_analysisMoves_iff,
    retrogradeLayer_correct]
  constructor
  · rintro ⟨_, q, played, rfl, won⟩
    exact ⟨q, played, won⟩
  · rintro ⟨q, played, won⟩
    exact ⟨m, q, played, rfl, won⟩

end Chess.Traps
