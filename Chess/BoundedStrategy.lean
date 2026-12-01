import Chess.Outcome

namespace Chess

/-- Reach a board objective within a ply budget against all legal replies. -/
def ForcesWithin (side : Color) (goal : Position → Prop) : Nat → Position → Prop
  | 0, p => goal p
  | n + 1, p => goal p ∨ (p.status = .playable ∧
      if p.turn = side then ∃ m q, p.play m = .ok q ∧ ForcesWithin side goal n q
      else ∀ m q, p.play m = .ok q → ForcesWithin side goal n q)

/-- Maintain a board predicate over up to the given number of further plies.
Terminal positions stop play and must themselves satisfy the predicate. -/
def HoldsFor (side : Color) (safe : Position → Prop) : Nat → Position → Prop
  | 0, p => safe p
  | n + 1, p => safe p ∧ (p.status = .playable →
      if p.turn = side then ∃ m q, p.play m = .ok q ∧ HoldsFor side safe n q
      else ∀ m q, p.play m = .ok q → HoldsFor side safe n q)

end Chess
