import Chess.BoundedStrategy
import Chess.Material

namespace Chess.Traps

/-- Material is measured from the setter's position before offering the bait. -/
structure MaterialTarget where
  /-- Integer values in the same units as the threshold. -/
  value : PieceKind → Int
  /-- Required net improvement over the baseline. -/
  gain : Nat
  /-- A material swing must be positive. -/
  positive : 0 < gain
  /-- Number of additional plies for which the improvement must hold. -/
  consolidation : Nat

/-- Secure the gain on a live board or with a winning checkmate. -/
def MaterialTarget.secured (t : MaterialTarget) (side : Color) (start : Position) :
    Position → Prop :=
  HoldsFor side (fun p =>
    (p.status = .playable ∨ p.status = .checkmate side) ∧
    p.board.materialBalance side t.value ≥ start.board.materialBalance side t.value + t.gain)
    t.consolidation

/-- Evidence for a delayed material trap, with an explicit legal alternative.
The two horizons count plies after the defender chooses. -/
structure MaterialTrap (start : Position) (target : MaterialTarget) (shallow horizon : Nat) where
  /-- The move offering the bait and the two defender choices. -/
  offer : Move
  /-- Reply triggering the tactic. -/
  bait : Move
  /-- Reply escaping the bounded punishment. -/
  escape : Move
  /-- Board on which the defender chooses. -/
  choice : Position
  /-- Board after taking the bait. -/
  triggered : Position
  /-- Board after declining. -/
  escaped : Position
  /-- The offer legally reaches the choice. -/
  offered : start.play offer = .ok choice
  /-- Accepting reaches the trigger. -/
  took : choice.play bait = .ok triggered
  /-- Declining reaches the alternative. -/
  declined : choice.play escape = .ok escaped
  /-- The tactical horizon extends beyond the shallow horizon. -/
  depth : shallow < horizon
  /-- The gain cannot be forced within the shallow horizon. -/
  delayed : ¬ ForcesWithin start.turn (target.secured start.turn start) shallow triggered
  /-- Every defense after acceptance permits a forced gain within the tactical horizon. -/
  forced : ForcesWithin start.turn (target.secured start.turn start) horizon triggered
  /-- The alternative escapes the same bounded gain. -/
  avoids : ¬ ForcesWithin start.turn (target.secured start.turn start) horizon escaped

/-- A specified shallow observer strictly prefers the bait, scoring for the defender. -/
def MaterialTrap.misleads {p t k h} (trap : MaterialTrap p t k h)
    (score : Position → Int) : Prop := score trap.escaped < score trap.triggered

/-- Accepting the hook gives the defender an immediate material improvement
relative to the pre-offer balance, using the target valuation. -/
def MaterialTrap.hasGambitHook {p t k h} (trap : MaterialTrap p t k h) : Prop :=
  trap.triggered.board.materialBalance p.turn t.value < p.board.materialBalance p.turn t.value

/-- Every legal reply other than the recorded escape allows the same punishment
within the same horizon. The certificate already proves that the escape works. -/
def MaterialTrap.hasUniqueEscape {p t k h} (trap : MaterialTrap p t k h) : Prop :=
  ∀ m q, trap.choice.play m = .ok q → m ≠ trap.escape →
    ForcesWithin p.turn (t.secured p.turn p) h q

end Chess.Traps
