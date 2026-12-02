# A trap is a choice with a concealed consequence

A **trap** arises when a move gives the opponent a plausible reply that lets you force a payoff, while another legal reply avoids that payoff over the same horizon. The **bait** explains why someone might choose the reply. The **payoff** says what you can guarantee once they do. A sacrifice is one way to supply bait.

In the French example, taking a bishop on d6 looks profitable. The capturing bishop leaves f4, where it guarded d2. Black can now play a knight fork on d2 with check and win the queen. The lost guard is the geometric mechanism; material is the eventual payoff. A structural trap can end at the geometry itself. For example, the goal could be *establish a knight on d6 and keep it there through the opponent’s next two turns*. That is a testable achievement. Its strategic value depends on what the knight restricts or enables. [French example](discovery/piece-sacrifices.md)

## Existing primitives

| Question | Library primitive |
|---|---|
| What can I force, and how soon? | `ForcesWithin` accepts any board predicate. `retrogradeLayer` computes membership at each ply budget. First entry gives exact forcing depth. [Strategy](../Chess/BoundedStrategy.lean) · [Layers](../Chess/Retrograde.lean) |
| Does the advantage last? | `HoldsFor` expresses bounded maintenance. `MaterialTarget.secured` measures a swing from before the offer; `liveMaterial` checks a lead through every immediate reply on a playable board. [Material](ChessTraps/Material.lean) · [Consolidation](ChessTraps/OpeningMaterial.lean) |
| Is there really a choice? | `checkFork` compares bait and escape against the same Boolean goal. `checkTactic` and `checkDefense` verify nominated strategies against all opposing moves. [Fork](ChessTraps/Fork.lean) · [Certificates](ChessTraps/Certificate.lean) |
| Who would take it? | `MaterialTrap.misleads` compares two replies for a specified observer. The Sunfish profiles also record an unrestricted move choice. The blind drill measures a player’s actual choice. [Model](ChessTraps/Material.lean) · [Observer](https://github.com/andreisavu/chess-theory/blob/309ba41/Traps/discovery/sunfish_depth.py) · [Drill](https://github.com/andreisavu/chess-theory/blob/309ba41/Traps/discovery/calculation_drill.py) |

## Proposed primitives

- **Objective-independent trap witness.** Generalize `MaterialTrap` to carry any payoff, its horizon, a forcing strategy after acceptance, and a defense after declining. Supply reusable geometric predicates for occupation, entry squares and restricted mobility. Express alternatives directly, such as “win the exchange **or** secure the outpost,” so different defenses can concede different advantages.
- **Offer quality and reply profile.** Compare the offer with the setter’s best alternative under best defense. For each plausible reply, record the guaranteed consequence and whether an unaided observer selects it at each tested horizon. An exceptional trap costs little to offer, tempts a capable opponent, and gives a durable advantage when accepted. Forcing depth alone measures none of that appeal.
- **Composition by conversion.** If you can force structure A within *h* plies, and from every resulting A-position you can force critical advantage B within *k* more, you can force B within *h + k*. If A merely enables another trap, its bait is a second opponent choice. Track what you retain when they decline again. A sequence becomes a forced advantage only when every defensive branch reaches an acceptable payoff.
