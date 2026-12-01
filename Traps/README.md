# Trap research

Start at the reply that takes the bait. Ask what the attacker can force from that point, how long the defender can delay it, and when the consequence becomes apparent. Record which replies avoid the punishment and whether the escape is unique. [Lean model](ChessTraps/Material.lean)

**Forcing depth** is the least number of plies after the bait in which the attacker can secure the specified outcome against every defense. For material, measure the swing from before the offer and state the additional consolidation window. An exact depth of (d) requires a forcing strategy within (d) plies and a defense that avoids the secured outcome through (d-1).

**Concealment** depends on what the defender can see when choosing a reply. A long sequence of checks can be easy to recognize, while a short tactic can hinge on an unexpected quiet move or sacrifice. For a specified evaluator and search procedure, record the first tested depth at which the escape outranks the bait. Report the tested range and any later reversals. Human difficulty requires evidence about players.

In the Elephant Trap, White's pawn grab allows Black to secure a three-point swing in two to seven plies with one additional ply of consolidation. White can escape the same bounded punishment with `6.e3`. The apparent pin makes the pawn grab attractive, and the intervening check explains why taking Black's queen fails. The certificate establishes the forcing bounds and the escape. Exact depth and evaluator-based concealment remain open. [Elephant Trap certificate](ChessTrapsTests/Elephant.lean)
