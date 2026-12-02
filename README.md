# Chess theory in Lean

Chess Theory uses Lean to turn chess analysis into precise claims about legal play. The project provides executable rules for orthodox chess, tools for replaying games and identifying tactics, and machine-checked endgame proofs.

The likely short- to medium-term focus is **characterizing traps in the opening, middlegame, and endgame**. For each trap, we want to know how the position arises, which reply triggers the tactic, what the attacker can force, and how long the forced effects take to play out, and when those effects become apparent. A trap can punish a mistake with mate, a lasting material swing, or conversion to a proven winning endgame. A gambit can supply the bait, and shallow analysis can help explain why taking it looks attractive.

The [Rust decision worker](advisor/README.md) assesses a proposed move from an arbitrary decision FEN against bounded mate and material objectives.

The [trap framework](TRAPS.md) defines what the agent can build, detect and avoid. The [implementation roadmap](ROADMAP.md) sets out the search, verification and LittlePly integration milestones.

See the [trap research guide](Traps/README.md) for how we measure forcing depth and concealment. Current trap studies include [an opening pawn grab in the Elephant Trap](Traps/ChessTrapsTests/Elephant.lean) and [an endgame pawn offer that leads to king and rook versus king](Traps/ChessTrapsTests/Model.lean).

Install [elan](https://lean-lang.org/install/) and run `lake build`. The repository pins its [Lean version](lean-toolchain) and uses the standard library.

| Import | Use it for | Examples |
| --- | --- | --- |
| [Chess](Chess.lean) | Board geometry, FEN, legal moves, game rules, and strategy proofs | [Core tests](ChessTests/) |
| [ChessNotation](ChessNotation.lean) | Resolve SAN or replay a PGN main line | [Replay tests](ChessNotationTests/PGN.lean) |
| [ChessTactics](ChessTactics.lean) | Explain checks, evasions, pins, forks, skewers, and discovered attacks | [Tactics tests](ChessTacticsTests/) |
| [ChessTraps](Traps/ChessTraps.lean) | Model delayed forced material gains and defensive alternatives | [Trap tests](Traps/ChessTrapsTests/) |
| [ChessKingRookKing](Endgames/ChessKingRookKing.lean) | Force checkmate with king and rook against a lone king | [Proof explained](KRK.md) · [Endgame tests](Endgames/ChessKingRookKingTests/) |
| [ChessKingKnightKing](Endgames/ChessKingKnightKing.lean) | Prove that no legal continuation of king and knight versus king reaches checkmate | [Capture and near miss](Endgames/ChessKingKnightKingTests/NoMate.lean) |
| [ChessKingBishopKing](Endgames/ChessKingBishopKing.lean) | Prove that no legal continuation of king and bishop versus king reaches checkmate | [Capture and near miss](Endgames/ChessKingBishopKingTests/NoMate.lean) |
| [ChessKingPawnKing](Endgames/ChessKingPawnKing.lean) | Prove a winning rook promotion from KPK | [Promotion tests](Endgames/ChessKingPawnKingTests/RookPromotion.lean) |

See the [endgame guide](Endgames/README.md) for theorem scopes, examples and conversions between material classes.

## Replay a game

```lean
import ChessNotation
open Chess

#eval do
  let replay ← PGN.load "1. f3 e5 2. g4 Qh4# 0-1"
  return (← replay.finish).outcome
```

Use `replay.step` to inspect a single ply. For examples involving repetition, move clocks, and draw claims, see the [history tests](ChessNotationTests/History.lean).

[Visual guide to retrograde analysis](https://github.com/andreisavu/chess-theory/blob/309ba41/Retrograde.html) · [Research directions and references](RESEARCH.md) · [Contributor guide](AGENTS.md) · [Apache 2.0 license](LICENSE)
