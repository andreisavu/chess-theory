# Chess theory in Lean

Executable rules for orthodox chess and machine-checked proofs about legal play, tactics, and endgames.

Install [elan](https://lean-lang.org/install/) and run `lake build`. The repository pins its [Lean version](lean-toolchain) and uses the standard library.

| Import | Use it for | Examples |
| --- | --- | --- |
| [Chess](Chess.lean) | Board geometry, FEN, legal moves, game rules, and strategy proofs | [Core tests](ChessTests/) |
| [ChessNotation](ChessNotation.lean) | Resolve SAN or replay a PGN main line | [Replay tests](ChessNotationTests/PGN.lean) |
| [ChessTactics](ChessTactics.lean) | Explain checks, evasions, pins, forks, skewers, and discovered attacks | [Tactics tests](ChessTacticsTests/) |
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

[Research directions and references](RESEARCH.md) · [Contributor guide](AGENTS.md) · [Apache 2.0 license](LICENSE)
