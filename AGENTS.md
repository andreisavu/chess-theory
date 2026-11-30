# Chess theory in Lean

## Where code and tests go

| Public import | Library directory | What belongs here | Test directory |
| --- | --- | --- | --- |
| `Chess` | `Chess/` | Board geometry, attacks, legal moves, position validation, FEN, game rules, and general proof infrastructure | `ChessTests/` |
| `ChessNotation` | `ChessNotation/` | SAN move resolution, SAN on a live game, and PGN parsing and replay | `ChessNotationTests/` |
| `ChessTactics` | `ChessTactics/` | Checkers and evasions, absolute pins, forks, skewers, and discovered attacks | `ChessTacticsTests/` |
| `ChessKingRookKing` | `ChessKingRookKing/` | KRK placements, rook barriers, room measures, squeeze and edge-mate proofs | `ChessKingRookKingTests/` |

- `Chess/Attack.lean` supplies king-safety checks used by move legality. Put explanations of a check and its possible evasions in `ChessTactics/Check.lean`.
- A FEN describes a single position. Its parser and regression cases belong in core. A test that exercises SAN or replays PGN belongs in the notation suite, even when it checks a draw, a move clock, or a forced line afterward.
- `Chess/Outcome.lean` handles board status. `Chess/History.lean` and `Chess/GameState.lean` handle repetition, draw claims, and live-game transitions.
- For lines where each ply is the sole legal move, use `Chess/Forced.lean` for positions and `Chess/GameForced.lean` for live games. General strategy and progress proofs against all opponent replies go in `Chess/Strategy.lean`. Put progress arguments specific to king and rook versus king in `ChessKingRookKing/`.
- The public declaration namespace is `Chess`, including `Chess.SAN`, `Chess.PGN`, and `Chess.KRK`. Core modules import specific core modules. Each specialized library imports modules from core and its own directory.
- Expose public modules in the matching root file, such as `ChessNotation.lean`. Test modules import public entry points. Register each test module in its suite root, such as `ChessNotationTests.lean`. `ChessTests.lean` collects the core suite and `ChessAllTests.lean` collects all four suites for `lake test`.
- `lakefile.lean` registers build targets and the test driver. `scripts/CheckStructure.lean` checks import boundaries and test registration. `README.md` covers usage and `RESEARCH.md` tracks research directions.

## Proof and build checks

- Use the exact version in `lean-toolchain` via elan. Run `lake build` before handing off. For a focused iteration, use `lake build +Chess.Module`.
- Fix warnings and lint findings at the source. No `sorry`, `admit`, new axioms, or lint suppressions.
- Search with `rg` and read the relevant module and imports first. Skip `.lake/`; inspect Lean or dependency sources only for a specific API question.
- State assumptions explicitly. Separate placement, geometry, legal play, and strategic claims. Use the standard library unless a concrete need justifies a dependency.
- For a stuck proof, use bundled Lean Beam to inspect the local goal and try tactics before editing. See the README for the short command sequence.
- For key results, guard `#print axioms` and check the statement against chess examples and near misses.
- Run `lake lint` after changing module layout or imports. Library modules have a 300-line and eight direct project import limit. Import specific modules within the library.
