# Contributor guide

Use Lean and Rust for repository implementation, tests, tools and servers. Keep fixtures and reports as data or Markdown.

## Module ownership

Use the [README import table](README.md) to choose a library. Public declarations live under `Chess`, including `Chess.SAN`, `Chess.PGN`, and `Chess.KRK`.

- Put king-safety queries in [Attack](Chess/Attack.lean) and check explanations in [Check](ChessTactics/Check.lean).
- Keep FEN parsing and its regressions in core. Tests that use SAN or PGN belong in the notation suite, including adjudication tests.
- Use [Outcome](Chess/Outcome.lean) for board status, [History](Chess/History.lean) for repetition and draw thresholds, and [GameState](Chess/GameState.lean) for game transitions.
- Use [Forced](Chess/Forced.lean) and [GameForced](Chess/GameForced.lean) for unique board moves. Put proofs over all opponent replies in [Strategy](Chess/Strategy.lean) and KRK-specific progress in [ChessKingRookKing](Endgames/ChessKingRookKing/).
- Group trap models, tactics certificates, and their regressions under `Traps/`. Lake preserves the public `ChessTraps` import.
- Group material-specific libraries and their regression suites under [Endgames](Endgames/README.md). Put KPK promotion proofs in [ChessKingPawnKing](Endgames/ChessKingPawnKing/), which may import the KRK conversion theorem. Lake preserves the public import names. Put bishop-versus-king proofs in [ChessKingBishopKing](Endgames/ChessKingBishopKing/).
- Put king-and-knight versus king material, escape, and no-mate proofs in [ChessKingKnightKing](Endgames/ChessKingKnightKing/).
- Import specific modules from core or the same library. Expose new modules through their library root. Tests import public entry points and register in the matching suite root. [Structure checker](scripts/CheckStructure.lean) · [Test driver](ChessAllTests.lean)

## Proof workflow

1. Locate definitions with `rg` and read their imports. Skip `.lake/` unless investigating a dependency API. Prefer the standard library.
2. Express assumptions in types and theorem statements. Distinguish placement, geometry, legality, and strategy. Check key results against examples and near misses and guard their `#print axioms` output.
3. Iterate with `lake build +Chess.Geometry` (substitute the module). For a stuck proof, start `lake env lean-beam serve`, run `lake env lean-beam update FILE`, then `lake env lean-beam goals before FILE VERSION LINE COLUMN`. Use the returned version and zero-based coordinates. Try tactics with `run-at`.
4. Run `lake build` before handoff and `lake lint` after changing imports or layout. Run all suites with `lake test`. Fix warnings at source. Keep proofs free of `sorry`, `admit`, new axioms, and lint suppressions. [Lake configuration](lakefile.lean) · [CI proof checks](.github/workflows/lean.yml)
