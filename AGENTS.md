# Chess theory in Lean

- Use the exact version in `lean-toolchain` via elan. Run `lake build` before handing off. For a focused iteration, use `lake build +ChessTheory.Module`.
- Fix warnings and lint findings at the source. No `sorry`, `admit`, new axioms, or lint suppressions.
- Search with `rg` and read the relevant module and imports first. Skip `.lake/`; inspect Lean or dependency sources only for a specific API question.
- Put library modules in `ChessTheory/` and expose public modules via `ChessTheory.lean`. Put regression examples in `ChessTheoryTests/` and import them in `ChessTheoryTests.lean`.
- State assumptions explicitly. Separate placement, geometry, legal play, and strategic claims. Use the standard library unless a concrete need justifies a dependency.
- For a stuck proof, use bundled Lean Beam to inspect the local goal and try tactics before editing. See the README for the short command sequence.
- For key results, guard `#print axioms` and check the statement against chess examples and near misses.
- Run `lake lint` after changing module layout or imports. Library modules have a 300-line and eight direct project import limit. Import specific modules within the library.
