# Chess theory in Lean

A workspace for exploring chess through precise definitions, executable models,
and machine-checked proofs in Lean 4.

The goal is to work from board geometry toward legal play, endgames, and strategic
ideas, making the assumptions behind each result explicit.

## Get started

Install [Lean via elan](https://lean-lang.org/install/) and, optionally, VS Code
with the recommended Lean 4 extension. Then, in this repository:

```sh
lake build
```

Elan reads `lean-toolchain` and downloads the pinned Lean version automatically.
No Mathlib or other external Lean packages are required. Open `ChessTheoryTests.lean`
in VS Code to inspect examples and proof states.

## What is here

- `ChessTheory/Basic.lean`: colors, pieces, bounded board coordinates, placements,
  and proofs about updating a placement.
- `ChessTheory/Geometry.lean`: bishop diagonal geometry and a proof that a bishop
  stays on the same square color.
- `ChessTheory.lean`: public library imports.
- `ChessTheoryTests.lean`: checked examples, built by the default `lake build`.

Coordinates are zero-based: a1 is `(0, 0)` and h8 is `(7, 7)`. Square color is
represented by coordinate-sum parity. A board is a function from squares to
optional pieces; it need not represent a reachable or legal chess position.
`BishopAligned` excludes staying still but does not check occupancy or king safety.

## First directions

1. Define the remaining piece geometries and prove symmetry and boundary properties.
2. Add paths and blockers, then distinguish attacks from legal moves.
3. Model positions, side to move, check, and king safety; include castling rights,
   en passant state, and promotion when implementing full chess rules.
4. Define terminal outcomes and history-dependent draw rules explicitly.
5. Explore small endgames and strategic statements with precise hypotheses.

These are research directions, not implemented features. Full-game claims must
account for the relevant rules and history; geometric lemmas stand independently.

## Contributing an exploration

Add a focused module under `ChessTheory/`, import it in `ChessTheory.lean`, and
include small examples in `ChessTheoryTests.lean`. Explain what your definitions
cover and which assumptions a theorem needs. Run `lake build` before submitting.
The same strict settings apply locally and in CI. Lake enables Lean's optional
linters and treats compiler and linter warnings as errors. The default build checks
every module under `ChessTheory/` and the regression examples. CI also runs sandboxed
`lake check` on Linux to replay proofs and reject nonstandard axioms.

For a focused build, run `lake build +ChessTheory.Geometry`. Use the full
`lake build` before submitting.

## Module structure

Run `lake lint` (requires Python 3.9+) locally or see the CI
structure step. Project Lean files are capped at 300 physical lines, including
comments and blank lines. Modules under `ChessTheory/` can directly import up to
eight project modules, all from that directory. The root `ChessTheory.lean`
re-exports the public API, and `ChessTheoryTests.lean` imports that API.

The checker uses Lean's own import parser. Lake still checks compilation and
import cycles. When a cap is reached, split by responsibility and keep related
definitions and lemmas together.

## Proof feedback

Use the pinned toolchain's [Lean Beam CLI](https://github.com/leanprover/lean-beam)
when a compiler error leaves the next proof step unclear. Start
`lake env lean-beam serve` in one terminal. From another:

```sh
lake env lean-beam update ChessTheory/Geometry.lean
lake env lean-beam goals before ChessTheory/Geometry.lean 1 21 4
lake env lean-beam --root "$PWD" stop
```

Use the document version returned by `update` in place of `1` when it differs.
Beam positions start at zero. Use `sync` for diagnostics and `run-at` to try a
tactic at a position without editing the source. See `lake env lean-beam --help`.

The regression module guards the axiom reports for the bishop theorems. Review
changes to those reports and use concrete examples and near misses to check that
the theorem statement captures the intended chess claim.

The project uses the Apache 2.0 license; see [LICENSE](LICENSE).
