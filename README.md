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
CI builds the library and examples and rejects unfinished proofs or extra axioms.

The project uses the Apache 2.0 license; see [LICENSE](LICENSE).
