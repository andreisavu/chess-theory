# Working in this repository

This is a Lean 4 research library for exploring chess theory.

- Run `lake build` after changing Lean code; it checks both the library and examples.
- Keep proofs complete. Do not add `sorry`, `admit`, or new axioms.
- State assumptions explicitly and distinguish movement geometry, legal moves,
  game rules, and strategic claims. A placement is not necessarily a legal position.
- Keep foundational definitions in `ChessTheory/`; import public modules from
  `ChessTheory.lean`. Put small regression examples in `ChessTheoryTests.lean`.
- Prefer Lean's standard library initially. Add dependencies only for a concrete need;
  keep the toolchain and dependency revisions reproducible.
- Document the scope and limitations of each formalization. Do not describe a
  computed example as a general theorem.
