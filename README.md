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
No Mathlib or other external Lean packages are required. Open a module under
`ChessTests/`, `ChessNotationTests/`, `ChessTacticsTests/`, or
`ChessKingRookKingTests/` in VS Code to inspect examples and proof states.

## What is here

- `Chess/Basic.lean`: colors, pieces, bounded board coordinates, placements,
  and proofs about updating a placement.
- `Chess/Geometry.lean`: bishop diagonal geometry and a proof that a bishop
  stays on the same square color.
- `Chess.lean` exposes the core chess rules, geometry, and strategy framework.
- `ChessNotation.lean` exposes SAN move resolution and PGN game replay. FEN parsing is part of core.
- `ChessTactics.lean` exposes check evasions, pins, forks, skewers, and discovered checks.
- `ChessKingRookKing.lean` exposes the KRK edge mate, rook barrier, room, and safe squeeze proofs.

Coordinates are zero-based: a1 is `(0, 0)` and h8 is `(7, 7)`. Square color is
represented by coordinate-sum parity. A board is a function from squares to
optional pieces; it need not represent a reachable or legal chess position.
`BishopAligned` excludes staying still but does not check occupancy or king safety.

## Module dependencies

`Basic`, `Position`, and piece geometry define the data and movement patterns.
`Attack` checks occupancy and blockers, and `Validation` builds on attack
queries to check local position invariants. FEN uses `Validation` directly.
`Move` adds legal transitions and enumeration. `Outcome`, `History`, and
`GameState` build on those rules to adjudicate observed play. SAN and PGN are
notation adapters. The forced-line modules use the rules directly.

Use `import Chess` for the core alone. Add `import ChessTactics` for tactical
queries such as `Chess.Position.evasions`. Import the endgame library to use its proofs.

```lean
import ChessKingRookKing

#check Chess.KRK.inwardSlide_reducesRoom_afterEveryReply
```

Build one suite with its Lake target, for example `lake build ChessNotationTests`.
Run `lake test` to check all four suites.

## Positions and game replay

- `PieceGeometry` defines empty-board attack patterns and a separate pawn advance.
- `Position.initial` gives the orthodox starting placement, side to move, castling
  rights, en passant target, and move clocks. `FEN.parse` reads all six fields
  and checks basic consistency, including king safety before an indicated en passant
  double advance. FEN does not encode the prior game history.
  `Position.LocallyConsistent` is the contract shared by FEN, move validation,
  and board status: it checks selected local invariants and does not establish
  reachability from the orthodox starting position. Successful moves preserve it,
  and `legalMoves` enumerates exactly the accepted moves.
- `Board.attacked` accounts for blockers. `Position.play` validates a coordinate
  move, checks king safety, and updates state, including castling, en passant,
  and promotion. `SAN.play` resolves a SAN token against legal moves.
- `PGN.load` loads one game's main line from a string. `Replay.step` validates
  the next ply and returns its move and an updated cursor, or `none` at the end.
  `Replay.finish` returns a `CompletedReplay` with the final game state, ply count, tags, and resolved outcome.

```lean
import ChessNotation

open Chess

#eval do
  let game ← PGN.load "1. e4 e5 2. Nf3 Nc6 *"
  let some (move, next) ← game.step | throw "empty game"
  return (move, next.position.enPassant.map Square.algebraic)
```

PGN reads tag pairs, including a custom `SetUp` and `FEN`. It skips comments,
annotations and variations. It checks SAN capture, disambiguation, promotion, and
check/mate notation and checks that the header result agrees with the movetext.
`Replay.outcome` returns `none` while moves remain. After the last ply, it
distinguishes an unfinished record (`*`) from a recorded win or draw.

`Position.status` classifies boards as invalid, playable, checkmate, or
stalemate. Replay also stops at fivefold repetition, the 75-move rule, and dead
positions recognized by material. Threefold repetition and the 50-move rule are
separate claim queries. A contradictory result fails validation. A recorded win
or draw with no board or history explanation has an unknown reason.

The dead-position check recognizes bare kings, a lone bishop or knight, and
positions with only same-color-square bishops besides the kings. It does not
decide every possible dead position. Replay counts repetitions from its starting
position. Historical reachability, claim events in PGN, variation replay, and
database loading remain outside the model.

## Forced lines

`Position.forcedMove` finds a sole legal board move. `GameState` pairs that
board state with observed repetition history and blocks play after an
established ending. PGN replay uses the same game rules.

`GameState.checkUniqueBoardMoveLine` checks a supplied list of moves. Each must be the
sole legal board move in a live game, and the last state must be checkmate,
stalemate, or an automatic draw. Lean proves that a successful check witnesses
`GameState.UniqueBoardMoveLine`. Optional draw claims remain available as separate player
actions. The checker does not search for moves or choose whether to claim.

## Contributing an exploration

Put shared chess results under `Chess/`, SAN and PGN under `ChessNotation/`,
tactical analysis under `ChessTactics/`, and KRK proofs under `ChessKingRookKing/`.
Expose each public module from its library entry point and add examples to its test suite. Explain what your definitions cover and which
assumptions a theorem needs. Run `lake build` before submitting.
The same strict settings apply locally and in CI. Lake enables Lean's optional
linters and treats compiler and linter warnings as errors. The default build checks
all libraries and their regression examples. CI also runs sandboxed
`lake check` on Linux to replay proofs and reject nonstandard axioms.

For a focused build, run `lake build +Chess.Geometry`. Use the full
`lake build` before submitting.

## Module structure

Run `lake lint` locally or see the CI
structure step. Project Lean files are capped at 300 physical lines, including
comments and blank lines. Each library module can directly import up to eight
project modules. Core modules import specific core modules. Specialized modules
import from their own library and from core. Test modules use the corresponding public
library entry points. The checker verifies that each test file appears in its
suite and that `ChessAllTests.lean` imports all suites.

The checker uses Lean's own import parser. Lake still checks compilation and
import cycles. When a cap is reached, split by responsibility and keep related
definitions and lemmas together.

## Proof feedback

Use the pinned toolchain's [Lean Beam CLI](https://github.com/leanprover/lean-beam)
when a compiler error leaves the next proof step unclear. Start
`lake env lean-beam serve` in one terminal. From another:

```sh
lake env lean-beam update Chess/Geometry.lean
lake env lean-beam goals before Chess/Geometry.lean 1 21 4
lake env lean-beam --root "$PWD" stop
```

Use the document version returned by `update` in place of `1` when it differs.
Beam positions start at zero. Use `sync` for diagnostics and `run-at` to try a
tactic at a position without editing the source. See `lake env lean-beam --help`.

The regression module guards the axiom reports for the bishop theorems. Review
changes to those reports and use concrete examples and near misses to check that
the theorem statement captures the intended chess claim.

The project uses the Apache 2.0 license; see [LICENSE](LICENSE).
