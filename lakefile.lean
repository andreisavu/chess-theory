import Lake

open Lake DSL

package chessTheory where
  testDriver := "ChessTests"
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`linter.all, true⟩
  ]

@[default_target]
lean_lib ChessTheory where
  globs := #[.one `ChessTheory, .submodules `ChessTheory]

@[default_target]
lean_lib ChessTheoryTests where
  globs := #[.one `ChessTheoryTests, .submodules `ChessTheoryTests]

@[default_target]
lean_lib ChessNotation where
  globs := #[.one `ChessNotation, .submodules `ChessNotation]

@[default_target]
lean_lib ChessNotationTests where
  globs := #[.one `ChessNotationTests, .submodules `ChessNotationTests]

@[default_target]
lean_lib ChessTactics where
  globs := #[.one `ChessTactics, .submodules `ChessTactics]

@[default_target]
lean_lib ChessTacticsTests where
  globs := #[.one `ChessTacticsTests, .submodules `ChessTacticsTests]

@[default_target]
lean_lib ChessKingRookKing where
  globs := #[.one `ChessKingRookKing, .submodules `ChessKingRookKing]

@[default_target]
lean_lib ChessKingRookKingTests where
  globs := #[.one `ChessKingRookKingTests, .submodules `ChessKingRookKingTests]

@[default_target]
lean_lib ChessTests

/-- Check file size and import boundaries without compiling the library. -/
@[lint_driver]
script checkStructure do
  let child ← IO.Process.spawn {
    cmd := "lean"
    args := #["-DwarningAsError=true", "-Dlinter.all=true", "--run", "scripts/CheckStructure.lean"]
  }
  child.wait
