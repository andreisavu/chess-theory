import Lake

open Lake DSL

package chessTheory where
  testDriver := "ChessTheoryTests"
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

/-- Check file size and import boundaries without compiling the library. -/
@[lint_driver]
script checkStructure do
  let child ← IO.Process.spawn {
    cmd := "lean"
    args := #["-DwarningAsError=true", "-Dlinter.all=true", "--run", "scripts/CheckStructure.lean"]
  }
  child.wait
