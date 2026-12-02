import Lake

open Lake DSL

package chess where
  testDriver := "ChessAllTests"
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`warningAsError, true⟩,
    ⟨`linter.all, true⟩
  ]

@[default_target]
lean_lib Chess where
  globs := #[.one `Chess, .submodules `Chess]

@[default_target]
lean_lib ChessTests where
  globs := #[.one `ChessTests, .submodules `ChessTests]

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
  srcDir := "Endgames"
  globs := #[.one `ChessKingRookKing, .submodules `ChessKingRookKing]

@[default_target]
lean_lib ChessKingRookKingTests where
  srcDir := "Endgames"
  globs := #[.one `ChessKingRookKingTests, .submodules `ChessKingRookKingTests]

@[default_target]
lean_lib ChessAllTests

/-- Check file size and import boundaries without compiling the library. -/
@[lint_driver]
script checkStructure do
  let child ← IO.Process.spawn {
    cmd := "lean"
    args := #["-DwarningAsError=true", "-Dlinter.all=true", "--run", "scripts/CheckStructure.lean"]
  }
  child.wait

@[default_target]
lean_lib ChessKingKnightKing where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessKingKnightKingTests where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessKingBishopKing where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessKingBishopKingTests where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessKingPawnKing where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessKingPawnKingTests where
  srcDir := "Endgames"

@[default_target]
lean_lib ChessTraps where
  srcDir := "Traps"

@[default_target]
lean_lib ChessTrapsTests where
  srcDir := "Traps"
  precompileImports := true

/-- Native executable for the exhaustive KRK selector comparison. -/
lean_exe compareKRK where
  root := `CompareKRK
  srcDir := "scripts"

/-- Query forced promotion on the seventh rank. -/
lean_exe promotionTable where
  root := `PromotionTable
  srcDir := "scripts"

/-- Independently replay and verify opening and fragment mate forks. -/
lean_exe checkTrapFork where
  root := `CheckTrapFork
  srcDir := "scripts"

/-- Verify a nominated sacrifice continuation against every legal defense. -/
lean_exe checkSacrifice where
  root := `CheckSacrifice
  srcDir := "scripts"

/-- Enumerate reference labels for differential testing of the Rust advisor. -/
lean_exe profileDecision where
  root := `ProfileDecision
  srcDir := "scripts"
