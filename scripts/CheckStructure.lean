import Init

/-! Check file size and direct project imports without compiling the library. -/

private def maxLines := 300
private def maxImports := 8

private def checkFile (root : System.FilePath) (source : String) (allowed : String → Bool)
    (expected : List String := []) (limitImports := false) : IO Bool := do
  let mut passed := true
  let contents ← IO.FS.readFile (root / source)
  let lines := (contents.splitOn "\n").length - (if contents.endsWith "\n" || contents.isEmpty then 1 else 0)
  if lines > maxLines then
    IO.eprintln s!"{source}: {lines} lines (limit {maxLines}); split by responsibility."
    passed := false
  let deps ← IO.Process.output {
    cmd := "lean"
    args := #["--src-deps", source]
    cwd := some root
    env := #[("LEAN_SRC_PATH", some (System.SearchPath.toString [root, root / "Endgames", root / "Traps"]))]
  }
  if deps.exitCode != 0 then
    IO.eprintln s!"{source}: could not read imports:\n{deps.stderr}"
    return false
  let prefixPath := root.toString ++ "/"
  let imports := ((deps.stdout.splitOn "\n").filterMap fun line =>
    if line.startsWith prefixPath then some ((((line.drop prefixPath.length).dropPrefix "Endgames/").dropPrefix "Traps/").toString)
    else none).eraseDups
  if limitImports && imports.length > maxImports then
    IO.eprintln s!"{source}: {imports.length} direct project imports (limit {maxImports}); narrow the module's responsibility."
    passed := false
  for dep in imports do
    if !allowed dep then
      IO.eprintln s!"{source}: forbidden import of {dep}"
      passed := false
  for modulePath in expected do
    if !imports.contains ((modulePath.dropPrefix "Endgames/").dropPrefix "Traps/").toString then
      IO.eprintln s!"{source}: missing import for {modulePath}; add it to the entry point."
      passed := false
  return passed

private def leanFiles (dir : String) : IO (List String) := do
  let paths ← System.FilePath.walkDir dir
  return paths.toList.filterMap fun path =>
    if path.extension == some "lean" then some path.toString else none

private def checkLibrary (root : System.FilePath) (name : String)
    (dependencies : List String) (dir := "") : IO Bool := do
  let testName := name ++ "Tests"
  let libraries := name :: dependencies
  let modules ← leanFiles (dir ++ name)
  let mut passed ← checkFile root (dir ++ name ++ ".lean") (·.startsWith (name ++ "/")) modules
  for file in modules do
    let allowed := fun dep => libraries.any fun lib => dep.startsWith (lib ++ "/")
    passed := (← checkFile root file allowed (limitImports := true)) && passed
  let tests ← leanFiles (dir ++ testName)
  passed := (← checkFile root (dir ++ testName ++ ".lean") (·.startsWith (testName ++ "/")) tests) && passed
  for file in tests do
    let allowed := fun dep => libraries.any fun lib => dep == lib ++ ".lean"
    passed := (← checkFile root file allowed) && passed
  return passed

/-- Run the structure checks from the project root. -/
def main : IO UInt32 := do
  let root ← IO.currentDir
  let extensions := ["ChessNotation", "ChessTactics"]
  let mut passed ← checkLibrary root "Chess" []
  for name in extensions do
    passed := (← checkLibrary root name ["Chess"]) && passed
  passed := (← checkLibrary root "ChessTraps" ["Chess"] "Traps/") && passed
  let endings := ["ChessKingRookKing", "ChessKingKnightKing", "ChessKingBishopKing"]
  for name in endings do
    passed := (← checkLibrary root name ["Chess"] "Endgames/") && passed
  passed := (← checkLibrary root "ChessKingPawnKing" ["Chess", "ChessKingRookKing"] "Endgames/") && passed
  let suites := ("Chess" :: extensions ++ endings ++ ["ChessKingPawnKing", "ChessTraps"]).map (· ++ "Tests.lean")
  let driver ← checkFile root "ChessAllTests.lean" suites.contains suites
  if passed && driver then
    IO.println "Lean module structure checks passed."
    return 0
  return 1
