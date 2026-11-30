import Init

/-! Check file size and direct project imports without compiling the library. -/

private def umbrella := "ChessTheory.lean"
private def tests := "ChessTheoryTests.lean"
private def maxLines := 300
private def maxImports := 8

private def checkFile (root : System.FilePath) (source : String) (expected : List String) : IO Bool := do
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
    env := #[("LEAN_SRC_PATH", some root.toString)]
  }
  if deps.exitCode != 0 then
    IO.eprintln s!"{source}: could not read imports:\n{deps.stderr}"
    return false
  let prefixPath := root.toString ++ "/"
  let imports := ((deps.stdout.splitOn "\n").filterMap fun line =>
    if line.startsWith prefixPath then some (String.ofList (line.toList.drop prefixPath.length))
    else none).eraseDups
  if source.startsWith "ChessTheory/" && imports.length > maxImports then
    IO.eprintln s!"{source}: {imports.length} direct project imports (limit {maxImports}); narrow the module's responsibility."
    passed := false
  for dep in imports do
    let allowed :=
      if source == tests then dep.startsWith "ChessTheoryTests/"
      else if source.startsWith "ChessTheoryTests/" then dep == umbrella
      else dep.startsWith "ChessTheory/"
    if !allowed then
      let fix := if source == tests then "import test modules under ChessTheoryTests/ only"
        else if source.startsWith "ChessTheoryTests/" then "test the library through import ChessTheory"
        else if source == umbrella then "re-export modules under ChessTheory/ only"
        else "import the specific library modules you use"
      IO.eprintln s!"{source}: forbidden import of {dep}; {fix}."
      passed := false
  for modulePath in expected do
    if !imports.contains modulePath then
      IO.eprintln s!"{source}: missing import for {modulePath}; add it to the test entry point."
      passed := false
  return passed

/-- Run the structure checks from the project root. -/
def main : IO UInt32 := do
  let root ← IO.currentDir
  let library ← System.FilePath.walkDir "ChessTheory"
  let testModules ← System.FilePath.walkDir "ChessTheoryTests"
  let leanFiles := fun (paths : Array System.FilePath) =>
    paths.toList.filterMap fun path =>
      if path.extension == some "lean" then some path.toString else none
  let testFiles := leanFiles testModules
  let mut passed := true
  for file in [umbrella, tests] ++ leanFiles library ++ testFiles do
    let expected := if file == tests then testFiles else []
    passed := (← checkFile root file expected) && passed
  if passed then
    IO.println "Lean module structure checks passed."
    return 0
  return 1
