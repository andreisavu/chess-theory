"""Check Lean module size and direct project imports without compiling."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = Path("ChessTheory")
UMBRELLA = Path("ChessTheory.lean")
TESTS = Path("ChessTheoryTests.lean")
MAX_LINES = 300
MAX_LOCAL_IMPORTS = 8


def main():
    os.chdir(ROOT)
    problems = []
    for source in [UMBRELLA, TESTS, *sorted(LIBRARY.rglob("*.lean"))]:
        lines = len(source.read_text(encoding="utf-8").splitlines())
        if lines > MAX_LINES:
            problems.append(
                f"{source}: {lines} lines (limit {MAX_LINES}); "
                "split by responsibility and keep related definitions and lemmas together."
            )
        result = subprocess.run(
            ["lean", "--src-deps", str(source)],
            env={**os.environ, "LEAN_SRC_PATH": str(ROOT)},
            capture_output=True,
            text=True,
        )
        if result.returncode:
            problems.append(f"{source}: could not read imports:\n{result.stderr.strip()}")
            continue
        imports = {
            path.relative_to(ROOT)
            for line in result.stdout.splitlines()
            if (path := Path(line).resolve()).is_relative_to(ROOT)
        }
        if source.is_relative_to(LIBRARY):
            if len(imports) > MAX_LOCAL_IMPORTS:
                problems.append(
                    f"{source}: {len(imports)} direct project imports "
                    f"(limit {MAX_LOCAL_IMPORTS}); narrow the module's responsibility."
                )
            forbidden = {dep for dep in imports if not dep.is_relative_to(LIBRARY)}
            fix = "import the specific library modules you use"
        elif source == UMBRELLA:
            forbidden = {dep for dep in imports if not dep.is_relative_to(LIBRARY)}
            fix = "re-export modules under ChessTheory/ only"
        else:
            forbidden = imports - {UMBRELLA}
            fix = "test the library through import ChessTheory"
        for dep in sorted(forbidden):
            problems.append(f"{source}: forbidden import of {dep}; {fix}.")
    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    print("Lean module structure checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
