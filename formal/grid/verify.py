"""Rebuild the grid theorem in a clean directory and check each module offline."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODULES = (
    "AffineEnergy", "NamedRigidity", "GridSplice", "GridWindows", "GridWords",
    "GridStitch", "GridMatrices", "GridPalette", "GridTheorem", "GridRename",
    "GridAudit",
)
AUDIT_COUNT = 77


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--record", action="store_true", help="save a successful replay.log")
    args = parser.parse_args()
    compiler = shutil.which(args.lean)
    if compiler is None:
        raise SystemExit("Could not find Lean. Supply --lean /path/to/bin/lean")
    lean = Path(compiler).absolute()
    log = []

    def note(line):
        print(line, flush=True)
        log.append(line)

    def run(*cmd):
        result = subprocess.run(
            cmd, cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        if result.stdout:
            note(result.stdout.rstrip())
        result.check_returncode()
        return result.stdout.splitlines()

    with tempfile.TemporaryDirectory(prefix=".grid-", dir=HERE) as work:
        env = dict(os.environ, LEAN_PATH=work)
        if not any("version 4.36.0," in line for line in run(lean, "--version")):
            raise SystemExit("Expected Lean 4.36.0")
        root = subprocess.check_output(
            [lean, "--print-prefix"], cwd=HERE, env=env, encoding="utf-8"
        ).strip()
        checker = Path(root) / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        note(f"verify.py  sha256={digest(Path(__file__))}")
        for name in MODULES:
            source = HERE / f"{name}.lean"
            note(f"Building {source.name}  sha256={digest(source)}")
            output = run(lean, "-j1", "-DwarningAsError=true", "-o",
                         Path(work) / f"{name}.olean", source.name)
            if name == "GridAudit":
                if f"Audited {AUDIT_COUNT} declarations" not in output:
                    raise SystemExit("Missing axiom audit confirmation")
                if not any(line.startswith("AffineGrid.prescribed_grid uses ") for line in output):
                    raise SystemExit("Missing audit of the main theorem")
        for name in MODULES:
            if f"replaying {name}" not in run(checker, "-v", name):
                raise SystemExit(f"Missing replay confirmation for {name}")
    note(f"OK: {len(MODULES)} modules rebuilt and replayed, {AUDIT_COUNT} declarations audited.")
    note("Main result: AffineGrid.prescribed_grid for all odd m and all prescribed m^2-cycles.")
    note("Scope: two directed readings, at most 4100 colors, windows of length 1+k for m <= 2^k.")
    if args.record:
        (HERE / "replay.log").write_bytes(("\n".join(log) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
