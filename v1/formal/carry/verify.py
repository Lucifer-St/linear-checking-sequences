"""Rebuild the carry rigidity theorem in a clean directory and check each module offline."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODULES = ("CarryEnergy", "CarryRigidity", "CarryAudit")
AUDIT_COUNT = 18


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

    with tempfile.TemporaryDirectory(prefix=".carry-", dir=HERE) as work:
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
            if name == "CarryAudit":
                if f"Audited {AUDIT_COUNT} declarations" not in output:
                    raise SystemExit("Missing axiom audit confirmation")
                for theorem in ("decompose", "decompose_two", "energy_eq", "recover_carry", "named_rigidity"):
                    if not any(line.startswith(f"Carry.{theorem} uses ") for line in output):
                        raise SystemExit(f"Missing audit of Carry.{theorem}")
        for name in MODULES:
            if f"replaying {name}" not in run(checker, "-v", name):
                raise SystemExit(f"Missing replay confirmation for {name}")
    note(f"OK: {len(MODULES)} modules rebuilt and replayed, {AUDIT_COUNT} declarations audited.")
    note("Main result: Carry.named_rigidity determines the named permutation.")
    note("The two readings independently preserve the carry, with k,U,V at second-family targets.")
    note("Multipliers: 1 or 2. Each alpha cycle has a 2, or alpha has a single orbit.")
    note("Examples: all twos, a single two, all ones, and ambiguity if U,V are omitted.")
    note("Scope: integer certificate only. Excludes grid existence, coding and machine recovery.")
    if args.record:
        text = "\n".join(log) + "\n"
        if any(path in text for path in (str(HERE), str(lean), root, work)):
            raise SystemExit("Unexpected local path in verification output")
        (HERE / "replay.log").write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()
