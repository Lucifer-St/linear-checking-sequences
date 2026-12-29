"""Rebuild the local eight-bit code in a clean directory and check each module offline."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MODULES = ("Eight", "EightAudit")
AUDIT_COUNT = 10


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

    with tempfile.TemporaryDirectory(prefix=".code-", dir=HERE) as work:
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
            if name == "EightAudit":
                if f"Audited {AUDIT_COUNT} declarations" not in output:
                    raise SystemExit("Missing axiom audit confirmation")
                for theorem in ("read_ordinary", "read_special", "unique_pair", "separated", "count_words"):
                    if not any(line.startswith(f"Eight.{theorem} uses ") for line in output):
                        raise SystemExit(f"Missing audit of Eight.{theorem}")
        for name in MODULES:
            if f"replaying {name}" not in run(checker, "-v", name):
                raise SystemExit(f"Missing replay confirmation for {name}")
    note(f"OK: {len(MODULES)} modules rebuilt and replayed, {AUDIT_COUNT} declarations audited.")
    note("896 ordinary windows, 118 distinct words, minimum weight 2.")
    note("Every ordinary word fixes the phase and label and excludes all 720 special windows.")
    note("Scope limited to the local code with twelve inserted zeros at special boundaries.")
    if args.record:
        text = "\n".join(log) + "\n"
        if any(path in text for path in (str(HERE), str(lean), root, work)):
            raise SystemExit("Unexpected local path in verification output")
        (HERE / "replay.log").write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()
