"""Rebuild and replay the open-walk proof with the bundled libraries of Lean 4.36.0."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
BUILD = HERE / ".build"
MODULES = (
    "AffineEnergy", "NamedRigidity", "OpenWalk", "WalkRigidity",
    "ZeroReplay", "LayerReplay", "SharpTail", "CodeRead", "BitSchedule", "WalkAudit",
)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable or command")
    parser.add_argument("--record", action="store_true", help="write replay.log on success")
    args = parser.parse_args()
    command = shutil.which(args.lean)
    if command is None:
        parser.error("Lean not found. Supply --lean PATH or add Lean 4.36.0 to PATH.")
    lean = Path(command).absolute()
    env = dict(os.environ, LEAN_PATH=str(BUILD))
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

    version = run(lean, "--version")
    if not any("version 4.36.0," in line for line in version):
        raise SystemExit("Expected Lean 4.36.0")
    prefix = subprocess.check_output(
        [lean, "--print-prefix"], cwd=HERE, env=env, encoding="utf-8",
    ).strip()
    checker = Path(prefix) / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    BUILD.mkdir(exist_ok=True)
    note(f"verify.py  sha256={sha256(Path(__file__))}")
    for name in MODULES:
        source = HERE / f"{name}.lean"
        note(f"Building {source.name}  sha256={sha256(source)}")
        lines = run(lean, "-j1", "-DwarningAsError=true", "-o", BUILD / f"{name}.olean", source.name)
        if name == "WalkAudit" and "Audited 22 affine and 40 walk declarations" not in lines:
            raise SystemExit("Missing axiom audit confirmation")
    for name in MODULES:
        lines = run(checker, "-v", name)
        if f"replaying {name}" not in lines:
            raise SystemExit(f"Missing replay confirmation for {name}")
    note("OK: rebuilt, audited and replayed " + " + ".join(MODULES))
    note("Scope: finite endpoint recovery, conjugacy, named rigidity, zero lock and replay.")
    note("Sharpness: one fewer endpoint can fail for every positive window length.")
    note("Layout.identify derives the local records and rooted isomorphism from matching bits.")
    note("Reference assumptions include the affine system, counter, code layout and schedule.")
    if args.record:
        text = "\n".join(log) + "\n"
        if str(HERE) in text or str(lean) in text or prefix in text:
            raise SystemExit("Unexpected local path in verification output")
        (HERE / "replay.log").write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
