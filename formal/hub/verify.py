"""Rebuild the sparse checking proof in a fresh directory, audit, and replay."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
WALK = (
    "AffineEnergy", "NamedRigidity", "OpenWalk", "WalkRigidity",
    "ZeroReplay", "LayerReplay", "CodeRead", "BitSchedule",
)
HUB = ("BlindHub", "HubMarkers", "HubSegments", "HubRuns", "HubIdentify", "HubAudit")
AUDIT_COUNT = 30
REQUIRED = ("blind_recovery", "Headers.markers", "Scheme.ordinary_target", "Scheme.identify")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    parser.add_argument("--record", action="store_true", help="save a successful replay.log")
    args = parser.parse_args()
    compiler = shutil.which(args.lean)
    if compiler is None:
        parser.error("Lean not found. Supply --lean /path/to/bin/lean")
    lean = Path(compiler).absolute()
    log = []

    def note(line):
        print(line, flush=True)
        log.append(line)

    def run(*cmd, cwd=HERE):
        result = subprocess.run(
            cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8",
        )
        if result.stdout:
            note(result.stdout.rstrip())
        result.check_returncode()
        return result.stdout.splitlines()

    with tempfile.TemporaryDirectory(prefix=".hub-", dir=HERE) as work:
        env = dict(os.environ, LEAN_PATH=work)
        if not any("version 4.36.0," in line for line in run(lean, "--version")):
            raise SystemExit("Expected Lean 4.36.0")
        root = subprocess.check_output(
            [lean, "--print-prefix"], cwd=HERE, env=env, encoding="utf-8"
        ).strip()
        checker = Path(root) / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
        note(f"verify.py  sha256={digest(Path(__file__))}")
        for name in WALK + HUB:
            source = (HERE / "walk" if name in WALK else HERE) / f"{name}.lean"
            note(f"Building {source.relative_to(HERE).as_posix()}  sha256={digest(source)}")
            output = run(lean, "-j1", "-DwarningAsError=true", "-o",
                         Path(work) / f"{name}.olean", source.name, cwd=source.parent)
            if name == "HubAudit":
                if f"Audited {AUDIT_COUNT} declarations" not in output:
                    raise SystemExit("Missing axiom audit confirmation")
                for decl in REQUIRED:
                    if not any(s.startswith(f"OpenWalk.Sparse.{decl} uses ") for s in output):
                        raise SystemExit(f"Missing audit of {decl}")
        for name in WALK + HUB:
            if f"replaying {name}" not in run(checker, "-v", name):
                raise SystemExit(f"Missing replay confirmation for {name}")
    note(f"OK: {len(WALK + HUB)} modules rebuilt and replayed, {AUDIT_COUNT} declarations audited.")
    note("OpenWalk.Sparse.blind_recovery: arbitrary first target, named basic endpoint.")
    note("OpenWalk.Sparse.Headers.markers: both markers from literal block headers and tails.")
    note("OpenWalk.Sparse.Scheme.identify: conditional rooted isomorphism from one transcript.")
    if args.record:
        text = "\n".join(log) + "\n"
        if any(path in text for path in (str(HERE), str(lean), root)):
            raise SystemExit("Unexpected local path in verification output")
        (HERE / "replay.log").write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()
