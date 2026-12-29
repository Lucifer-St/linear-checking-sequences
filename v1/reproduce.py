"""Offline independent replays. Run from an extracted reproduction bundle."""
from pathlib import Path
import argparse, subprocess, sys
root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
parser.add_argument("--part", choices=("all","python","formal"), default="all")
opts = parser.parse_args()
def run(work, *args):
    print("\n==", work, *args[:2], "==", flush=True)
    subprocess.run([sys.executable, "-B", *args], cwd=root/work, check=True)
if opts.part != "formal":
    run("checks", "-m", "unittest", "-v", "core.test_affine")
    for task in ("tiny","compact","short","eight","forest"):
        run("checks", task+".py")
if opts.part != "python":
    for task in ("grid","walk","carry","code"):
        run("formal/"+task,"verify.py","--lean",opts.lean)
print("All requested checks passed.", flush=True)
