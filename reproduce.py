"""Offline supplementary checks. Run with Python 3.10+ and optional Lean 4.36.0."""
from pathlib import Path
import argparse, json, subprocess, sys, os
base=Path(__file__).resolve().parent
def run(file,*args):
    cmd=[sys.executable,'-B',str(base/file),*args]
    r=subprocess.run(cmd,stdout=subprocess.PIPE,encoding='utf-8',env=dict(os.environ,PYTHONUTF8='1'),check=True)
    return r.stdout

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',help='path to the Lean 4.36.0 executable to rebuild and replay all proof modules')
    args=p.parse_args()
    print(run('tests/path_check.py').strip(),flush=True)
    print(run('tests/pairings.py').strip(),flush=True)
    print(run('tests/sparse/no_marker.py').strip(),flush=True)
    print('Rebuilding the six finite records and decoding from k, input and response.',flush=True)
    got=json.loads(run('tests/sparse/run.py'))
    expected=json.loads((base/'tests/sparse/results.json').read_text(encoding='utf8'))
    if got!=expected:
        raise SystemExit('Sparse example differs from results.json')
    print('OK: all finite examples, record hashes and negative controls agree.',flush=True)
    if args.lean:
        for name in ['grid','matching','hub']:
            print('Replaying',name,flush=True)
            record=run('formal/'+name+'/verify.py','--lean',args.lean)
            before=(base/'formal'/name/'replay.log').read_text(encoding='utf8')
            for line in before.splitlines():
                if ('sha256=' in line or line.startswith('OK:')) and line not in record.splitlines():
                    raise SystemExit('Different source or coverage: '+line)
            print('\n'.join(line for line in record.splitlines() if line.startswith('OK:')),flush=True)
    else:
        print('Lean replay skipped. Supply --lean /path/to/lean for all three formal checks.')
if __name__=='__main__':
    main()
