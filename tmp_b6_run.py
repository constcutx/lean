#!/usr/bin/env python3
"""tmp_b6_run.py — compile one lean file with FULL output (for probing)."""
import os
import subprocess
import sys

ROOT = '/home/cc/src/wmw/ath/lean'
TC = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin'
os.environ['LEAN_TEST'] = ROOT
os.environ['LEAN_BIN'] = os.path.join(TC, 'lean')
os.environ['LAKE_BIN'] = os.path.join(TC, 'lake')
sys.path.insert(0, ROOT)
import compile_one  # noqa: E402


def main():
    name = sys.argv[1]
    name = name[:-5] if name.endswith('.lean') else name
    env = compile_one.get_env()
    cmd = [os.environ['LEAN_BIN'], '-o', name + '.olean', name + '.lean']
    r = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=1800)
    print('=== rc =', r.returncode)
    out = (r.stdout or '') + (r.stderr or '')
    print(out)
    return 0 if r.returncode == 0 else r.returncode


if __name__ == '__main__':
    sys.exit(main())
