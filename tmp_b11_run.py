#!/usr/bin/env python3
"""tmp_b11_run.py — полный вывод компилятора berndt_pilot11.lean (без фильтра)."""
import os
import sys
import subprocess

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ['LEAN_TEST'] = '/home/cc/src/wmw/ath/lean'
_tc = '/home/cc/.elan/toolchains'
for _n in ('lean-4.34.0-rc2', 'leanprover--lean4---v4.34.0-rc2'):
    _cand = os.path.join(_tc, _n, 'bin')
    if os.path.exists(os.path.join(_cand, 'lean')):
        os.environ['LEAN_BIN'] = os.path.join(_cand, 'lean')
        os.environ['LAKE_BIN'] = os.path.join(_cand, 'lake')
        break
import compile_one  # noqa: E402

name = sys.argv[1] if len(sys.argv) > 1 else 'berndt_pilot11.lean'
env = compile_one.get_env()
r = subprocess.run([compile_one.LEAN, name], cwd=os.path.dirname(os.path.abspath(__file__)),
                   env=env, capture_output=True, text=True, timeout=1800)
print('rc =', r.returncode)
out = (r.stdout or '') + (r.stderr or '')
print('--- FULL OUTPUT (%d chars) ---' % len(out))
print(out)
