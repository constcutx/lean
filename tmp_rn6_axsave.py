#!/usr/bin/env python3
"""tmp_rn6_axsave.py — сохранить полный вывод #print axioms (tmp_ax_gap6.lean)."""
import os
import sys
import subprocess

os.environ['LEAN_TEST'] = '/home/cc/src/wmw/ath/lean'
_tc_root = '/home/cc/.elan/toolchains'
_tc_bin = None
for _name in ('lean-4.34.0-rc2', 'leanprover--lean4---v4.34.0-rc2'):
    _cand = os.path.join(_tc_root, _name, 'bin')
    if os.path.exists(os.path.join(_cand, 'lean')):
        _tc_bin = _cand
        break
os.environ['LEAN_BIN'] = os.path.join(_tc_bin, 'lean')
os.environ['LAKE_BIN'] = os.path.join(_tc_bin, 'lake')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compile_one  # noqa: E402

env = compile_one.get_env()
r = subprocess.run([compile_one.LAKE, 'env', 'lean', 'tmp_ax_gap6.lean'],
                   cwd=compile_one.LEAN_TEST, env=env,
                   capture_output=True, text=True, timeout=900)
out = (r.stdout or '') + (r.stderr or '')
with open('tmp_ax_gap6_out.txt', 'w') as f:
    f.write(out)
print('rc =', r.returncode, '| lines =', len(out.splitlines()))
