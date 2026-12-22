#!/usr/bin/env python3
"""lps2_run.py — запуск lean на одном файле с ПОЛНЫМ выводом (для отладки LPS-2)."""
import subprocess
import sys
import os

LEAN_TEST = '/home/cc/src/wmw/ath/lean'
_tc_root = '/home/cc/.elan/toolchains'
_tc_bin = None
for _name in ('lean-4.34.0-rc2', 'leanprover--lean4---v4.34.0-rc2'):
    _cand = os.path.join(_tc_root, _name, 'bin')
    if os.path.exists(os.path.join(_cand, 'lean')):
        _tc_bin = _cand
        break

os.environ['LEAN_TEST'] = LEAN_TEST
os.environ['LEAN_BIN'] = os.path.join(_tc_bin, 'lean')
os.environ['LAKE_BIN'] = os.path.join(_tc_bin, 'lake')
sys.path.insert(0, LEAN_TEST)
import compile_one  # noqa: E402

name = sys.argv[1] if len(sys.argv) > 1 else 'lps2.lean'
env = compile_one.get_env()
r = subprocess.run([os.path.join(_tc_bin, 'lean'), name], cwd=LEAN_TEST, env=env,
                   capture_output=True, text=True, timeout=1200)
print('rc =', r.returncode)
print('--- stdout ---')
print(r.stdout)
print('--- stderr ---')
print(r.stderr)
