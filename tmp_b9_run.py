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

sys.path.insert(0, '/home/cc/src/wmw/ath/lean')
import compile_one as co

name = sys.argv[1] if len(sys.argv) > 1 else 'berndt_pilot9.lean'
mode = sys.argv[2] if len(sys.argv) > 2 else 'check'
envd = co.get_env()
if mode == 'olean':
    cmd = [co.LEAN, '-o', name.replace('.lean', '.olean'), name]
else:
    cmd = [co.LAKE, 'env', 'lean', name]
r = subprocess.run(cmd, cwd='/home/cc/src/wmw/ath/lean', env=envd,
                   capture_output=True, text=True, timeout=1800)
print('RC =', r.returncode)
print('=== STDOUT ===')
print(r.stdout)
print('=== STDERR ===')
print(r.stderr)
