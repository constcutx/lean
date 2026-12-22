#!/usr/bin/env python3
"""eb8_run.py — compile ONE ath/lean file and print the FULL lean output.

m2_compile/compile_one truncate the error tail to the last 8 lines; for
iterating on eb8_attack.lean we need the complete list of errors.

Usage: python3 eb8_run.py [file.lean] [--olean]
"""
import os
import subprocess
import sys

os.environ.setdefault('LEAN_TEST', '/home/cc/src/wmw/ath/lean')
_tc_root = '/home/cc/.elan/toolchains'
_tc_bin = None
for _name in ('lean-4.34.0-rc2', 'leanprover--lean4---v4.34.0-rc2'):
    _cand = os.path.join(_tc_root, _name, 'bin')
    if os.path.exists(os.path.join(_cand, 'lean')):
        _tc_bin = _cand
        break
if _tc_bin is None:
    _tc_bin = os.path.join(_tc_root, 'leanprover--lean4---v4.34.0-rc2', 'bin')
os.environ['LEAN_BIN'] = os.path.join(_tc_bin, 'lean')
os.environ['LAKE_BIN'] = os.path.join(_tc_bin, 'lake')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compile_one  # noqa: E402

ATH = os.path.dirname(os.path.abspath(__file__))


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    olean = '--olean' in sys.argv
    name = args[0] if args else 'eb8_attack.lean'
    name = name[:-5] if name.endswith('.lean') else name
    env = compile_one.get_env()
    cmd = [compile_one.LEAN]
    if olean:
        cmd += ['-o', name + '.olean']
    cmd += [name + '.lean']
    r = subprocess.run(cmd, cwd=ATH, env=env, capture_output=True, text=True)
    out = (r.stdout or '') + (r.stderr or '')
    print('RC =', r.returncode)
    print(out)
    n_err = out.count(': error:')
    print('== errors:', n_err)
    return 0 if r.returncode == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
