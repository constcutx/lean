#!/usr/bin/env python3.10
"""cc_full.py - compile a single lean file in the lean_test sandbox and print
FULL stderr/stdout (no truncation, unlike compile_one.py which shows last 8
lines). Usage: python3.10 ath/lean/cc_full.py <stem.lean>"""
import os
import shutil
import subprocess
import sys

LEAN_TEST = os.environ.get('LEAN_TEST', '/Users/constcut/lean_test')
LEAN = os.environ.get('LEAN_BIN', '/Users/constcut/.elan/bin/lean')
LAKE = os.environ.get('LAKE_BIN', '/Users/constcut/.elan/bin/lake')
ATH_DIR = os.path.dirname(os.path.abspath(__file__))


def get_env():
    out = subprocess.run([LAKE, 'env', '/usr/bin/env'], cwd=LEAN_TEST,
                         capture_output=True, text=True, timeout=120)
    if out.returncode != 0:
        raise RuntimeError('lake env failed rc=%s: %s' % (out.returncode,
                                                          (out.stderr or '')[-300:]))
    envd = {}
    for line in out.stdout.splitlines():
        k, _, v = line.partition('=')
        if k:
            envd[k] = v
    envd['LEAN_PATH'] = LEAN_TEST + ':' + envd.get('LEAN_PATH', '')
    return envd


def main():
    stem = sys.argv[1]
    if stem.endswith('.lean'):
        stem = stem[:-5]
    src = os.path.join(ATH_DIR, stem + '.lean')
    dst = os.path.join(LEAN_TEST, stem + '.lean')
    shutil.copy2(src, dst)
    envd = get_env()
    r = subprocess.run([LAKE, 'env', 'lean', stem + '.lean'], cwd=LEAN_TEST,
                       env=envd, capture_output=True, text=True, timeout=500)
    print('rc=%s' % r.returncode, flush=True)
    print((r.stderr or '') + (r.stdout or ''), flush=True)


if __name__ == '__main__':
    main()
