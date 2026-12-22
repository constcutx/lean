#!/usr/bin/env python3.10
"""rerun_failed.py - recompile given .lean files (default: current FAILs) and dump FULL output to rerun_failed.log"""
import os, shutil, subprocess, sys, time

ATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')  # ath/
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from compile_all import LEAN_TEST, LEAN, LAKE, get_env

files = sys.argv[1:] or ['witness_p7.lean', 'witness_hminus2.lean']
env = get_env()
log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rerun_failed.log'), 'w')
for f in files:
    dst = os.path.join(LEAN_TEST, f)
    shutil.copy2(os.path.join(ATH, 'lean', f), dst)
    t0 = time.time()
    try:
        r = subprocess.run([LEAN, '-o', f[:-5] + '.olean', f], cwd=LEAN_TEST,
                           env=env, capture_output=True, text=True, timeout=420)
        dt = time.time() - t0
        print('=' * 30, f, 'rc=', r.returncode, '%.0fs' % dt, flush=True, file=log)
        print('--- stdout ---', file=log)
        print((r.stdout or '')[:6000], file=log)
        print('--- stderr ---', file=log)
        print((r.stderr or '')[:6000], file=log)
    except subprocess.TimeoutExpired:
        print('=' * 30, f, 'TIMEOUT 420s', file=log)
    log.flush()
log.close()
print('done, see rerun_failed.log')
