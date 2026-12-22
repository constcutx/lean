#!/usr/bin/env python3.10
"""compile_all.py - compile every ath/lean/*.lean via the lean_test scratch project.

Mechanics (discovered 2026-09-07):
  * plain \`lean file.lean\` NEVER writes .olean (rc only). To get an .olean you
    must pass \`-o out.olean\`.
  * \`import t1\` from another file resolves t1.olean only through LEAN_PATH.
    \`lake env\` sets LEAN_PATH to package/.lake build dirs + sysroot (cwd is NOT
    included), so an .olean sitting next to the source in lean_test/ is invisible.
    => we run the \`lean\` binary directly with the environment produced by
       \`lake env /usr/bin/env\`, but with LEAN_TEST prepended to LEAN_PATH.
  * This yields per-file .olean (next to the source copy) -> cross-file imports
    between our ad-hoc files become possible without touching lakefile/.lake.

For every ath/lean/*.lean (excluding lakefile.lean):
  1. copy into LEAN_TEST/<name>.lean
  2. compile: lean -o <name>.olean <name>.lean   (env from lake env + LEAN_TEST on LEAN_PATH)
  3. print "<name>: OK|FAIL rc=<rc> <sec>s" (timeout 300 s per file)
"""
import os, shutil, subprocess, sys, time

LEAN_TEST = '/Users/constcut/lean_test'
LEAN      = '/Users/constcut/.elan/bin/lean'
LAKE      = '/Users/constcut/.elan/bin/lake'
ATH_DIR   = os.path.dirname(os.path.abspath(__file__))
TIMEOUT   = int(os.environ.get("COMPILE_TIMEOUT", "300"))
SKIP      = {'lakefile.lean'}
# Optional whitelist filter: COMPILE_ONLY="a.lean,b.lean" limits the run to
# these files (default: every ath/lean/*.lean).  Lets the caller phase the
# compile: base files first, then import-files after their dependencies got
# their .olean (import order matters: compile_one.get_env()/LEAN_PATH is the
# same machinery compile_one.py --olean uses).
ONLY = {s.strip() for s in os.environ.get('COMPILE_ONLY', '').split(',') if s.strip()}

def get_env():
    out = subprocess.run([LAKE, 'env', '/usr/bin/env'], cwd=LEAN_TEST,
                         capture_output=True, text=True, timeout=120)
    if out.returncode != 0:
        raise RuntimeError('lake env failed: ' + out.stderr[:400])
    envd = {}
    for line in out.stdout.splitlines():
        k, _, v = line.partition('=')
        if k:
            envd[k] = v
    # make .olean files next to the sources importable
    envd['LEAN_PATH'] = LEAN_TEST + ':' + envd.get('LEAN_PATH', '')
    return envd

def main():
    files = sorted(f for f in os.listdir(ATH_DIR)
                   if f.endswith('.lean') and f not in SKIP and (not ONLY or f in ONLY))
    if not files:
        print('no .lean files found in', ATH_DIR)
        return 1
    print('compiling %d files from %s' % (len(files), ATH_DIR), flush=True)
    env = get_env()
    results = []
    for f in files:
        dst = os.path.join(LEAN_TEST, f)
        shutil.copy2(os.path.join(ATH_DIR, f), dst)
        olean = os.path.join(LEAN_TEST, f[:-5] + '.olean')
        if os.path.exists(olean):
            try:
                os.remove(olean)
            except OSError:
                pass
        t0 = time.time()
        try:
            r = subprocess.run([LEAN, '-o', f[:-5] + '.olean', f],
                               cwd=LEAN_TEST, env=env,
                               capture_output=True, text=True, timeout=TIMEOUT)
            dt = time.time() - t0
            ok = (r.returncode == 0)
            results.append({'file': f, 'status': 'OK' if ok else 'FAIL',
                            'rc': r.returncode, 'sec': round(dt, 1)})
            print('%s: %s rc=%s %.0fs' % (f, 'OK' if ok else 'FAIL', r.returncode, dt), flush=True)
            if not ok:
                tail = (r.stderr or '').strip().splitlines()
                for line in tail[-6:]:
                    print('   | ' + line[:300], flush=True)
        except subprocess.TimeoutExpired:
            dt = time.time() - t0
            results.append({'file': f, 'status': 'TIMEOUT', 'rc': None, 'sec': round(dt, 1)})
            print('%s: TIMEOUT after %.0fs' % (f, dt), flush=True)
    print('SUMMARY:', flush=True)
    for row in results:
        print('  %s %s rc=%s %.0fs' % (row['status'], row['file'], row['rc'], row['sec']), flush=True)
    import json
    # merge with the existing compile_results.json (keyed by file name) so that
    # phased runs (COMPILE_ONLY subsets) accumulate instead of overwriting
    path = os.path.join(ATH_DIR, 'compile_results.json')
    merged = {}
    if os.path.exists(path):
        try:
            with open(path) as fh:
                for row in json.load(fh):
                    if isinstance(row, dict) and 'file' in row:
                        merged[row['file']] = row
        except Exception:
            pass
    for row in results:
        merged[row['file']] = row
    with open(path, 'w') as fh:
        json.dump([merged[k] for k in sorted(merged)], fh, indent=1)
    return 0

if __name__ == '__main__':
    sys.exit(main())
