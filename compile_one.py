#!/usr/bin/env python3.10
"""compile_one.py - compile a SINGLE ath/lean/*.lean in the lean_test sandbox.

Purpose
-------
The lean_test scratch project (/Users/constcut/lean_test) is where .olean
artifacts for cross-file `import` live. This script compiles ONE ath/lean file
there, either:
  * ``--olean``        -> `lean -o <stem>.olean <stem>.lean`  (writes .olean,
                         required for other files to `import <Stem>`), or
  * default            -> `lake env lean <stem>.lean`         (check-only,
                         exactly what `lake env lean` does; NO .olean).

Mechanics (discovered 2026-09-07, see ath/lean/COMPILE_STATUS.md):
  * plain `lean f.lean` NEVER writes .olean; `-o f.olean` is required.
  * `import` resolves .olean through LEAN_PATH only; `lake env` does NOT put the
    cwd (lean_test) on LEAN_PATH, so an .olean next to the source is invisible.
  * => run the `lean` binary with the environment produced by
       `lake env /usr/bin/env`, but with LEAN_TEST PREPENDED to LEAN_PATH.
  * Module of `conv_s3_real.lean` is `ConvS3Real` (snake_case -> CamelCase);
    declarations live in the file's declared namespace.

Usage
-----
  python3.10 ath/lean/compile_one.py <name.lean> [--olean] [--timeout N]

  <name.lean>  file in ath/lean/ (extension optional: `conv_s3_real` == `conv_s3_real.lean`)
  --olean      also write /Users/constcut/lean_test/<stem>.olean (default: off)
  --timeout N  per-compile timeout in seconds (default 500)

Exit codes: 0 ok, 1 lean error (rc != 0), 2 timeout, 3 infrastructure error.

Python API (for batch drivers):
  env = compile_one.get_env()
  res = compile_one.compile_file('conv_s3_real', env=env, olean=True, timeout=500)
"""
import os
import shutil
import subprocess
import sys
import time

LEAN_TEST = os.environ.get('LEAN_TEST', '/Users/constcut/lean_test')
LEAN      = os.environ.get('LEAN_BIN', '/Users/constcut/.elan/bin/lean')
LAKE      = os.environ.get('LAKE_BIN', '/Users/constcut/.elan/bin/lake')
ATH_DIR   = os.path.dirname(os.path.abspath(__file__))
DEFAULT_TIMEOUT = 500


def get_env():
    """Environment of the lean_test lake project: `lake env /usr/bin/env`,
    with LEAN_TEST prepended to LEAN_PATH so local .olean files resolve."""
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


def compile_file(name, env=None, olean=True, timeout=DEFAULT_TIMEOUT,
                 ath_dir=None, lean_test=None):
    """Compile one file: copy ath/lean/<name>.lean -> lean_test/, then compile.

    Returns dict: name, mode ('olean'|'lake-env'), rc (None on timeout/infra),
    ok (bool), timeout (bool), sec, tail (last error lines, list), src, dst,
    olean_path, olean_size (bytes or None), error (str or None)."""
    ath_dir = ath_dir or ATH_DIR
    lean_test = lean_test or LEAN_TEST
    name = name[:-5] if name.endswith('.lean') else name
    stem = os.path.basename(name)
    res = {'name': stem, 'mode': 'olean' if olean else 'lake-env',
           'rc': None, 'ok': False, 'timeout': False, 'sec': None,
           'tail': [], 'error': None, 'olean_size': None}
    src = os.path.join(ath_dir, stem + '.lean')
    dst = os.path.join(lean_test, stem + '.lean')
    olean_path = os.path.join(lean_test, stem + '.olean')
    res['src'] = src
    res['dst'] = dst
    res['olean_path'] = olean_path
    if not os.path.exists(src):
        res['error'] = 'source not found: %s' % src
        return res
    # if the sandbox IS the source dir (ath/lean used as its own lean_test),
    # there is nothing to copy
    if os.path.abspath(src) != os.path.abspath(dst):
        try:
            shutil.copy2(src, dst)
        except OSError as e:
            res['error'] = 'copy failed: %s' % e
            return res
    # drop a stale .olean first: a failed compile must not leave an old artifact
    if olean and os.path.exists(olean_path):
        try:
            os.remove(olean_path)
        except OSError:
            pass
    try:
        envd = env if env is not None else get_env()
    except RuntimeError as e:
        res['error'] = str(e)
        return res
    if olean:
        cmd = [LEAN, '-o', stem + '.olean', stem + '.lean']
    else:
        cmd = [LAKE, 'env', 'lean', stem + '.lean']
    t0 = time.time()
    try:
        r = subprocess.run(cmd, cwd=lean_test, env=envd,
                           capture_output=True, text=True, timeout=timeout)
        res['rc'] = r.returncode
        res['sec'] = round(time.time() - t0, 1)
        res['ok'] = (r.returncode == 0)
        err = (r.stderr or '') + (r.stdout or '')
        res['tail'] = [ln[:300] for ln in err.strip().splitlines()[-8:]]
    except subprocess.TimeoutExpired:
        res['sec'] = round(time.time() - t0, 1)
        res['timeout'] = True
        res['error'] = 'timed out after %ss' % timeout
    if olean and res['ok'] and os.path.exists(olean_path):
        try:
            res['olean_size'] = os.path.getsize(olean_path)
        except OSError:
            pass
    return res


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv or argv[0] in ('-h', '--help'):
        print(__doc__)
        return 0 if argv and argv[0] in ('-h', '--help') else 2
    olean, timeout = False, DEFAULT_TIMEOUT
    positional = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == '--olean':
            olean = True
        elif a == '--timeout':
            i += 1
            if i >= len(argv):
                print('compile_one: --timeout needs a value', file=sys.stderr)
                return 3
            timeout = int(argv[i])
        elif a.startswith('--timeout='):
            timeout = int(a.split('=', 1)[1])
        else:
            positional.append(a)
        i += 1
    if len(positional) != 1:
        print(__doc__)
        return 2
    t0 = time.time()
    res = compile_file(positional[0], olean=olean, timeout=timeout)
    status = ('OK' if res['ok'] else
              'TIMEOUT' if res['timeout'] else
              'FAIL' if res['rc'] is not None else 'ERROR')
    line = 'compile_one: %s mode=%s %s rc=%s sec=%s' % (
        res['name'], res['mode'], status,
        res['rc'] if res['rc'] is not None else '-', res['sec'])
    if res.get('olean_size'):
        line += ' olean=%d bytes' % res['olean_size']
    print(line, flush=True)
    if res['error']:
        print('  ERR| ' + res['error'], flush=True)
    if not res['ok']:
        for ln in res['tail']:
            print('  ERR| ' + ln, flush=True)
    print('compile_one: total %.1fs' % (time.time() - t0), flush=True)
    if res['error'] and res['rc'] is None and not res['timeout']:
        return 3
    if res['timeout']:
        return 2
    return 0 if res['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())
