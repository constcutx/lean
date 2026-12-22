#!/usr/bin/env python3.10
"""wave5 driver (res-d5, TEMP file - deleted after run): sequential --olean
compile of 13 ath/lean files via compile_one.py API + stability policy +
import-chain test."""
import json, os, sys, time

REPO = '/Users/constcut/wspeech/src/wmw'
LT = '/Users/constcut/lean_test'
ATH = os.path.join(REPO, 'ath', 'lean')
sys.path.insert(0, ATH)
import compile_one as co

TARGETS = ['conv_s3_real', 'conv_s4', 'x_alt_hminus', 'x_13z_int',
           'digits_rests', 'conv_batch1', 'witness_hminus',
           'witness_p7', 'witness_p19', 'witness_p23',
           'conv_s3', 'conv_batch0', 'x_alt_finset']
MIN_AGE = 600.0  # 10 min
LEAN = co.LEAN


def log(*a):
    print(*a, flush=True)


def age_of(f):
    p = os.path.join(ATH, f + '.lean')
    return time.time() - os.path.getmtime(p)


def run_one(f, attempt, env):
    srcp = os.path.join(ATH, f + '.lean')
    mt0 = os.path.getmtime(srcp)
    log('[%s] attempt#%d %s (age %.1f min)' % (time.strftime('%H:%M:%S'), attempt, f, (time.time() - mt0) / 60))
    r = co.compile_file(f, env=env, olean=True, timeout=500)
    mt1 = os.path.getmtime(srcp)
    r['attempt'] = attempt
    r['changed_during'] = mt1 > mt0 + 1.0
    log('  -> %s rc=%s sec=%s olean=%s %s' % (
        'OK' if r['ok'] else ('TIMEOUT' if r['timeout'] else 'FAIL'),
        r['rc'], r['sec'], r['olean_size'],
        'CHANGED_DURING_RUN!' if r['changed_during'] else ''))
    for ln in r['tail']:
        log('  ERR| ' + ln)
    if r.get('error'):
        log('  ERR| ' + r['error'])
    return r


def main():
    log('wave5 run start %s' % time.strftime('%Y-%m-%d %H:%M:%S'))
    env = co.get_env()
    log('env ready: LEAN_PATH head = %s' % env['LEAN_PATH'].split(':')[0])
    results = {}
    # ---- pass 1 ----
    for f in TARGETS:
        try:
            a = age_of(f)
        except OSError:
            log('SKIP %s: source missing' % f)
            results[f] = {'skip': 'missing'}
            continue
        if a < MIN_AGE:
            log('[%s] SKIP %s: edited %.1f min ago (<10)' % (time.strftime('%H:%M:%S'), f, a / 60))
            results[f] = {'skip': 'active', 'age_min': round(a / 60, 1)}
            continue
        results[f] = run_one(f, 1, env)
    # ---- pass 2: retry skipped-active / changed-during / FAIL ----
    for f, r in list(results.items()):
        need = (r.get('skip') == 'active') or r.get('changed_during') or (r.get('rc') is not None and not r.get('ok'))
        if not need:
            continue
        try:
            a = age_of(f)
        except OSError:
            continue
        if a < MIN_AGE:
            log('[%s] still active %s (%.1f min), no retry' % (time.strftime('%H:%M:%S'), f, a / 60))
            continue
        results[f] = run_one(f, 2, env)
    # ---- import-chain test ----
    imp = results.get('conv_s3_real', {})
    if imp.get('ok') and os.path.exists(os.path.join(LT, 'conv_s3_real.olean')):
        tf = os.path.join(LT, 'test_import.lean')
        with open(tf, 'w') as fh:
            fh.write('import ConvS3Real\n#check ConvS3Real.r3_main\n')
        log('[%s] import test: compiling test_import.lean' % time.strftime('%H:%M:%S'))
        t0 = time.time()
        r = co.subprocess.run([LEAN, '-o', 'test_import.olean', 'test_import.lean'],
                              cwd=LT, env=env, capture_output=True, text=True, timeout=300)
        dt = round(time.time() - t0, 1)
        log('import test rc=%s sec=%s' % (r.returncode, dt))
        err = (r.stderr or '') + (r.stdout or '')
        for ln in err.strip().splitlines()[-10:]:
            log('  IMP| ' + ln[:300])
        results['_import_test'] = {'file': 'test_import.lean', 'rc': r.returncode,
                                   'sec': dt, 'ok': r.returncode == 0}
    else:
        log('NO import test: conv_s3_real not OK (%s)' % imp)
        results['_import_test'] = {'file': 'test_import.lean', 'rc': None, 'ok': False,
                                   'note': 'conv_s3_real not built'}
    with open(os.path.join(LT, 'wave5_results.json'), 'w') as fh:
        json.dump(results, fh, indent=1)
    log('wave5 run end %s' % time.strftime('%Y-%m-%d %H:%M:%S'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
