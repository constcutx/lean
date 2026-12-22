"""mkolean.py — компиляция .lean -> .olean с окружением lake env (рецепт COMPILE_STATUS.md).
Usage: python3.10 ath/lean/mkolean.py file1.lean [file2.lean ...]
Файлы берутся из /Users/constcut/lean_test (копии уже там).
"""
import subprocess, os, sys

LAKE = '/Users/constcut/.elan/bin/lake'
LEAN = '/Users/constcut/.elan/bin/lean'
WD = '/Users/constcut/lean_test'

def lean_env():
    envout = subprocess.run([LAKE, 'env', '/usr/bin/env'], capture_output=True,
                            text=True, cwd=WD).stdout
    env = {}
    for ln in envout.splitlines():
        if '=' in ln:
            k, v = ln.split('=', 1)
            env[k] = v
    env['LEAN_PATH'] = WD + (':' + env.get('LEAN_PATH', '') if env.get('LEAN_PATH') else '')
    return env

def mkolean(name, env):
    r = subprocess.run([LEAN, '-o', os.path.join(WD, name.replace('.lean', '.olean')),
                        os.path.join(WD, name)],
                       capture_output=True, text=True, env=env, cwd=WD)
    print(name, 'rc=', r.returncode, flush=True)
    if r.returncode:
        print('STDOUT tail:', r.stdout[-4000:])
        print('STDERR tail:', r.stderr[-4000:])
    return r.returncode

if __name__ == '__main__':
    env = lean_env()
    v = subprocess.run([LEAN, '--version'], capture_output=True, text=True, env=env, cwd=WD)
    print('lean:', (v.stdout or v.stderr).strip(), flush=True)
    rc_all = 0
    for n in sys.argv[1:]:
        rc = mkolean(n, env)
        if rc:
            rc_all = 1
    sys.exit(rc_all)
