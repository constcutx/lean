"""Отладочный запуск lean напрямую (полный вывод, без обрезки хвоста)."""
import subprocess

LEAN_TEST = '/home/cc/src/wmw/ath/lean'
LEAN = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lean'
LAKE = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lake'

out = subprocess.run([LAKE, 'env', '/usr/bin/env'], cwd=LEAN_TEST,
                     capture_output=True, text=True, timeout=120)
envd = {}
for line in out.stdout.splitlines():
    k, _, v = line.partition('=')
    if k:
        envd[k] = v
envd['LEAN_PATH'] = LEAN_TEST + ':' + envd.get('LEAN_PATH', '')

r = subprocess.run([LEAN, '-o', 'eb10_attack.olean', 'eb10_attack.lean'],
                   cwd=LEAN_TEST, env=envd, capture_output=True, text=True, timeout=1800)
print('rc =', r.returncode)
print('==== stderr ====')
print(r.stderr[:12000])
print('==== stdout ====')
print(r.stdout[:4000])
