import shutil
shutil.copy2('ath/lean/orbit_expansion.lean', '/Users/constcut/lean_test/orbit_expansion.lean')
import sys
sys.path.insert(0, 'ath/lean')
import compile_one
env = compile_one.get_env()
import subprocess
r = subprocess.run(['lake', 'env', 'lean', 'orbit_expansion.lean'],
                   cwd='/Users/constcut/lean_test', env=env,
                   capture_output=True, text=True, timeout=600)
out = (r.stdout or '') + (r.stderr or '')
print('RC', r.returncode, 'stdout_len', len(r.stdout or ''), 'stderr_len', len(r.stderr or ''))
print(out[-15000:])
