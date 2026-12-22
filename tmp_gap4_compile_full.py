import os, sys, subprocess
sys.path.insert(0, '/home/cc/src/wmw/ath/lean')
import m2_compile  # sets LEAN_BIN / LAKE_BIN / LEAN_TEST
import compile_one
env = compile_one.get_env()
name = sys.argv[1]
r = subprocess.run([os.environ['LAKE_BIN'], 'env', 'lean', name],
                   cwd='/home/cc/src/wmw/ath/lean', env=env,
                   capture_output=True, text=True, timeout=900)
out = (r.stdout or '') + (r.stderr or '')
open('/home/cc/src/wmw/ath/lean/tmp_gap4_err.txt', 'w', encoding='utf-8').write(out)
print(out[-6000:])
print('RC', r.returncode)
