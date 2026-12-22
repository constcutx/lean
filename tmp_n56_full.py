import os, subprocess, sys
os.environ['LEAN_TEST'] = '/home/cc/src/wmw/ath/lean'
os.environ['LEAN_BIN'] = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lean'
os.environ['LAKE_BIN'] = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lake'
sys.path.insert(0, '/home/cc/src/wmw/ath/lean')
import importlib.util
spec = importlib.util.spec_from_file_location('compile_one', '/home/cc/src/wmw/ath/lean/compile_one.py')
co = importlib.util.module_from_spec(spec)
spec.loader.exec_module(co)
name = sys.argv[1]
env = co.get_env()
lean = os.environ['LEAN_BIN']
r = subprocess.run([lean, name], cwd='/home/cc/src/wmw/ath/lean', env=env,
                   capture_output=True, text=True, timeout=900)
print('rc =', r.returncode)
print('=== STDOUT ===')
print(r.stdout)
print('=== STDERR ===')
print(r.stderr)
