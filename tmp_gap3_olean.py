import subprocess, sys, os
os.environ['LEAN_TEST'] = '/home/cc/src/wmw/ath/lean'
os.environ['LEAN_BIN'] = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lean'
os.environ['LAKE_BIN'] = '/home/cc/.elan/toolchains/lean-4.34.0-rc2/bin/lake'
sys.path.insert(0, '/home/cc/src/wmw/ath/lean')
import compile_one
env = compile_one.get_env()
name = sys.argv[1]
stem = name[:-5] if name.endswith('.lean') else name
r = subprocess.run([os.environ['LEAN_BIN'], '-o', stem + '.olean', stem + '.lean'],
                   cwd='/home/cc/src/wmw/ath/lean', env=env,
                   capture_output=True, text=True)
print(r.stdout)
print(r.stderr)
print('rc=', r.returncode)
