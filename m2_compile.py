#!/usr/bin/env python3
"""m2_compile.py — compile one ath/lean file on machine M2 (cc-VivoBook ASUS X505ZA, Linux).

IMPORTANT for this box: ~/.elan/bin/lean and ~/.elan/bin/lake HANG (no output,
elapsed >60s). Use the toolchain binaries directly:
    /home/cc/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/{lean,lake}

The ath/lean dir is self-contained (lakefile `package lean_test`, mathlib
@5aedf732 pinned in lean-toolchain/lake-manifest; mathlib already built inside
ath/lean/.lake/packages/mathlib/.lake/build). compile_one.py was patched so that
copying the source into the sandbox is skipped when sandbox == source dir.

Usage (any of):
    python3 ath/lean/m2_compile.py <name.lean>          # check-only (lake env lean)
    python3 ath/lean/m2_compile.py <name.lean> --olean  # also write <name>.olean (for imports)
    python3 ath/lean/m2_compile.py <name.lean> --timeout 900

Exit codes: 0 ok, 1 lean error, 2 timeout, 3 infra error.
"""
import os
import sys

os.environ['LEAN_TEST'] = os.path.dirname(os.path.abspath(__file__))
# Автодетект каталога тулчейна: имя каталога elan зависит от машины
# (на этой машине: lean-4.34.0-rc2; ранее встречалось leanprover--lean4---v4.34.0-rc2).
_tc_root = '/home/cc/.elan/toolchains'
_tc_bin = None
for _name in ('lean-4.34.0-rc2', 'leanprover--lean4---v4.34.0-rc2'):
    _cand = os.path.join(_tc_root, _name, 'bin')
    if os.path.exists(os.path.join(_cand, 'lean')):
        _tc_bin = _cand
        break
if _tc_bin is None:
    _tc_bin = os.path.join(_tc_root, 'leanprover--lean4---v4.34.0-rc2', 'bin')
os.environ['LEAN_BIN'] = os.path.join(_tc_bin, 'lean')
os.environ['LAKE_BIN'] = os.path.join(_tc_bin, 'lake')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import compile_one  # noqa: E402

if __name__ == '__main__':
    sys.exit(compile_one.main(sys.argv[1:]))
