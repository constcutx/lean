#!/usr/bin/env python3
"""tmp_lps5_dbg.py — быстрая отладочная копия lps5.lean (дешёвые заглушки вместо decide)."""
src = open('lps5.lean').read()
a = src.replace("""  revert a b c d
  decide""", """  revert a b c d
  sorry""")
a = a.replace("""  revert a b c d e f
  decide""", """  revert a b c d e f
  sorry""")
assert a != src
open('tmp_lps5_dbg.lean', 'w').write(a)
print('tmp_lps5_dbg.lean written, %d decide-заглушек: %d' % (a.count('sorry'), a.count('sorry')))
