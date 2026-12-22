#!/usr/bin/env python3
"""tmp_lps5_gen.py — генератор Lean-текста checks для LPS-5 (гёрс формально)."""
import sys

HEAD = '''import Mathlib
import lps_pilot
import lps2
import lps3
import lps4

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot LPS2 LPS3 LPS4

namespace LPS5Probe

set_option maxRecDepth 1000000

set_option maxHeartbeats 8000000

set_option synthInstance.maxSize 4096

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

'''

TAIL = '''
end LPS5Probe
'''

UNIT = '([] : List (Fin 6))'


def key(w):
    return 'key13 (wordMat13 %s)' % w


def prefix_word(letters, k):
    if k == 0:
        return UNIT
    return '[' + ', '.join(letters[:k]) + ']'


def check_theorem(name, letters, n):
    """noN check: префиксные ключи слова из n букв."""
    total = '[' + ', '.join(letters) + ']'
    disj = []
    for i in range(n):
        for j in range(i + 1, n):
            disj.append('%s = %s' % (key(prefix_word(letters, i)),
                                     key(prefix_word(letters, j))))
    lines = []
    lines.append('/-- Проверка ЯДРОМ: нет %d-цикла у X^{5,13} в форме префиксных ключей.' % n)
    lines.append('Слово из %d букв с тривиальным ключом-произведением обязательно' % n)
    lines.append('имеет совпадающую пару префиксных ключей (т.е. повтор вершины). -/')
    lines.append('theorem %s (%s : Fin 6) :' % (name, ' '.join(letters)))
    lines.append('    %s = %s →' % (key(total), key(UNIT)))
    lines.append('    (' + (' ∨\n     '.join(disj)) + ') := by')
    lines.append('  revert ' + ' '.join(letters))
    lines.append('  decide')
    lines.append('')
    return '\n'.join(lines)


def main():
    out = []
    out.append(HEAD)
    out.append(check_theorem('no4_513', ['a', 'b', 'c', 'd'], 4))
    out.append(check_theorem('no6_513', ['a', 'b', 'c', 'd', 'e', 'f'], 6))
    out.append(TAIL)
    txt = '\n'.join(out)
    path = 'tmp_lps5_probe2.lean'
    with open(path, 'w') as f:
        f.write(txt)
    print('written %s (%d bytes)' % (path, len(txt)))


if __name__ == '__main__':
    main()
