#!/usr/bin/env python3
"""tmp_lps5_splice.py — вставка сгенерированных блоков в lps5.lean (#2)."""
UNIT6 = '([] : List (Fin 6))'


def key13(w):
    return 'key13 (wordMat13 %s)' % w


def prefix_word(letters, k):
    if k == 0:
        return UNIT6
    return '[' + ', '.join(letters[:k]) + ']'


def check_theorem(name, letters, n):
    total = '[' + ', '.join(letters) + ']'
    disj = []
    for i in range(n):
        for j in range(i + 1, n):
            disj.append('%s = %s' % (key13(prefix_word(letters, i)),
                                     key13(prefix_word(letters, j))))
    L = []
    L.append('/-- **ПРОВЕРКА ЯДРОМ (X^{5,13}):** у слова из %d генераторов с тривиальным' % n)
    L.append('ключом-произведением обязана совпасть пара префиксных ключей')
    L.append('(т.е. вершина цикла повторилась) — %d-цикла нет (перебор ядром). -/' % n)
    L.append('theorem %s (%s : Fin 6) :' % (name, ' '.join(letters)))
    L.append('    %s = %s →' % (key13(total), key13(UNIT6)))
    L.append('    (' + (' ∨\n     '.join(disj)) + ') := by')
    L.append('  revert ' + ' '.join(letters))
    L.append('  decide')
    return '\n'.join(L)


def branch_lines(n):
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            pre = 'pgl13_eq_of_key13_eq h'
            if i == 0:
                out.append('  · exact hkill0 %d (by norm_num) (by norm_num) '
                           '(by simpa using %s)' % (j, pre))
            else:
                out.append('  · exact hkill %d %d (by norm_num) (by norm_num) (by omega) '
                           '(by simpa using %s)' % (i, j, pre))
    return '\n'.join(out)


T0 = 'W513.take 0'
T1 = 'W513.take 0 ++ [0]'
T2 = '(W513.take 0 ++ [0]) ++ [0]'
T3 = '((W513.take 0 ++ [0]) ++ [0]) ++ [0]'
T4 = '(((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]'
T5 = '((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]'
T6 = '(((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]'
T7 = '((((((W513.take 0 ++ [0]) ++ [0]) ++ [0]) ++ [2]) ++ [1]) ++ [1]) ++ [1]'
TS = [T0, T1, T2, T3, T4, T5, T6, T7, T0]


def wp(t):
    return 'wordPGL13 (%s)' % t


def edges513():
    out = []
    # хвостовые рёбра: (t1,t2), ..., (t6,t7), (t7,t0)
    pairs = [(TS[k], TS[k + 1]) for k in range(1, 7)] + [(TS[7], TS[0])]
    for idx, (a, b) in enumerate(pairs, start=1):
        out.append('    have e%d : s(%s, %s) ≠ s(%s, %s) := by'
                   % (idx, wp(T0), wp(T1), wp(a), wp(b)))
        out.append('      intro hh')
        out.append('      rcases Sym2.eq_iff.mp hh with ⟨h1, h2⟩ | ⟨h1, h2⟩')
        out.append('      · exact pgl13_ne_of_key13_ne (u := %s) (v := %s) (by decide) h1'
                   % (T0, a))
        if b != T0:
            out.append('      · exact pgl13_ne_of_key13_ne (u := %s) (v := %s) (by decide) h1'
                       % (T0, b))
        else:
            out.append('      · exact pgl13_ne_of_key13_ne (u := %s) (v := %s) (by decide) h2'
                       % (T1, b))
    out.append('    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, List.mem_nil_iff,')
    out.append('      or_false] at hmem')
    out.append('    rcases hmem with h | h | h | h | h | h | h')
    for k in range(1, 8):
        out.append('    · exact e%d h' % k)
    return '\n'.join(out)


def main():
    txt = open('lps5.lean').read()
    checks = '\n'.join([check_theorem('no4_513', ['a', 'b', 'c', 'd'], 4),
                        check_theorem('no6_513', ['a', 'b', 'c', 'd', 'e', 'f'], 6)])
    txt = txt.replace('-- @@CHECKS@@', checks)
    txt = txt.replace('-- @@BRANCH4@@', branch_lines(4))
    txt = txt.replace('-- @@BRANCH6@@', branch_lines(6))
    txt = txt.replace('-- @@EDGES513@@', edges513())
    open('lps5.lean', 'w').write(txt)
    print('lps5.lean spliced: %d bytes, %d lines' % (len(txt), txt.count('\n') + 1))
    assert '@@' not in txt, 'unsubstituted placeholder!'


if __name__ == '__main__':
    main()
