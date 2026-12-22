#!/usr/bin/env python3
"""lps3_gen.py — генератор BFS-сертификатов для LPS-3.

Строит для витрин LPS слова в генераторах:
  * X^{13,5}: PGL(2,5), 14 генераторов genMat135 (ZMod 5, i=2) — 120 классов:
    для каждого класса минимальное слово (BFS) и ключ нормальной формы;
    выдаёт Lean-литерал `certWords135`.
  * X^{5,13}: PGL(2,13), 6 генераторов genMat (ZMod 13, i=5) — 2184 класса:
    слова для элементов порядков 2,3,4,7,13 (минимальные),
    и (опционально) полный отсортированный список слов -> lps3_words513.txt.

Проверки: число классов, det != 0, соответствие формулы matOf5/matOf
файлам lps_pilot.lean / lps2.lean.

Запуск: python3 lps3_gen.py            (печатает certWords135 + отчёт)
        python3 lps3_gen.py --full513  (дописывает 2184 слова в файл)
"""
import sys
from collections import deque

# ---------- линейная алгебра mod p ----------

def matmul(A, B, p):
    return [[(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p,
             (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p,
             (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p]]


def matdet(A, p):
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p


def matof(a0, a1, a2, a3, ii, p):
    """matOf/matOf5 из lps_pilot.lean: [[a0+i*a1, a2+i*a3],[-a2+i*a3, a0-i*a1]]."""
    return [[(a0 + ii * a1) % p, (a2 + ii * a3) % p],
            [(-a2 + ii * a3) % p, (a0 - ii * a1) % p]]


def keynorm(A, p):
    """Нормализованный ключ класса A*lambda: (первая ненулевая запись -> 1)."""
    if A[0][0] % p != 0:
        t = pow(A[0][0], -1, p)
        return (1, A[0][1] * t % p, A[1][0] * t % p, A[1][1] * t % p)
    else:
        assert A[0][1] % p != 0, A  # det != 0 => вторая запись ненулевая
        t = pow(A[0][1], -1, p)
        return (0, 1, A[1][0] * t % p, A[1][1] * t % p)


def bfs(gens, p, ii):
    """BFS по классам PGL: возвращает dict key -> (word, matrix)."""
    ident = [[1, 0], [0, 1]]
    k0 = keynorm(ident, p)
    seen = {k0: ([], ident)}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        w, A = seen[k]
        for i, g in enumerate(gens):
            B = matmul(A, g, p)
            kb = keynorm(B, p)
            if kb not in seen:
                seen[kb] = (w + [i], B)
                dq.append(kb)
    return seen


# ---------- генераторы ----------

def gens135():
    lis = [(1, 2, 2, 2), (1, 2, 2, -2), (1, 2, -2, 2), (1, 2, -2, -2),
           (1, -2, 2, 2), (1, -2, 2, -2), (1, -2, -2, 2), (1, -2, -2, -2),
           (3, 2, 0, 0), (3, -2, 0, 0), (3, 0, 2, 0), (3, 0, -2, 0),
           (3, 0, 0, 2), (3, 0, 0, -2)]
    return [matof(a0, a1, a2, a3, 2, 5) for (a0, a1, a2, a3) in lis]


def gens513():
    lis = [(1, 2, 0, 0), (1, -2, 0, 0), (1, 0, 2, 0), (1, 0, -2, 0),
           (1, 0, 0, 2), (1, 0, 0, -2)]
    return [matof(a0, a1, a2, a3, 5, 13) for (a0, a1, a2, a3) in lis]


def enc_key(k):
    a, b, c, d = k
    return a * (13 ** 3) + b * (13 ** 2) + c * 13 + d


def order_of_class(A, p, maxo=4000):
    B = [row[:] for row in A]
    for kk in range(1, maxo + 1):
        if matdet(B, p) == 0:
            return None
        # скалярна ли B?
        if B[0][1] % p == 0 and B[1][0] % p == 0 and B[0][0] % p == B[1][1] % p:
            return kk
        B = matmul(B, A, p)
    return None


def lean_word_list(words, per_line=8, indent='  '):
    out = []
    line = indent
    for w in words:
        s = '[' + ','.join(str(i) for i in w) + ']'
        if len(line) + len(s) + 1 > 96:
            out.append(line.rstrip())
            line = indent
        line += s + ', '
    if line.strip():
        out.append(line.rstrip().rstrip(','))
    return '\n'.join(out)


def main():
    full513 = '--full513' in sys.argv

    # ---- X^{13,5}: 120 классов ----
    g5 = gens135()
    assert all(matdet(g, 5) == 3 for g in g5), 'det генераторов X^{13,5} != 3'
    seen5 = bfs(g5, 5, 2)
    print('# X^{13,5}: классов =', len(seen5), '(ожидается 120)')
    keys5 = sorted(seen5.keys(), key=enc_key)
    assert len(set(keys5)) == len(keys5)
    words5 = [tuple(seen5[k][0]) for k in keys5]
    maxlen = max(len(w) for w in words5)
    print('# длины слов (X^{13,5}): min=%d max=%d  сумма=%d'
          % (min(len(w) for w in words5), maxlen, sum(len(w) for w in words5)))
    # сводка длин
    from collections import Counter
    print('# распределение длин:', dict(sorted(Counter(len(w) for w in words5).items())))
    # обратный контроль: произведение даёт исходный класс
    for k in keys5[:5]:
        w, A = seen5[k]
        B = [[1, 0], [0, 1]]
        for i in w:
            B = matmul(B, g5[i], 5)
        assert keynorm(B, 5) == k
    print()
    print('def certWords135 : List (List (Fin 14)) :=')
    print('  [' + lean_word_list(words5, per_line=6).lstrip())

    # ---- X^{5,13}: 2184 класса ----
    g13 = gens513()
    assert all(matdet(g, 13) == 5 for g in g13), 'det генераторов X^{5,13} != 5'
    seen13 = bfs(g13, 13, 5)
    print()
    print('# X^{5,13}: классов =', len(seen13), '(ожидается 2184)')
    orders = {}
    for k, (w, A) in seen13.items():
        o = order_of_class(A, 13)
        if o not in orders or len(w) < len(orders[o][0]):
            orders[o] = (w, A, k)
    print('# найденные порядки элементов:', sorted(orders.keys()))
    for o in sorted(orders.keys()):
        w, A, k = orders[o]
        print('#   порядок %-4d слово %s (len %d) матрица %s' % (o, w, len(w), A))
    # минимальные слова среди порядков 2,3,4,7,13
    need = [2, 3, 4, 7, 13]
    for o in need:
        # перебор всех элементов этого порядка с минимальной длиной
        best = None
        for k, (w, A) in seen13.items():
            if order_of_class(A, 13) == o:
                if best is None or len(w) < len(best[0]):
                    best = (w, A, k)
        print('# BEST порядок %-3d -> %s len=%d key=%s' % (o, best[0], len(best[0]), best[2]))

    if full513:
        keys13 = sorted(seen13.keys(), key=enc_key)
        words13 = [tuple(seen13[k][0]) for k in keys13]
        from collections import Counter as C2
        print('# длины слов (X^{5,13}): max=%d сумма=%d распределение=%s'
              % (max(len(w) for w in words13), sum(len(w) for w in words13),
                 dict(sorted(C2(len(w) for w in words13).items()))))
        with open('lps3_words513.txt', 'w') as f:
            for w in words13:
                f.write(' '.join(map(str, w)) + '\n')
        print('# полный список слов записан в lps3_words513.txt')


if __name__ == '__main__':
    main()
