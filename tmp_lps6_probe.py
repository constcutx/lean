#!/usr/bin/env python3
"""tmp_lps6_probe.py — разведка данных для LPS-6 (точные диаметры).

1. Точные BFS-расстояния от 1 в X^{5,13} (6 ген., 2184 верш.) и X^{13,5} (14 ген., 120).
2. Кандидаты-свидетели: слова короткого вида с расстоянием ровно 7 / ровно 3.
3. Проверка: «reach <= 6» (для X^{5,13}) не содержит ключ свидетеля; аналогично <= 2.
"""
import itertools
import sys
from collections import Counter, deque

from verify_lps4 import gens135, gens513, matmul, keynorm, ident_key, prod_word


def bfs_levels(gens, p):
    """Расстояния от 1 (ключ единицы) до всех вершин: key -> dist."""
    gens = list(gens)
    k0 = ident_key(p)
    dist = {k0: 0}
    reps = {k0: [[1, 0], [0, 1]]}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        for g in gens:
            B = matmul(reps[k], g, p)
            kb = keynorm(B, p)
            if kb not in dist:
                dist[kb] = dist[k] + 1
                reps[kb] = B
                dq.append(kb)
    return dist, reps


def main():
    print('=== tmp_lps6_probe.py ===')
    g135, g513 = list(gens135()), list(gens513())

    d513, reps513 = bfs_levels(g513, 13)
    d135, reps135 = bfs_levels(g135, 5)
    lv513 = Counter(d513.values())
    lv135 = Counter(d135.values())
    print('X^{5,13}: вершин %d, диаметр (BFS) = %d' % (len(d513), max(d513.values())))
    print('  уровни:', sorted(lv513.items()))
    print('X^{13,5}: вершин %d, диаметр (BFS) = %d' % (len(d135), max(d135.values())))
    print('  уровни:', sorted(lv135.items()))

    # канонические слова-свидетели (ищем короткие/красивые)
    def word_dist(w, gens, p):
        return d513.get(keynorm(prod_word(w, gens, p), p)) if p == 13 else \
            d135.get(keynorm(prod_word(w, gens, p), p))

    cand513 = []
    for w in itertools.product(range(6), repeat=7):
        k = keynorm(prod_word(list(w), g513, 13), 13)
        if d513[k] == 7:
            cand513.append(list(w))
            if len(cand513) >= 8:
                break
    print('X^{5,13}: первые слова длины 7 с dist = 7:', cand513[:8])

    # поиск «красивого» свидетеля среди постоянных/простых слов
    nice = [[0]*7, [0,0,0,0,0,0,1], [1]*7, [0,1,2,3,4,5,0]]
    for w in nice:
        k = keynorm(prod_word(w, g513, 13), 13)
        print('  w = %s -> dist = %s' % (w, d513.get(k)))

    cand135 = []
    for w in itertools.product(range(14), repeat=3):
        k = keynorm(prod_word(list(w), g135, 5), 5)
        if d135[k] == 3:
            cand135.append(list(w))
            if len(cand135) >= 8:
                break
    print('X^{13,5}: первые слова длины 3 с dist = 3:', cand135[:8])
    for w in [[0,0,0], [1,2,3], [0,1,2], [0,0,1], [8,9,10]]:
        k = keynorm(prod_word(w, g135, 5), 5)
        print('  w = %s -> dist = %s (len %d)' % (w, d135.get(k), len(w)))

    # проверка «нет коротких слов с тем же ключом»
    if cand513:
        w7 = cand513[0]
        k7 = keynorm(prod_word(w7, g513, 13), 13)
        # все слова длины <= 6
        cnt = 0
        for n in range(0, 7):
            for w in itertools.product(range(6), repeat=n):
                cnt += 1
                k = keynorm(prod_word(list(w), g513, 13), 13)
                if k == k7:
                    print('FAIL: короткое слово %s даёт k7' % (w,))
        print('X^{5,13}: перебрано %d слов длины <= 6 — совпадений с k7 нет' % cnt)
        print('   k7 =', k7, ' (dist = %d)' % d513[k7])

    if cand135:
        w3 = cand135[0]
        k3 = keynorm(prod_word(w3, g135, 5), 5)
        for n in range(0, 3):
            for w in itertools.product(range(14), repeat=n):
                k = keynorm(prod_word(list(w), g135, 5), 5)
                if k == k3:
                    print('FAIL: короткое слово %s даёт k3' % (w,))
        print('X^{13,5}: перебраны слова длины <= 2 — совпадений с k3 нет; k3 = %s (dist = %d)'
              % (k3, d135[k3]))

    # сколько ключей на уровнях <= 6 и <= 2 (для размера BFS-множеств в Lean)
    r6 = sum(c for l, c in lv513.items() if l <= 6)
    r2 = sum(c for l, c in lv135.items() if l <= 2)
    print('X^{5,13}: |reach(<=6)| = %d (из 2184)' % r6)
    print('X^{13,5}: |reach(<=2)| = %d (из 120)' % r2)
    return 0


if __name__ == '__main__':
    sys.exit(main())
