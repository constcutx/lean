#!/usr/bin/env python3
"""verify_lps6.py — независимая численная проверка LPS-6 (точные диаметры).

Проверяет ТО, что доказывается ядром в lps6.lean (на тех же генераторах
lps3.lean: gens513 = 6 матриц ZMod 13, gens135 = 14 матриц ZMod 5):

  1. свидетели: слово (0,0,0,0,2,2,2) у X^{5,13} и (0,0,0) у X^{13,5}
     дают вершины ровно на расстоянии 7 и 3 от 1 (BFS по всей группе);
  2. точные диаметры: max dist = 7 (X^{5,13}) и 3 (X^{13,5});
     уровни BFS: 1/6/30/150/550/890/511/46 и 1/14/59/46;
  3. нижние границы: НИ ОДНО слово длины ≤ 6 (X^{5,13}) / ≤ 2 (X^{13,5})
     не даёт класс свидетеля (полный перебор 55987 и 211 слов);
  4. чётность X^{5,13}: все слова с произведением v7 имеют нечётную длину
     (эквивалентно: все слова с произведением 1 имеют чётную длину);
  5. кликовое число = 2: треугольников нет, рёбра есть (оба графа).

Запуск (cwd = ath/lean): python3 verify_lps6.py
"""
import itertools
import sys
from collections import Counter, deque

from verify_lps4 import gens135, gens513, matmul, keynorm, ident_key, prod_word


def bfs_dist(gens, p):
    """Расстояния от 1 до всех классов: key -> dist (полный BFS)."""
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
    return dist


def all_words(gens, n):
    """Все слова длины n в генераторах."""
    return itertools.product(range(len(gens)), repeat=n)


def main():
    ok = True
    print('=== verify_lps6.py: независимая проверка LPS-6 (точные диаметры) ===')

    g135, g513 = list(gens135()), list(gens513())
    d513 = bfs_dist(g513, 13)
    d135 = bfs_dist(g135, 5)

    # 1. диаметры и уровни BFS
    lv513 = Counter(d513.values())
    lv135 = Counter(d135.values())
    diam513, diam135 = max(lv513), max(lv135)
    exp513 = {0: 1, 1: 6, 2: 30, 3: 150, 4: 550, 5: 890, 6: 511, 7: 46}
    exp135 = {0: 1, 1: 14, 2: 59, 3: 46}
    good1 = (diam513 == 7 and diam135 == 3 and len(d513) == 2184 and len(d135) == 120
             and dict(lv513) == exp513 and dict(lv135) == exp135)
    ok = ok and good1
    print('X^{5,13}: N = %d, диаметр = %d, уровни %s (ожидание 7 и %s) %s'
          % (len(d513), diam513, sorted(lv513.items()), sorted(exp513.items()),
             'OK' if diam513 == 7 and dict(lv513) == exp513 else 'FAIL'))
    print('X^{13,5}: N = %d, диаметр = %d, уровни %s (ожидание 3 и %s) %s'
          % (len(d135), diam135, sorted(lv135.items()), sorted(exp135.items()),
             'OK' if diam135 == 3 and dict(lv135) == exp135 else 'FAIL'))

    # 2. свидетели
    w7, w3 = [0, 0, 0, 0, 2, 2, 2], [0, 0, 0]
    k7 = keynorm(prod_word(w7, g513, 13), 13)
    k3 = keynorm(prod_word(w3, g135, 5), 5)
    dist7, dist3 = d513[k7], d135[k3]
    print('свидетель X^{5,13} %s: ключ %s, dist = %d (ожидание 7) %s'
          % (w7, k7, dist7, 'OK' if dist7 == 7 else 'FAIL'))
    print('свидетель X^{13,5} %s: ключ %s, dist = %d (ожидание 3) %s'
          % (w3, k3, dist3, 'OK' if dist3 == 3 else 'FAIL'))
    ok = ok and dist7 == 7 and dist3 == 3

    # 3. нижние границы: нет коротких слов с ключом свидетеля
    bad = 0
    cnt = 0
    for n in range(0, 7):
        for w in all_words(g513, n):
            cnt += 1
            if keynorm(prod_word(list(w), g513, 13), 13) == k7:
                bad += 1
    print('X^{5,13}: слов длины ≤ 6 перебрано %d, дают ключ свидетеля: %d (ожидание 0) %s'
          % (cnt, bad, 'OK' if bad == 0 else 'FAIL'))
    ok = ok and bad == 0

    bad3 = 0
    cnt3 = 0
    for n in range(0, 3):
        for w in all_words(g135, n):
            cnt3 += 1
            if keynorm(prod_word(list(w), g135, 5), 5) == k3:
                bad3 += 1
    print('X^{13,5}: слов длины ≤ 2 перебрано %d, дают ключ свидетеля: %d (ожидание 0) %s'
          % (cnt3, bad3, 'OK' if bad3 == 0 else 'FAIL'))
    ok = ok and bad3 == 0

    # 4. чётность X^{5,13}: слова с произведением v7 — нечётной длины;
    #    эквивалентно: слова с произведением 1 — чётной длины (проверка до 6)
    odd_bad = 0
    for n in (1, 3, 5):
        for w in all_words(g513, n):
            if keynorm(prod_word(list(w), g513, 13), 13) == ident_key(13):
                odd_bad += 1
    even_bad = 0
    for n in (2, 4, 6):
        for w in all_words(g513, n):
            if keynorm(prod_word(list(w), g513, 13), 13) == k7:
                even_bad += 1
    print('X^{5,13}: нечётных слов с произведением 1: %d; чётных слов с произведением v7: %d'
          ' (ожидание 0/0) %s' % (odd_bad, even_bad, 'OK' if odd_bad == 0 and even_bad == 0
                                  else 'FAIL'))
    ok = ok and odd_bad == 0 and even_bad == 0

    # 5. кликовое число = 2: нет замкнутых слов длины 3, но есть рёбра
    tri = 0
    for w in all_words(g513, 3):
        if keynorm(prod_word(list(w), g513, 13), 13) == ident_key(13):
            tri += 1
    tri5 = 0
    for w in all_words(g135, 3):
        if keynorm(prod_word(list(w), g135, 5), 5) == ident_key(5):
            tri5 += 1
    has_edge513 = keynorm(g513[0], 13) != ident_key(13)
    has_edge135 = keynorm(g135[0], 5) != ident_key(5)
    print('кликовое число = 2: 3-циклов %d и %d (ожидание 0/0); рёбра 1—g₀ есть: %s/%s %s'
          % (tri, tri5, has_edge513, has_edge135,
             'OK' if tri == 0 and tri5 == 0 and has_edge513 and has_edge135 else 'FAIL'))
    ok = ok and tri == 0 and tri5 == 0 and has_edge513 and has_edge135

    print('ИТОГ: %s' % ('все проверки сошлись (диаметры 7 и 3; кликовое число 2).'
                        if ok else 'ЕСТЬ РАСХОЖДЕНИЯ!'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
