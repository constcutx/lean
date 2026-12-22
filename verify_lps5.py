#!/usr/bin/env python3
"""verify_lps5.py — независимая численная проверка LPS-5 (гёрс формально).

Проверяет ТО, что доказывается ядром в lps5.lean (на тех же генераторах
lps3.lean: gens513 = 6 матриц ZMod 13, gens135 = 14 матриц ZMod 5):

  1. свидетель 4-цикла X^{13,5} = (0,0,8,12): произведение = 1,
     все префиксы при 1..3 попарно различны (цикл настоящий);
  2. свидетель 8-цикла X^{5,13} = (0,0,0,2,1,1,1,4): то же для длин 1..8;
  3. нет 4- и 6-циклов X^{5,13}: у КАЖДОГО слова длины 4/6 с произведением 1
     совпадает пара префиксных классов (слово не даёт простого цикла);
  4. нет нечётных слов с произведением 1 у X^{5,13} (det = 5 — не квадрат mod 13);
  5. нет 3-циклов у X^{13,5} (замкнутых слов длины 3 нет).
"""

import sys
from verify_lps4 import gens135, gens513, matmul, keynorm, ident_key, prod_word


def prefix_keys(w, gens, p):
    """Ключи префиксных классов P_0..P_n (P_0 = 1)."""
    B = [[1, 0], [0, 1]]
    ks = [ident_key(p)]
    for i in w:
        B = matmul(B, gens[i], p)
        ks.append(keynorm(B, p))
    return ks


def genuine_cycle(w, gens, p):
    """Простой цикл: произведение = 1 и P_0..P_{n-1} попарно различны."""
    ks = prefix_keys(w, gens, p)
    if ks[-1] != ident_key(p):
        return False, 'произведение ≠ 1'
    if len(set(ks[:-1])) != len(ks) - 1:
        return False, 'повтор префикса'
    return True, 'ok'


def main():
    g135, g513 = gens135(), gens513()
    ok = True

    print('=== verify_lps5.py: независимая проверка LPS-5 (гёрс) ===')
    w4 = [0, 0, 8, 12]
    w8 = [0, 0, 0, 2, 1, 1, 1, 4]
    for label, w, gens, p in [('X^{13,5}', w4, g135, 5),
                              ('X^{5,13}', w8, g513, 13)]:
        good, msg = genuine_cycle(w, gens, p)
        print('%s: свидетель %s — простой цикл длины %d: %s'
              % (label, w, len(w), 'OK' if good else 'FAIL (%s)' % msg))
        ok = ok and good

    # нет 4- и 6-циклов X^{5,13} (полный перебор)
    import itertools
    for n in (4, 6):
        bad = 0
        for w in itertools.product(range(6), repeat=n):
            good, _ = genuine_cycle(list(w), g513, 13)
            if good:
                bad += 1
                print('  FAIL: настоящий %d-цикл X^{5,13}: %s' % (n, w))
                break
        print('X^{5,13}: настоящих %d-циклов из 6^%d слов: %d (ожидание 0)'
              % (n, n, bad))
        ok = ok and bad == 0

    # нет нечётных слов = 1 у X^{5,13}
    odd_bad = 0
    for n in (1, 3, 5, 7):
        for w in itertools.product(range(6), repeat=n):
            if keynorm(prod_word(w, g513, 13), 13) == ident_key(13):
                odd_bad += 1
                break
    print('X^{5,13}: нечётных слов с произведением 1: %d (ожидание 0)' % odd_bad)
    ok = ok and odd_bad == 0

    # нет 3-циклов X^{13,5}
    tri = 0
    for w in itertools.product(range(14), repeat=3):
        good, _ = genuine_cycle(list(w), g135, 5)
        if good:
            tri += 1
            break
    print('X^{13,5}: настоящих 3-циклов: %d (ожидание 0)' % tri)
    ok = ok and tri == 0

    print('ИТОГ: %s' % ('все проверки сошлись (гёрс = 4 и 8).' if ok else 'ЕСТЬ РАСХОЖДЕНИЯ!'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
