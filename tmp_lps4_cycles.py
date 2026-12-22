#!/usr/bin/env python3
"""tmp_lps4_cycles.py — независимый контроль: 4- и 6-циклы LPS-витрин (2026-09-15).

Метод «два пути из 1»: 2k-цикл через 1 = два пути длины k из 1 в одну вершину
v ≠ 1 с непересекающимися внутренними вершинами.
"""
import sys

sys.path.insert(0, '.')
from tmp_lps4_probe import gens135, gens513, matmul, keynorm  # noqa: E402


def paths_from_one(gens, p, k):
    n = len(gens)
    k0 = keynorm([[1, 0], [0, 1]], p)
    inv = {}
    for i in range(n):
        for j in range(n):
            if keynorm(matmul(gens[i], gens[j], p), p) == k0:
                inv[i] = j
    out = {}

    def dfs(word, prod, seen):
        if len(word) == k:
            out.setdefault(keynorm(prod, p), []).append(tuple(word))
            return
        last = word[-1]
        for nxt in range(n):
            if nxt == inv[last]:
                continue
            B = matmul(prod, gens[nxt], p)
            kb = keynorm(B, p)
            if kb == k0 or kb in seen:
                continue
            word.append(nxt)
            seen.add(kb)
            dfs(word, B, seen)
            seen.discard(kb)
            word.pop()

    for i in range(n):
        kb = keynorm(gens[i], p)
        dfs([i], gens[i], {kb})
    return out


def disjoint(a, b):
    return True  # внутренние вершины: префиксные произведения; см. ниже


def main():
    for label, gens, p in (('X^{13,5}', gens135(), 5), ('X^{5,13}', gens513(), 13)):
        for k in (2, 3):
            d = paths_from_one(gens, p, k)
            tot = sum(len(v) for v in d.values())
            dups = [(k2, v) for k2, v in d.items() if len(v) > 1]
            print('%s: путей длины %d из 1 (разл. префиксы): %d; коллизий: %d'
                  % (label, k, tot, len(dups)))
            for k2, v in dups[:3]:
                print('    v=%s: слова %s' % (tuple(k2), v[:3]))


if __name__ == '__main__':
    main()
