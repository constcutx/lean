#!/usr/bin/env python3
"""tmp_lps4_girth.py — точный гёрс LPS-витрин.

X^{5,13}: словесный DFS с итеративным углублением по k=3..8 (6 генераторов;
цикл через 1 = слово g_1...g_k с prod = 1 и попарно различными префиксами).
X^{13,5}: BFS-метод по 120 вершинам (min d[u]+d[v]+1 по НЕ-древесным рёбрам).
"""
import sys
from collections import deque

sys.path.insert(0, '.')
from tmp_lps4_probe import gens135, gens513, matmul, keynorm  # noqa: E402


def _id(p):
    return keynorm([[1, 0], [0, 1]], p)


def _inv(gens, p):
    n = len(gens)
    k0 = _id(p)
    inv = {}
    for i in range(n):
        for j in range(n):
            if keynorm(matmul(gens[i], gens[j], p), p) == k0:
                inv[i] = j
    return inv


def cycle_len(gens, p, k):
    """Есть ли цикл длины ровно k через 1? Возвращает слово-свидетель или None."""
    n = len(gens)
    k0 = _id(p)
    inv = _inv(gens, p)

    def dfs(word, prod, seen):
        if len(word) == k:
            return tuple(word) if prod == k0 else None
        last = word[-1]
        for nxt in range(n):
            if nxt == inv[last]:
                continue
            B = matmul(prod, gens[nxt], p)
            kb = keynorm(B, p)
            if kb == k0:
                if len(word) + 1 == k:
                    return tuple(word + [nxt])
                continue  # возврат в 1 раньше времени — не простой цикл
            if kb in seen:
                continue
            word.append(nxt)
            seen.add(kb)
            r = dfs(word, B, seen)
            if r is not None:
                return r
            seen.discard(kb)
            word.pop()
        return None

    for i in range(n):
        kb = keynorm(gens[i], p)
        r = dfs([i], gens[i], {kb})
        if r is not None:
            return r
    return None


def girth_words(gens, p, maxk=8):
    for k in range(3, maxk + 1):
        w = cycle_len(gens, p, k)
        if w is not None:
            return k, w
    return None, None


def girth_bfs(gens, p):
    ident = [[1, 0], [0, 1]]
    k0 = keynorm(ident, p)
    seen = {k0: ident}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        for g in gens:
            kb = keynorm(matmul(seen[k], g, p), p)
            if kb not in seen:
                seen[kb] = matmul(seen[k], g, p)
                dq.append(kb)
    elems = list(seen.keys())
    idx = {k: i for i, k in enumerate(elems)}
    nv = len(elems)
    adj = [set() for _ in range(nv)]
    for k in elems:
        i = idx[k]
        for g in gens:
            j = idx[keynorm(matmul(seen[k], g, p), p)]
            adj[i].add(j)
    best = 10 ** 9
    for r in range(nv):
        d = [-1] * nv
        par = [-1] * nv
        d[r] = 0
        q = deque([r])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1
                    par[y] = x
                    q.append(y)
        for x in range(nv):
            for y in adj[x]:
                if y > x:
                    if par[y] == x or par[x] == y:
                        continue  # древесное ребро
                    best = min(best, d[x] + d[y] + 1)
    return best, nv


def main():
    w = cycle_len(gens513(), 13, 6)
    print('X^{5,13}: цикл длины 6 =', w)
    w = cycle_len(gens513(), 13, 4)
    print('X^{5,13}: цикл длины 4 =', w)
    w = cycle_len(gens513(), 13, 3)
    print('X^{5,13}: цикл длины 3 =', w)
    g, nv = girth_bfs(gens135(), 5)
    print('X^{13,5}: гёрс (BFS, N=%d) = %d' % (nv, g))
    w = cycle_len(gens135(), 5, 4)
    print('X^{13,5}: цикл длины 4 =', w)
    w = cycle_len(gens135(), 5, 3)
    print('X^{13,5}: цикл длины 3 =', w)


if __name__ == '__main__':
    main()
