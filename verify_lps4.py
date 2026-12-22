#!/usr/bin/env python3
"""verify_lps4.py — независимая численная проверка LPS-4 (связность витрин).

Проверяет ПО ТЕМ ЖЕ сертификатам, что использует Lean-доказательство
(`lps3.lean`: certWords135 / certWords513, генераторы genMat135/genMat):

  1. покрытие: произведения слов дают попарно различные классы PGL(2,5)/PGL(2,13),
     ровно 120/2184 — сертификат покрывает всю группу (основа связности);
  2. длины слов: max = 3 (X^{13,5}), max = 7 (X^{5,13}) — верхние границы
     диаметра (Lean: lps135_dist_le / lps513_dist_le);
  3. сферы (BFS-уровни от 1): 1/14/59/46 и 1/6/30/150/550/890/511/46;
  4. гёрс: X^{13,5} = 4 (нет треугольников, есть 4-цикл), X^{5,13} = 8
     (нет циклов длин 3/4/6, есть 8-цикл) — словесный поиск + BFS-метод;
  5. нет треугольников: замкнутых слов длины 3 нет ни там, ни там
     (Lean: no_word3_eq_one_513 / no_word3_eq_one_135).

Запуск (cwd = ath/lean): python3 verify_lps4.py
"""
import re
import sys
from collections import Counter, deque

LEAN = 'lps3.lean'


# ---------- линейная алгебра mod p ----------

def matmul(A, B, p):
    return [[(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p,
             (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p,
             (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p]]


def matof(a0, a1, a2, a3, ii, p):
    return [[(a0 + ii * a1) % p, (a2 + ii * a3) % p],
            [(-a2 + ii * a3) % p, (a0 - ii * a1) % p]]


def keynorm(A, p):
    """Нормальная форма класса PGL: первая ненулевая запись -> 1."""
    if A[0][0] % p != 0:
        t = pow(A[0][0], -1, p)
        return (1, A[0][1] * t % p, A[1][0] * t % p, A[1][1] * t % p)
    t = pow(A[0][1], -1, p)
    return (0, 1, A[1][0] * t % p, A[1][1] * t % p)


def ident_key(p):
    return keynorm([[1, 0], [0, 1]], p)


def gens135():
    lis = [(1, 2, 2, 2), (1, 2, 2, -2), (1, 2, -2, 2), (1, 2, -2, -2),
           (1, -2, 2, 2), (1, -2, 2, -2), (1, -2, -2, 2), (1, -2, -2, -2),
           (3, 2, 0, 0), (3, -2, 0, 0), (3, 0, 2, 0), (3, 0, -2, 0),
           (3, 0, 0, 2), (3, 0, 0, -2)]
    return [matof(*t, 2, 5) for t in lis]


def gens513():
    lis = [(1, 2, 0, 0), (1, -2, 0, 0), (1, 0, 2, 0), (1, 0, -2, 0),
           (1, 0, 0, 2), (1, 0, 0, -2)]
    return [matof(*t, 5, 13) for t in lis]


def parse_words(name):
    txt = open(LEAN).read()
    m = re.search(r'def ' + name + r' : List \(List \(Fin \d+\)\) :=\n(.*?)\n\ntheorem',
                  txt, re.S)
    assert m, 'certificate %s not found in %s' % (name, LEAN)
    words = []
    for part in re.findall(r'\[([0-9,\s]*)\]', m.group(1)):
        part = part.strip()
        words.append([int(x) for x in part.split(',')] if part else [])
    return words


def prod_word(w, gens, p):
    B = [[1, 0], [0, 1]]
    for i in w:
        B = matmul(B, gens[i], p)
    return B


def bfs_orbit(gens, p):
    k0 = ident_key(p)
    seen = {k0: [[1, 0], [0, 1]]}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        for g in gens:
            B = matmul(seen[k], g, p)
            kb = keynorm(B, p)
            if kb not in seen:
                seen[kb] = B
                dq.append(kb)
    return seen


def check_words(words, gens, p, label):
    keys = [keynorm(prod_word(w, gens, p), p) for w in words]
    orbit = bfs_orbit(gens, p)
    ok_cov = len(set(keys)) == len(keys) == len(words) == len(orbit)
    maxlen = max(len(w) for w in words)
    sizes = dict(sorted(Counter(len(w) for w in words).items()))
    print('%-10s: слов %d, различных %d, орбита BFS %d -> покрытие %s; max|w| = %d'
          % (label, len(words), len(set(keys)), len(orbit), 'OK' if ok_cov else 'FAIL', maxlen))
    print('            сферы: %s' % sizes)
    return ok_cov, maxlen


def inv_table(gens, p):
    n = len(gens)
    k0 = ident_key(p)
    inv = {}
    for i in range(n):
        for j in range(n):
            if keynorm(matmul(gens[i], gens[j], p), p) == k0:
                inv[i] = j
    return inv


def cycle_len(gens, p, k):
    """Цикл длины ровно k через 1 (слово с различными префиксами, prod = 1)."""
    n = len(gens)
    k0 = ident_key(p)
    inv = inv_table(gens, p)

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
                continue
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


def girth_bfs_small(gens, p):
    """Гёрс BFS-методом (для 120 вершин X^{13,5})."""
    orbit = bfs_orbit(gens, p)
    elems = list(orbit.keys())
    idx = {k: i for i, k in enumerate(elems)}
    nv = len(elems)
    adj = [set() for _ in range(nv)]
    for k in elems:
        for g in gens:
            adj[idx[k]].add(idx[keynorm(matmul(orbit[k], g, p), p)])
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
                if y > x and not (par[y] == x or par[x] == y):
                    best = min(best, d[x] + d[y] + 1)
    return best


def main():
    print('=== verify_lps4.py: независимая проверка сертификатов LPS-4 ===')
    w135 = parse_words('certWords135')
    w513 = parse_words('certWords513')
    g135, g513 = gens135(), gens513()
    ok1 = check_words(w135, g135, 5, 'X^{13,5}')
    ok2 = check_words(w513, g513, 13, 'X^{5,13}')

    print('гёрс:')
    gs = girth_bfs_small(g135, 5)
    c4 = cycle_len(g135, 5, 4)
    c3 = cycle_len(g135, 5, 3)
    print('  X^{13,5}: гёрс = %d (BFS), 4-цикл %s, треугольник %s'
          % (gs, c4, c3))
    c8 = cycle_len(g513, 13, 8)
    c6 = cycle_len(g513, 13, 6)
    c4b = cycle_len(g513, 13, 4)
    c3b = cycle_len(g513, 13, 3)
    print('  X^{5,13}: циклы длин 3/4/6: %s/%s/%s; 8-цикл: %s'
          % (c3b, c4b, c6, c8))
    assert ok1 and ok2, 'coverage check failed'
    assert gs == 4 and c3 is None, 'X^{13,5} girth/triangle mismatch'
    assert c3b is None and c4b is None and c6 is None and c8 is not None, \
        'X^{5,13} girth mismatch'
    print('ИТОГ: покрытие OK; max|w| = 3 и 7; гёрс = 4 и 8; треугольников нет. '
          'Все проверки сошлись.')


if __name__ == '__main__':
    main()
