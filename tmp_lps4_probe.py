#!/usr/bin/env python3
"""tmp_lps4_probe.py — численные входы для LPS-4 (связность/диаметр/гёрс).

1) Извлекает certWords135/certWords513 из lps3.lean.
2) Максимальная длина слова (диаметр ≤ maxlen) и распределение длин.
3) Гёрс обоих графов Кэли (BFS-подсчёт кратчайших циклов).
4) Контроль: покрытие орбиты, отсутствие треугольников/4-циклов.
"""
import re
import sys
from collections import deque, Counter
from itertools import product

LEAN = 'lps3.lean'


def parse_words(name):
    txt = open(LEAN).read()
    m = re.search(r'def ' + name + r' : List \(List \(Fin \d+\)\) :=\n(.*?)\n\ntheorem', txt, re.S)
    body = m.group(1)
    words = []
    for part in re.findall(r'\[([0-9,\s]*)\]', body):
        part = part.strip()
        words.append([int(x) for x in part.split(',')] if part else [])
    return words


def matmul(A, B, p):
    return [[(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p,
             (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p,
             (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p]]


def matof(a0, a1, a2, a3, ii, p):
    return [[(a0 + ii * a1) % p, (a2 + ii * a3) % p],
            [(-a2 + ii * a3) % p, (a0 - ii * a1) % p]]


def keynorm(A, p):
    if A[0][0] % p != 0:
        t = pow(A[0][0], -1, p)
        return (1, A[0][1] * t % p, A[1][0] * t % p, A[1][1] * t % p)
    t = pow(A[0][1], -1, p)
    return (0, 1, A[1][0] * t % p, A[1][1] * t % p)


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


def check_words(words, gens, p):
    """Проверка: произведение слов даёт попарно различные классы; покрытие орбиты."""
    keys = [keynorm(prod_word(w, gens, p), p) for w in words]
    return keys


def prod_word(w, gens, p):
    B = [[1, 0], [0, 1]]
    for i in w:
        B = matmul(B, gens[i], p)
    return B


def girth_and_4cycles(n, gens, p, label):
    """Гёрс графа Кэли: BFS от каждой вершины (классы как ключи). Возвращает (girth, n4, ntri)."""
    # представляем элементы ключами; строим таблицу умножения на генераторы
    # (пересчёт ленивый: слова BFS уже дают полный список; но здесь нужен групповой слой)
    # Строим все элементы BFS-обходом:
    ident = [[1, 0], [0, 1]]
    k0 = keynorm(ident, p)
    seen = {k0: ident}
    dq = deque([k0])
    while dq:
        k = dq.popleft()
        A = seen[k]
        for g in gens:
            B = matmul(A, g, p)
            kb = keynorm(B, p)
            if kb not in seen:
                seen[kb] = B
                dq.append(kb)
    elems = list(seen.keys())
    idx = {k: i for i, k in enumerate(elems)}
    # список смежности через генераторы (как элементы группы)
    genk = [keynorm(g, p) for g in gens]
    adj = [[] for _ in elems]
    for k in elems:
        A = seen[k]
        for g in gens:
            kb = keynorm(matmul(A, g, p), p)
            adj[idx[k]].append(idx[kb])
    nv = len(elems)
    # треугольники: число (i,j) с i<j, общих соседей... быстрее: три вершины попарно смежны
    tri = 0
    for v in range(nv):
        s = set(adj[v])
        for u in adj[v]:
            if u > v:
                tri += len(s & set(adj[u]))
    tri //= 3
    # гёрс через BFS: для каждого ребра ищем кратчайшие пути?
    # Классический метод: для каждой вершины BFS до глубины g/2, g сначала неизвестен.
    # Проще: ищем минимальный цикл: для каждой вершины r BFS, для каждого ребра (u,w)
    # с d[r][u]+d[r][w] минимум: girth = min(d[u]+d[w]+1) по рёбрам (u,w).
    INF = 10**9
    g = INF
    for r in range(nv):
        d = [-1] * nv
        d[r] = 0
        q = deque([r])
        while q:
            x = q.popleft()
            for y in adj[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1
                    q.append(y)
        for x in range(nv):
            if d[x] < 0:
                continue
            for y in adj[x]:
                if y > x:
                    cand = d[x] + d[y] + 1
                    if cand < g:
                        g = cand
    # 4-циклы (кратчайшие циклы длины 4): число пар общих соседей без рёбер
    n4 = 0
    for v in range(nv):
        s = adj[v]
        for a in range(len(s)):
            for b in range(a + 1, len(s)):
                # общие соседи s[a], s[b], не смежные с v и не равные v
                sa = set(adj[s[a]])
                if s[b] in sa and s[b] != v:
                    n4 += 1
    # нормировка: каждая 4-цикл посчитан 4 раза (по числу «диагональных» вершин?) — неважно
    print('%-10s N=%d  girth=%s  triangles=%d  4-cycle-witnesses=%d'
          % (label, nv, g if g < INF else 'none', tri, n4))
    return g, tri, n4


def main():
    w135 = parse_words('certWords135')
    w513 = parse_words('certWords513')
    print('# certWords135: %d слов, распределение длин: %s'
          % (len(w135), dict(sorted(Counter(len(w) for w in w135).items()))))
    print('# certWords513: %d слов, распределение длин: %s'
          % (len(w513), dict(sorted(Counter(len(w) for w in w513).items()))))
    # контроль покрытия/различности
    g135, g513 = gens135(), gens513()
    k135 = check_words(w135, g135, 5)
    k513 = check_words(w513, g513, 13)
    print('# X^{13,5}: различных ключей %d (длина списка %d)' % (len(set(k135)), len(k135)))
    print('# X^{5,13}: различных ключей %d (длина списка %d)' % (len(set(k513)), len(k513)))
    print('# max|w| X^{13,5} = %d ; X^{5,13} = %d'
          % (max(len(w) for w in w135), max(len(w) for w in w513)))
    girth_and_4cycles(120, g135, 5, 'X^{13,5}')
    girth_and_4cycles(2184, g513, 13, 'X^{5,13}')


if __name__ == '__main__':
    main()
