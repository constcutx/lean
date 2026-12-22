#!/usr/bin/env python3
"""g26_m23_check.py — проверка ИСПРАВЛЕННЫХ формул (8)/(9) работы
K. Girstmair, "Mean values and variances of the digits of 1/p", arXiv:2606.29930,
для m = 2, 3 (l = ord_p(b) = (p-1)/2^m), где характеры chi_r порядка 2^r
(r = 1,2,3) КОМПЛЕКСНЫЕ (chi_2 порядка 4, chi_3 порядка 8).

Проверяемые утверждения (Theorems 1-2 статьи; исправления G6, см. g26_check_report.md):
  (9)  chi_m нечётный (p ≡ 2^m+1 mod 2^{m+1}):  T_m = (b-1)^2 * B_{chi_m}   [степень ²]
  (8)  ИСПРАВЛЕННАЯ (сопряжённая) версия — ПОЛНАЯ (обе потерянные черты):
       T_r = 2b * Σ_{d|b} (χ̄_r(d)/φ(d)) * Σ_{ψ∈X^-_d} ψ̄(p) * B_{chi_r ψ} * B_{ψ̄}
       (a) черта над ψ(p)·B_ψ потеряна при наборе (нашёл G6 на m=1);
       (b) черта над χ_r(d) — вторая потерянная черта: при комплексных χ_r(d)
           (r = 2,3) нужна χ̄_r(d); для вещественных χ_r(d) (χ1, и все χ_r(d) в
           выборке m=1) версии совпадают — поэтому G6 её не видел.
       Буквально-печатная (без обеих черт) даёт ОШИБКУ (см. run_lit_demo).
  (6)  T = (T0 + T1)/2^m + [T2]_0/2^{m-1} + ... + [T_m]_0/2,
       [·]_0 = коэффициент при ζ^0 в степенном базисе {1, ζ, ..., ζ^{2^{r-1}-1}}
       поля Q(ζ_{2^r})  (для r=1 это тождество; для r=2 это Re в базисе (1,i)).
  (7)  T0 = 2b·s(p,b) + (b-1)(2bp-p-3b+3)/6,  s(p,b) — сумма Дедекинда.

Двухуровневая проверка на каждом p:
  A) T_r по ОПРЕДЕЛЕНИЮ (телескоп по интервалам I_{b,k}: T_r = Σ k²·(t_{r,k+1}-t_{r,k}),
     t_{r,k} = Σ_{1≤n<kp/b} chi_r(n)) сравнивается с (8)-значением (r = 1..m-1 и r = m
     при chi_m чётном) и с (9)-значением (r = m, chi_m нечётный) — ПОЛНЫМИ
     циклотомическими значениями в Q(ζ_{2^m}), не только проекцией [·]_0.
  B) (6): T_формула против прямого T = Σ цифр² периода (длинное деление).
  C) буквальная (неисправленная) (8) — демонстрация, что она даёт ошибку.
  D) Теорема 1 (S) — побочный контроль.
Дополнительно проверена базовая лемма-источник (аналог (27)/(6) Szmidt–Urbanowicz–
Zagier) t_{r,d,l} = Σ_{1≤n<lp/d}χ_r(n) = −(χ̄_r(d)/φ(d))·Σ_{ψ∈X^-_d} ψ̄(lp)·B_{χ_rψ}
(8/8 на p=241 при g=7 и g=46, r=1,2,3; полный текст SUZ см. downloads/classnos/
suz_fulltext.txt, формула (6) там).

Точная арифметика: целые/Fraction; значения в Q(ζ_{2^m}) как списки длины 2^{m-1}
коэффициентов (ζ^{2^{m-1}} = -1). b = 10, 12; m = 2: p < 10^4 (все подходящие);
m = 3: нечётная ветка p < 5·10^4 (все) + чётная ветка p < 10^5 (все); якоря p = 1609, 601.
"""
import itertools
import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))

# ------------------------------------------------------------------ решето / порядок
def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if b[i]]

def spf_sieve(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def factor_distinct(n, SPF):
    fs = []
    while n > 1:
        q = SPF[n]
        fs.append(q)
        while n % q == 0:
            n //= q
    return fs

def order(b, p, fac):
    o = p - 1
    for q in set(fac):
        while o % q == 0 and pow(b, o // q, p) == 1:
            o //= q
    return o

def primitive_root(p, fac):
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    return None

# ------------------------------------------------- циклотомическая арифметика Q(ζ_n)
# n = 2^m, N = n/2, базис {1, ζ, ..., ζ^{N-1}}, соотношение ζ^N = -1.
def zvec(N, e, sgn=1):
    """ζ^e (e — целое, приводится по mod 2N) со знаком sgn: список int длины N."""
    e %= (2 * N)
    q, r = divmod(e, N)
    v = [0] * N
    v[r] = sgn if q == 0 else -sgn
    return v

def cadd(a, b):
    return [x + y for x, y in zip(a, b)]

def csub(a, b):
    return [x - y for x, y in zip(a, b)]

def cmul(N, a, b):
    out = [0] * N
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    t = i + j
                    q, r = divmod(t, N)
                    out[r] += ai * bj if q == 0 else -ai * bj
    return out

def cscale(a, s):
    return [x * s for x in a]

def cconj(N, a):
    """сопряжение: conj(ζ^j) = ζ^{-j} = -ζ^{N-j} (j>=1); conj(a[0]) = a[0]."""
    out = [0] * N
    out[0] = a[0]
    for j in range(1, N):
        out[j] = -a[N - j]
    return out

def cfrac(a):
    return [Fraction(x) for x in a]

def cshift(N, a, e, sgn=1):
    """умножение на sgn·ζ^e: компонента j → j+e (с обёрткой через ζ^N = -1)."""
    out = [0] * N
    for j, x in enumerate(a):
        if x:
            t = j + e
            q, r = divmod(t, N)
            out[r] += sgn * x if q == 0 else -sgn * x
    return out

def root_conj(N, s, e):
    """сопряжение значения (−1)^s·ζ^e → (s', e')."""
    if e == 0:
        return s, 0
    return (1 - s) % 2, N - e          # conj(ζ^e) = ζ^{2N-e} = -ζ^{N-e}

# ----------------------------------------------------------------- характеры mod d
def units_mod(d):
    return [u for u in range(1, d) if math.gcd(u, d) == 1]

def cmul_val(N, s1, e1, s2, e2):
    """перемножить значения (−1)^s·ζ^e → (s, e)."""
    t = e1 + e2
    q, r = divmod(t, N)
    return (s1 + s2 + q) % 2, r

def small_chars(d, N):
    """все характеры mod d (значения ±1, ±i ⊂ Q(ζ_n)): список dict unit -> (s,e).
    i = ζ^{N/2} (n >= 4; N = 2^{m-1} чётно при m >= 2)."""
    U = units_mod(d)
    if not U:
        return []
    cands = [(0, 0), (1, 0), (0, N // 2), (1, N // 2)]   # 1, -1, i, -i
    out = []
    for vals in itertools.product(cands, repeat=len(U)):
        tab = {U[i]: vals[i] for i in range(len(U))}
        if tab[1] != (0, 0):
            continue
        ok = True
        for u in U:
            for v in U:
                w = (u * v) % d
                if cmul_val(N, tab[u][0], tab[u][1], tab[v][0], tab[v][1]) != tab[w]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(tab)
    return out

def odd_chars(d, N):
    """X^-_d: нечётные характеры mod d (χ(−1 mod d) = −1)."""
    return [tab for tab in small_chars(d, N) if tab[d - 1] == (1, 0)]

# ------------------------------------------------------------------ сумма Дедекинда
def dedekind_s(p, b):
    tot = Fraction(0)
    for k in range(1, b):
        tot += (Fraction(k, b) - Fraction(1, 2)) * (Fraction((p * k) % b, b) - Fraction(1, 2))
    return tot

def T0_formula(p, b):
    return 2 * b * dedekind_s(p, b) + Fraction((b - 1) * (2 * b * p - p - 3 * b + 3), 6)

# ------------------------------------------------------------------ длинное деление
def digits_ST(p, b, l):
    r = 1
    S = 0
    T = 0
    for _ in range(l):
        rn = (r * b) % p
        c = (r * b - rn) // p
        S += c
        T += c * c
        r = rn
    assert r == 1, 'период не замкнулся'
    return S, T


# ================================================================ класс «прогон на p»
class PCase:
    """Все вычисления для одного p (m, b фиксированы). n = 2^m, N = 2^{m-1}."""
    def __init__(self, m, b, p, g):
        self.m, self.b, self.p = m, b, p
        self.N = 1 << (m - 1)          # 2^{m-1} — размер базиса Q(ζ_{2^m})
        self.g = g
        self.divs = [d for d in range(1, b + 1) if b % d == 0]
        self.oddc = {d: odd_chars(d, self.N) for d in self.divs}
        self.oddc = {d: oc for d, oc in self.oddc.items() if oc}
        self._cache = {}
        # numpy-таблицы χ_r (для быстрых сумм B_{χψ})
        self._np = {}
        for r in range(1, m + 1):
            exp, sgn = self.chi_lists(r)
            ea = np.array(exp, dtype=np.int64)
            sa = np.array(sgn, dtype=np.int64)
            self._np[r] = (ea, sa)

    # ---------- χ_r mod p: значения — корни из единицы ±ζ^e (r = 1..m) ----------
    def chi_lists(self, r):
        """(exp, sgn): списки длины p: χ_r(k) = (−1)^{sgn[k]}·ζ^{exp[k]};
        для k ≡ 0 (mod p): exp[k] = −1 (значение 0)."""
        key = ('chi', r)
        if key in self._cache:
            return self._cache[key]
        p, g, m, N = self.p, self.g, self.m, self.N
        mul = 1 << (m - r)                  # 2^{m-r}: χ_r(g^j) = ζ_n^{j·2^{m-r}}
        exp = [-1] * p
        sgn = [0] * p
        cur = 1
        e = 0
        for _ in range(p - 1):              # j = 0..p-2, cur = g^j
            q, rr = divmod(e, N)
            exp[cur] = rr
            sgn[cur] = 1 if q else 0
            cur = (cur * g) % p
            e = (e + mul) % (2 * N)
        self._cache[key] = (exp, sgn)
        return exp, sgn

    def chi_at(self, r, k):
        """χ_r(k) (gcd(k,p)=1) как int-вектор."""
        exp, sgn = self.chi_lists(r)
        e = exp[k % self.p]
        if e < 0:
            return [0] * self.N
        return zvec(self.N, e, -1 if sgn[k % self.p] else 1)

    def chi_root_at(self, r, k):
        """χ_r(k) как (s,e) или (0,−1) если χ=0."""
        exp, sgn = self.chi_lists(r)
        e = exp[k % self.p]
        if e < 0:
            return (0, -1)
        return (sgn[k % self.p], e)

    # ---------- характеры mod d ----------
    def psi_at_root(self, tab, d, k):
        """ψ(k) как (s,e); если (k,d)≠1 — (0,−1)."""
        if math.gcd(k, d) != 1:
            return (0, -1)
        return tab[k % d]

    # ---------- B_ψ = (1/d) Σ_{k=1}^{d-1} k ψ(k) ----------
    def B_psi(self, tab, d):
        key = ('Bpsi', id(tab), d)
        if key in self._cache:
            return self._cache[key]
        acc = [0] * self.N
        for k in range(1, d):
            if math.gcd(k, d) == 1:
                s, e = tab[k]
                acc = cadd(acc, zvec(self.N, e, -k if s else k))
        out = [Fraction(x, d) for x in acc]
        self._cache[key] = out
        return out

    # ---------- B_{χ_r ψ} = (1/(dp)) Σ_{k=1}^{dp-1} k·χ_r(k)·ψ(k) ----------
    def B_chipsi(self, r, tab, d):
        key = ('Bc', r, id(tab), d)
        if key in self._cache:
            return self._cache[key]
        p, N = self.p, self.N
        ea, sa = self._np[r]
        acc = [0] * N
        u = np.arange(p, dtype=np.int64)
        for c in units_mod(d):
            s, e = tab[c]
            k = c + d * u
            v = k % p
            sign = 1 - 2 * sa[v]            # +1/-1 по значению χ_r
            W = [0] * N
            for ej in range(N):
                W[ej] = int(np.sum(k * sign * (ea[v] == ej)))
            acc = cadd(acc, cshift(N, W, e, -1 if s else 1))   # ψ(c)·W
        out = [Fraction(x, d * p) for x in acc]
        self._cache[key] = out
        return out

    # ---------- B_{χ_r} = (1/p) Σ_{k=1}^{p-1} k·χ_r(k) ----------
    def B_chim(self, r):
        key = ('Bm', r)
        if key in self._cache:
            return self._cache[key]
        p, N = self.p, self.N
        exp, sgn = self.chi_lists(r)
        acc = [0] * N
        for k in range(1, p):
            e = exp[k]
            if e < 0:
                continue
            acc[e] += k if sgn[k] == 0 else -k
        out = [Fraction(x, p) for x in acc]
        self._cache[key] = out
        return out

    # ---------- T_r по определению (телескоп по интервалам I_{b,k}) ----------
    def T_def(self, r):
        key = ('Tdef', r)
        if key in self._cache:
            return self._cache[key]
        p, b, N = self.p, self.b, self.N
        exp, sgn = self.chi_lists(r)
        pref = [[0] * N]                    # pref[t] = Σ_{1≤n≤t} χ_r(n), t = 0..p-1
        acc = [0] * N
        for n in range(1, p):
            e = exp[n]
            if e >= 0:
                acc[e] += 1 if sgn[n] == 0 else -1
            pref.append(acc[:])
        tot = [0] * N
        prev = [0] * N                      # t_{r,b,0} = 0
        for k in range(b):                  # вклад k²·(t_{k+1} − t_k)
            cur = pref[((k + 1) * p - 1) // b]
            tot = cadd(tot, cscale(csub(cur, prev), k * k))
            prev = cur
        self._cache[key] = tot
        return tot

    # ---------- T_r по формуле (8) ----------
    def T_formula8(self, r, corrected=True):
        """(8) ИСПРАВЛЕННАЯ (обе потерянные черты):
           2b·Σ_{d|b} χ̄_r(d)/φ(d)·Σ_{ψ∈X^-_d} ψ̄(p)·B_{χ_rψ}·B_{ψ̄}
        или буквально-печатная χ_r(d)·ψ(p)·B_{χ_rψ}·B_ψ (corrected=False).
        Возвращает Fraction-вектор."""
        key = ('T8', r, corrected)
        if key in self._cache:
            return self._cache[key]
        p, b, N = self.p, self.b, self.N
        acc = [Fraction(0)] * N
        for d, psilist in self.oddc.items():
            sd, ed = self.chi_root_at(r, d)     # χ_r(d)
            if ed < 0:
                continue
            if corrected:
                sd, ed = root_conj(N, sd, ed)   # χ̄_r(d)
            ph = len(units_mod(d))
            inner = [Fraction(0)] * N
            for tab in psilist:
                Bc = self.B_chipsi(r, tab, d)          # B_{χ_rψ} (по определению)
                Bpsi = self.B_psi(tab, d)              # B_ψ
                s, e = self.psi_at_root(tab, d, p)     # ψ(p)
                if corrected:
                    Bb = cconj(N, Bpsi)                # B_{ψ̄}
                    sc, ec = root_conj(N, s, e)        # ψ̄(p)
                else:
                    Bb = Bpsi
                    sc, ec = s, e
                prod = cmul(N, Bc, Bb)                 # B_{χψ}·B_{ψ̄}
                prod = cshift(N, prod, ec, -1 if sc else 1)   # ·ψ̄(p) (или ψ(p))
                inner = cadd(inner, prod)
            # (χ̄_r(d) или χ_r(d))/φ(d)
            scaled = cshift(N, inner, ed, -1 if sd else 1)
            for j in range(N):
                acc[j] += Fraction(scaled[j], ph)
        out = [x * (2 * b) for x in acc]
        self._cache[key] = out
        return out

    def b0(self, v):
        """[v]_0 — коэффициент при ζ^0 в степенном базисе."""
        return v[0]


def check_case(m, b, p, g):
    """Полная проверка одного p. Возвращает словарь результатов."""
    l = (p - 1) >> m
    S, T = digits_ST(p, b, l)
    pc = PCase(m, b, p, g)
    chi_m_odd = (p % 2 ** (m + 1)) == (2 ** m + 1)     # p ≡ 2^m+1 mod 2^{m+1}
    res = {'p': p, 'b': b, 'm': m, 'S': S, 'T': T, 'odd_branch': chi_m_odd, 'pc': pc}
    res['T0'] = T0_formula(p, b)
    Bm = pc.B_chim(m)
    res['Bm'] = Bm
    res['Bm0'] = pc.b0(Bm)
    for r in range(1, m + 1):
        Td = pc.T_def(r)
        T8c = pc.T_formula8(r, corrected=True)
        T8l = pc.T_formula8(r, corrected=False)
        res['Td_%d' % r] = Td
        res['T8c_%d' % r] = T8c
        res['T8l_%d' % r] = T8l
        res['ok8_%d' % r] = (T8c == cfrac(Td))
        res['ok8l_%d' % r] = (T8l == cfrac(Td))
        if r == m and chi_m_odd:
            T9 = cscale(Bm, (b - 1) ** 2)              # (9): (b−1)²·B_{χ_m}
            res['T9'] = T9
            res['ok9'] = (T9 == cfrac(Td))
    # (6): T = (T0 + T1)/2^m + [T2]_0/2^{m-1} + ... + [T_m]_0/2
    #      значения: r=1..m-1 из (8); r=m: (8) при χ_m чётном, (9) при χ_m нечётном
    t1 = res['T8c_1'][0]
    Tf = (res['T0'] + t1) / 2 ** m
    for r in range(2, m + 1):
        if r == m and chi_m_odd:
            src = res['T9']                  # (9): (b−1)²·B_{χ_m}
        else:
            src = res['T8c_%d' % r]
        Tf += src[0] / 2 ** (m - r + 1)
    res['Tf'] = Tf
    res['ok_T'] = (Tf == T)
    # буквальная (8) в (6) — демонстрация ошибки печатной версии (для r=m при χ_m
    # нечётном в обеих сборках используется (9): спору подлежит только (8))
    t1l = res['T8l_1'][0]
    Tfl = (res['T0'] + t1l) / 2 ** m
    for r in range(2, m + 1):
        if r == m and chi_m_odd:
            src = res['T9']
        else:
            src = res['T8l_%d' % r]
        Tfl += src[0] / 2 ** (m - r + 1)
    res['Tfl'] = Tfl
    res['ok_T_lit'] = (Tfl == T)
    # теорема 1 (S)
    S0form = Fraction((b - 1) * (p - 1), 2 ** (m + 1))
    if chi_m_odd:
        Sf = S0form + (b - 1) * pc.b0(Bm) / 2
    else:
        Sf = S0form
    res['Sf'] = Sf
    res['ok_S'] = (Sf == S)
    return res


# ------------------------------------------------------------------ форматирование
def fq(x):
    """Fraction -> кратко."""
    if isinstance(x, Fraction):
        return str(x.numerator) if x.denominator == 1 else '%d/%d' % (x.numerator, x.denominator)
    return str(x)

def fmt_cyc(v, N, real_ok=False):
    """циклотомический Fraction-вектор -> строка (N = 2 или 4)."""
    if N == 2:
        re, im = v[0], v[1]
        if im == 0:
            return fq(re)
        return '%s %s %s·i' % (fq(re), '+' if im > 0 else '−', fq(abs(im)))
    if N == 4:
        names = ['', 'ζ', '·i', '·ζ³']      # ζ = e^{2πi/8}: ζ² = i, ζ³
        parts = []
        for j, x in enumerate(v):
            if x:
                parts.append('%s%s' % (fq(x), names[j] if j else ''))
        return ' + '.join(parts) if parts else '0'
    return ','.join(fq(x) for x in v)


def run_anchors(P):
    """Якоря статьи: p=1609 (b=10), p=601 (b=12), m=3, χ3 нечётный."""
    P('=' * 100)
    P('ЯКОРЯ СТАТЬИ (m=3, нечётная ветка): p=1609 (b=10), p=601 (b=12)')
    expect = {1609: dict(b=10, T1=504, T2=(240, 408), T30=-1863, T0=45804, T=4917,
                         Bm='−23 −3ζ −25ζ² −3ζ³', Bm0=-23, S=801),
              601: dict(b=12, T1=584, T2=(296, 80), T30=-1815, T0=25300, T=2402,
                        Bm0=-15, S=330)}
    for p in (1609, 601):
        b = expect[p]['b']
        fac = factor_distinct(p - 1, SPF)
        assert primitive_root(p, fac) == 7 or all(pow(7, (p - 1) // q, p) != 1 for q in set(fac))
        res = check_case(3, b, p, 7)
        pc = res['pc']
        N = pc.N
        P('p=%d b=%d:  S=%d (статья %d) %s;  T=%d (статья %d) %s'
          % (p, b, res['S'], expect[p]['S'], 'OK' if res['S'] == expect[p]['S'] else 'FAIL',
             res['T'], expect[p]['T'], 'OK' if res['T'] == expect[p]['T'] else 'FAIL'))
        # (8)/(9) значения по r
        for r in (1, 2, 3):
            ok8 = res['ok8_%d' % r]
            P('  r=%d: T_r(8испр) = %s' % (r, fmt_cyc(res['T8c_%d' % r], N)))
            P('        T_r(опред) = %s   → (8) совпало: %s' % (fmt_cyc(cfrac(res['Td_%d' % r]), N), ok8))
            P('        T_r(букв.) = %s   → буквальная совпала: %s'
              % (fmt_cyc(res['T8l_%d' % r], N), res['ok8l_%d' % r]))
        if res['odd_branch']:
            P('  (9): T_3 = (b−1)²·B_{χ3} = %s   (опр.) совпало: %s;  [T_3]_0 = %s (статья %s)'
              % (fmt_cyc(res['T9'], N), res['ok9'], res['T9'][0],
                 expect[p]['T30'] if p in expect else '?'))
            P('       B_{χ3} = %s;  [B_{χ3}]_0 = %s (статья %s)'
              % (fmt_cyc(res['Bm'], N), res['Bm0'], expect[p].get('Bm0')))
        P('  T0 = %s (статья %d);  (6): T = %s == %d? %s;  (6) с БУКВАЛЬНОЙ (8): %s == %d? %s'
          % (res['T0'], expect[p]['T0'], res['Tf'], res['T'], res['ok_T'],
             res['Tfl'], res['T'], res['ok_T_lit']))
        if p == 1609 and b == 10:
            # проверим числа из §2 статьи: B_{ψ5}, B_{cψ5} (опечатка (1+i)), B_{χ1ψ5}
            psi5 = pc.oddc[5][0]
            Bpsi5 = pc.B_psi(psi5, 5)
            P('  B_{ψ5} = %s   (статья: (−3−i)/5)' % fmt_cyc(Bpsi5, N))
            for tab in pc.oddc[10]:
                if all(tab[u] == psi5[u % 5] for u in units_mod(10)):
                    Bc = pc.B_psi(tab, 10)
                    one = [Fraction(1)] + [Fraction(0)] * (N - 1)
                    one_minus_i = csub(one, zvec(N, N // 2))      # 1 − i
                    P('  B_{cψ5} = %s;  (1−i)·B_{ψ5} = %s   [в статье ошибочно (1+i)·B_{ψ5}]'
                      % (fmt_cyc(Bc, N), fmt_cyc(cmul(N, one_minus_i, Bpsi5), N)))
            Bc1 = pc.B_chipsi(1, psi5, 5)
            P('  B_{χ1ψ5} = %s   (статья: 22+18i)' % fmt_cyc(Bc1, N))
        # прямые сверки с числами статьи для [T_r]_0 / T_r
        if p == 1609:
            ok = (res['T8c_1'] == [Fraction(504)] + [Fraction(0)] * (N - 1)
                  and res['T8c_2'] == [Fraction(240), Fraction(0), Fraction(408), Fraction(0)][:N])
            P('  T1(8)=504? %s;  T2(8)=240+408i? %s  (значение %s)'
              % ('OK' if res['T8c_1'][0] == 504 else 'FAIL',
                 'OK' if ok else 'FAIL', fmt_cyc(res['T8c_2'], N)))
        if p == 601:
            ok = (res['T8c_1'] == [Fraction(584)] + [Fraction(0)] * (N - 1)
                  and res['T8c_2'] == [Fraction(296), Fraction(0), Fraction(80), Fraction(0)][:N])
            P('  T1(8)=584? %s;  T2(8)=296+80i? %s  (значение %s)'
              % ('OK' if res['T8c_1'][0] == 584 else 'FAIL',
                 'OK' if ok else 'FAIL', fmt_cyc(res['T8c_2'], N)))
    P('')


# ================================================================ массовый прогон
def run_full(P):
    P('=' * 100)
    P('МАССОВЫЙ ПРОГОН: исправленные (8),(9) и (6); m=2,3; b=10,12')
    grand = {'p': 0, 'ok8': 0, 'ok9': 0, 'okT': 0, 'okS': 0, 'bad': []}
    for (m, b, limA, limB) in [(2, 10, 10_000, 10_000), (2, 12, 10_000, 10_000),
                               (3, 10, 50_000, 100_000), (3, 12, 50_000, 100_000)]:
        oddps, evenps = [], []
        for p in PRIMES:
            if p <= b or b % p == 0 or p < 2 ** m + 1:
                continue
            fac = factor_distinct(p - 1, SPF)
            o = order(b, p, fac)
            if (o << m) != p - 1:
                continue
            r8 = p % 2 ** (m + 1)
            if r8 == 2 ** m + 1 and p < limA:
                oddps.append(p)
            elif r8 == 1 and p < limB:
                evenps.append(p)
        P('-' * 100)
        P('m=%d b=%d:  χ_m нечётный (p≡2^m+1): %d p < %d;  χ_m чётный (p≡1): %d p < %d'
          % (m, b, len(oddps), limA, len(evenps), limB))
        st = {'p': 0, 'ok8': 0, 'n8': 0, 'ok9': 0, 'okT': 0, 'okS': 0,
              'lit_fail': 0, 'lit_same': 0}
        n9 = 0
        first_rows = []
        for p in oddps + evenps:
            fac = factor_distinct(p - 1, SPF)
            g = primitive_root(p, fac)
            res = check_case(m, b, p, g)
            st['p'] += 1
            chi_m_odd = res['odd_branch']
            ok_all = True
            for r in range(1, m + 1):
                if r < m or not chi_m_odd:      # (8) применима: r=1..m-1 всегда, r=m при χ_m чётном
                    st['n8'] += 1
                    if res['ok8_%d' % r]:
                        st['ok8'] += 1
                    else:
                        ok_all = False
                        grand['bad'].append(('ok8', m, b, p, r))
            if chi_m_odd:
                n9 += 1
                if res['ok9']:
                    st['ok9'] += 1
                else:
                    ok_all = False
                    grand['bad'].append(('ok9', m, b, p))
            if res['ok_T']:
                st['okT'] += 1
            else:
                ok_all = False
                grand['bad'].append(('okT', m, b, p, str(res['Tf'])))
            if res['ok_S']:
                st['okS'] += 1
            else:
                ok_all = False
                grand['bad'].append(('okS', m, b, p))
            if res['ok_T_lit'] == res['ok_T']:
                st['lit_same'] += 1
            else:
                st['lit_fail'] += 1     # буквальная (печатная) (8) даёт ДРУГОЙ T
            if len(first_rows) < 8:
                rdet = ' | '.join(
                    'r%d:[T]=%s%s' % (r, res['T8c_%d' % r][0],
                                      '' if (res['ok8_%d' % r] if (r < m or not chi_m_odd) else res['ok9'])
                                      else '!!')
                    for r in range(1, m + 1))
                if chi_m_odd:
                    rdet += ' | r%d(9):[T]=%s%s' % (m, res['T9'][0],
                                                    'OK' if res['ok9'] else '!!')
                first_rows.append('p=%5d %s %s T0=%s T(6)=%s T=%d %s | %s'
                                  % (p, 'неч' if chi_m_odd else 'чёт', rdet,
                                     fq(res['T0']), fq(res['Tf']), res['T'],
                                     'OK' if res['ok_T'] else 'FAIL', 'S-ok' if res['ok_S'] else 'S-FAIL'))
        for row in first_rows:
            P('   ' + row)
        P('  ИТОГ m=%d b=%d: p=%d; (8): T_r==T_r(опр.) %d/%d; (9) r=m: %d/%d; '
          '(6): T==T_прям %d/%d; S: %d/%d; букв.(8) дала другой T: %d/%d'
          % (m, b, st['p'], st['ok8'], st['n8'], st['ok9'], n9,
             st['okT'], st['p'], st['okS'], st['p'],
             st['lit_fail'], st['p']))
        grand['p'] += st['p']
        grand['ok8'] += st['ok8']
        grand['n8'] = grand.get('n8', 0) + st['n8']
        grand['ok9'] += st['ok9']
        grand['n9'] = grand.get('n9', 0) + n9
        grand['okT'] += st['okT']
        grand['okS'] += st['okS']
        grand['lit_fail'] = grand.get('lit_fail', 0) + st['lit_fail']
    P('=' * 100)
    P('ВСЕГО: p=%d; (8): %d/%d; (9): %d/%d; (6): T==T_прям %d/%d; S: %d/%d; '
      'буквальная (8) дала другой T: %d/%d'
      % (grand['p'], grand['ok8'], grand.get('n8', 0), grand['ok9'], grand.get('n9', 0),
         grand['okT'], grand['p'], grand['okS'], grand['p'],
         grand.get('lit_fail', 0), grand['p']))
    if grand['bad']:
        P('НАРУШЕНИЯ (%d):' % len(grand['bad']))
        for x in grand['bad'][:20]:
            P('   ', x)
    else:
        P('НАРУШЕНИЙ НЕТ')


# ================================================================ демонстрация ошибки буквальной (8)
def run_lit_demo(P):
    P('=' * 100)
    P('ДЕМОНСТРАЦИЯ: буквальная (печатная) (8)  [χ_r(d)·ψ(p)·B_{χψ}·B_ψ] даёт ошибку;')
    P('исправленная  [χ̄_r(d)·ψ̄(p)·B_{χψ}·B_{ψ̄}] совпадает с определением.')
    P('([T_r]_0 — компонента ζ^0; T_букв — (6) со значениями буквальной (8))')
    for (m, b, L) in [(2, 10, 10_000), (3, 10, 100_000), (3, 12, 100_000)]:
        cols = []
        for p in PRIMES:
            if p <= b or b % p == 0:
                continue
            fac = factor_distinct(p - 1, SPF)
            o = order(b, p, fac)
            if (o << m) != p - 1:
                continue
            if p >= L:
                continue
            g0 = primitive_root(p, fac)
            res = check_case(m, b, p, g0)
            if res['ok_T_lit'] == res['ok_T']:
                continue            # буквальная == исправленная (χ_r(d), ψ вещественны)
            cols.append(res)
            if len(cols) >= 5:
                break
        if not cols:
            continue
        P('-' * 90)
        P('m=%d b=%d (примеры, где буквальная (8) отличается):' % (m, b))
        for res in cols:
            N = res['pc'].N
            parts = []
            for r in range(1, m + 1):
                okc = res['ok8_%d' % r]
                okl = res['ok8l_%d' % r]
                if okl == okc:
                    continue
                parts.append('r=%d: [T]_0 испр=%s букв=%s (опр=%s)'
                             % (r, res['T8c_%d' % r][0], res['T8l_%d' % r][0],
                                res['Td_%d' % r][0]))
            P('  p=%5d %s | %s' % (res['p'], 'неч' if res['odd_branch'] else 'чёт',
                                   '; '.join(parts)))
            P('        T(6) испр = %s == %d ? %s ;  T(6) букв = %s == %d ? %s'
              % (fq(res['Tf']), res['T'], res['ok_T'], fq(res['Tfl']), res['T'],
                 res['ok_T_lit']))
    P('')


if __name__ == '__main__':
    LIMIT = 100_000
    PRIMES = sieve(LIMIT)
    SPF = spf_sieve(LIMIT)
    t0 = time.time()
    lines = []
    def P(*a):
        s = ' '.join(str(x) for x in a)
        print(s)
        lines.append(s)
    args = set(sys.argv[1:])
    if 'full' not in args:
        run_anchors(P)
    if 'anchors' not in args:
        run_full(P)
    if 'nodemo' not in args:
        run_lit_demo(P)
    P('Время: %.1f c' % (time.time() - t0))
    with open(os.path.join(HERE, 'g26_m23_check_out.txt'), 'w') as f:
        f.write('\n'.join(lines))
