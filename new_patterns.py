#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""new_patterns.py — волна 4, численный поиск НОВЫХ закономерностей
full-reptend p ≡ 3 (mod 4), b = 10, p < 50000.

База (известное, проверенное в num_verify.py / x_alt_theorem_proof.md):
  T = p-1 = 2m (m нечётно),  период 1/p: d_0..d_{T-1}, d_i = floor(10 r_i/p)
  X := sum_i d_i (-1)^i = -11 h(-p), h(-p) > 0 нечётно,  sum_i d_i = 9m,
  d_{i+m} = 9 - d_i  (комплемент Миди).

Цель: кандидаты в соотношения «цифры периода <-> арифметика» для проверки
новизны в литературе. ЛЮБАЯ находка — гипотеза (проверить новизну).

Запуск: python3.10 ath/lean/new_patterns.py   (из корня репо)
Вывод: ath/lean/new_patterns_data.txt (+ summary в stdout)
"""
import math
import time
from collections import Counter

import gmpy2

LIM = 50000
B = 10


# ---------- базовые инструменты ----------

def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def prime_factors(n):
    fs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return fs


def is_full_reptend(p, b=10):
    if p <= 2:
        return False
    if pow(b, p - 1, p) != 1:
        return False
    return all(pow(b, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))


def h_legendre(p):
    """h(-p) = -1/p * sum_{a=1}^{p-1} (a/p)*a  (независимо от цифр периода)."""
    s = 0
    for a in range(1, p):
        s += int(gmpy2.jacobi(a, p)) * a
    assert s % p == 0
    return -s // p


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    vx = sum((x - mx) ** 2 for x in xs)
    vy = sum((y - my) ** 2 for y in ys)
    if vx == 0 or vy == 0:
        return 0.0
    cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    return cov / math.sqrt(vx * vy)


def linfit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    vx = sum((x - mx) ** 2 for x in xs)
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / vx
    a = my - b * mx
    res = max(abs(y - (a + b * x)) for x, y in zip(xs, ys))
    return a, b, res


def linfit2(x1, x2, ys):
    """МНК ys = a + b*x1 + c*x2 (без константы в модели; a оценивается)."""
    n = len(ys)
    m1 = sum(x1) / n
    m2 = sum(x2) / n
    my = sum(ys) / n
    c11 = sum((x - m1) ** 2 for x in x1)
    c22 = sum((x - m2) ** 2 for x in x2)
    c12 = sum((a - m1) * (b - m2) for a, b in zip(x1, x2))
    y1 = sum((a - m1) * (b - my) for a, b in zip(x1, ys))
    y2 = sum((a - m2) * (b - my) for a, b in zip(x2, ys))
    det = c11 * c22 - c12 * c12
    if abs(det) < 1e-30:
        return None
    cb = (y1 * c22 - y2 * c12) / det
    cc = (y2 * c11 - y1 * c12) / det
    ca = my - cb * m1 - cc * m2
    res = max(abs(y - (ca + cb * a + cc * b)) for a, b, y in zip(x1, x2, ys))
    return ca, cb, cc, res


def rat_of(x, tol=1e-6, maxden=10000):
    if abs(x - round(x)) < tol:
        return str(int(round(x)))
    sign = 1 if x >= 0 else -1
    x = abs(x)
    h1, k1, h2, k2 = 0, 1, 1, 0
    while k2 <= maxden:
        a = int(x)
        h3, k3 = a * h2 + h1, a * k2 + k1
        if abs(x - h3 / k3) < tol:
            return ("-" if sign < 0 else "") + "%d/%d" % (h3, k3)
        h1, k1, h2, k2 = h2, k2, h3, k3
        if x - a == 0:
            break
        x = 1.0 / (x - a)
    return "%.4g" % (sign * x)


# ---------- признаки по каждому p (ОДИН проход по цифрам) ----------

def features(p):
    """Один проход: считает все скалярные признаки и вычеты блочных величин."""
    T = p - 1
    m = T // 2
    k3 = T // 3          # длина блока при разбиении на 3 (если 3|T)
    has3 = (3 * k3 == T)
    # накопители
    Se = So = 0            # суммы чёт/нечёт позиции
    S1 = S2 = 0            # половины
    Xf = 0                 # знакопеременная по первой половине
    Q = [0, 0, 0, 0]       # классы mod 4
    Q8 = [0] * 8           # классы mod 8
    A = Bv = 0             # чёт/нечёт внутри первой половины
    cnt = Counter()
    H1 = H2 = 0            # цифры >4 по половинам
    He = Ho = 0            # цифры >4 по чёт/нечёт
    sq = sge = 0
    Wi = 0
    # блочные вычеты k=2 (половины как числа): mod 99
    b1m99 = b2m99 = 0
    # блочные вычеты k=3 (если 3|T): суммы блоков mod 9
    sA = sB = sC = 0
    r = 1
    for i in range(T):
        d = (10 * r) // p
        r = (10 * r) % p
        cnt[d] += 1
        sq += d * d
        Wi += i * d
        if i % 2 == 0:
            Se += d
            sge += d * d
        else:
            So += d
            sge -= d * d
        Q[i % 4] += d
        Q8[i % 8] += d
        if d > 4:
            if i < m:
                H1 += 1
            else:
                H2 += 1
            if i % 2 == 0:
                He += 1
            else:
                Ho += 1
        if i < m:
            S1 += d
            Xf += d if i % 2 == 0 else -d
            if i % 2 == 0:
                A += d
            else:
                Bv += d
            b1m99 = (b1m99 * 10 + d) % 99
        else:
            S2 += d
            b2m99 = (b2m99 * 10 + d) % 99
        # блоки k=3
        if has3:
            if i < k3:
                sA += d
            elif i < 2 * k3:
                sB += d
            else:
                sC += d
    X = Se - So
    h = h_legendre(p)
    f = dict(p=p, m=m, h=h, X=X, Se=Se, So=So, S1=S1, S2=S2, Xf=Xf, Q=Q, Q8=Q8,
             A=A, Bv=Bv, c4=cnt[4], c5=cnt[5], H1=H1, H2=H2, He=He, Ho=Ho,
             sq=sq, sge=sge, Wi=Wi, S=S1 + S2, has3=has3,
             bdiff99=(b1m99 - b2m99) % 99, bsum99=(b1m99 + b2m99) % 99,
             sA=sA % 9, sB=sB % 9, sC=sC % 9)
    f["D45"] = f["c4"] - f["c5"]
    return f


# ---------- анализ ----------

def main():
    t0 = time.time()
    ps = [p for p in primes_upto(LIM) if p % 4 == 3 and p > 3 and is_full_reptend(p, B)]
    rows = [features(p) for p in ps]
    L = []
    def W(s=""):
        L.append(str(s))
        print(s)

    W("=" * 100)
    W("full-reptend p ≡ 3 (mod 4), b = 10, p < %d: %d шт, p ∈ [%d, %d]; "
      "h(-p): %d..%d" % (LIM, len(rows), rows[0]["p"], rows[-1]["p"],
                          min(r["h"] for r in rows), max(r["h"] for r in rows)))
    W("время сбора данных: %.1fs" % (time.time() - t0))
    # калибровка
    bad = [r for r in rows if r["X"] != -11 * r["h"]]
    W("калибровка: X == -11*h: %d/%d;  S == 9m: %d/%d;  X == 2*Xf-9: %d/%d" %
      (len(rows) - len(bad), len(rows),
       sum(1 for r in rows if r["S"] == 9 * r["m"]), len(rows),
       sum(1 for r in rows if r["X"] == 2 * r["Xf"] - 9), len(rows)))
    for mod in (7, 11):
        sub = [r for r in rows if r["p"] % 12 == mod]
        hs = [r["h"] for r in sub]
        mu = sum(hs) / len(hs)
        sd = math.sqrt(sum((x - mu) ** 2 for x in hs) / len(hs))
        W("  p ≡ %d (mod 12): %4d шт, h: mean=%6.2f sd=%6.2f max=%d" %
          (mod, len(sub), mu, sd, max(hs)))

    # ---------- ИДЕЯ 1 ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 1: дисбаланс чёт/нечёт позиций (Se, So)")
    W("  Se == (9m-11h)/2 : %d/%d ;  So == (9m+11h)/2 : %d/%d  (точное следствие X,S)" %
      (sum(1 for r in rows if 2 * r["Se"] == 9 * r["m"] - 11 * r["h"]), len(rows),
       sum(1 for r in rows if 2 * r["So"] == 9 * r["m"] + 11 * r["h"]), len(rows)))
    W("  (Se + m) %% 11 == 0 : %d/%d ;  (So + m) %% 11 == 0 : %d/%d   [следствие 2Se ≡ 9m (mod 11)]" %
      (sum(1 for r in rows if (r["Se"] + r["m"]) % 11 == 0), len(rows),
       sum(1 for r in rows if (r["So"] + r["m"]) % 11 == 0), len(rows)))
    # средние по чётным/нечётным позициям: mu_e = Se/m
    mus = [(r["Se"] / r["m"], r["Se"] / r["m"] - (4.5 - 5.5 * r["h"] / r["m"])) for r in rows]
    W("  max |Se/m - (4.5 - 5.5h/m)| = %.3g  (отклонение средней чётной позиции от 4.5 линейно по h)" %
      max(abs(d) for _, d in mus))
    W("  ВЫВОД: линейность средних по чёт/нечёт от h — ТОЧНАЯ, но это переформулировка X-тождества"
      "\n         (Se=(S+X)/2, S=9m). НЕ новость. mod-11 следствие (Se+m)%11==0 тоже элементарно.")

    # ---------- ИДЕЯ 3: классы mod 4 ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 3: суммы по позициям i ≡ 0..3 (mod 4): Q0..Q3")
    fnlist = [("Q0-Q2", lambda r: r["Q"][0] - r["Q"][2]),
              ("Q1-Q3", lambda r: r["Q"][1] - r["Q"][3]),
              ("(Q0+Q1)-(Q2+Q3) [+,+,-,-]", lambda r: (r["Q"][0] + r["Q"][1]) - (r["Q"][2] + r["Q"][3])),
              ("(Q0-Q1)-(Q2-Q3) [+,-,+,-]", lambda r: (r["Q"][0] - r["Q"][1]) - (r["Q"][2] - r["Q"][3])),
              ("Q0-Q1-Q2+Q3", lambda r: r["Q"][0] - r["Q"][1] - r["Q"][2] + r["Q"][3])]
    for name, fn in fnlist:
        xs = [fn(r) for r in rows]
        ys = [r["h"] for r in rows]
        a, b, res = linfit(ys, xs)
        f2 = linfit2([r["m"] for r in rows], ys, xs)
        W("  %-24s r(h)=%7.4f slope(h)=%9.5f int=%8.3f |  регрессия (m,h): max|res|=%9.3f%s" %
          (name, pearson(xs, ys), b, a, f2[3], "   <-- ТОЧНО?" if f2[3] < 0.5 else ""))

    # ---------- ИДЕЯ 5: половины ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 5: S1 (сумма первой половины), Δhalf = S1-S2 = 2S1-9m")
    xs = [r["S1"] for r in rows]
    ys = [r["h"] for r in rows]
    a, b, res = linfit(ys, xs)
    f2 = linfit2([r["m"] for r in rows], ys, xs)
    W("  r(S1,h)=%7.4f; slope=%9.5f; max|res|=%.3f;  регрессия S1~a+b*m+c*h: "
      "a=%8.3f b=%9.6f c=%9.6f max|res|=%9.3f" %
      (pearson(xs, ys), b, res, f2[0], f2[1], f2[2], f2[3]))
    # тот же анализ на подвыборках
    for mod in (7, 11):
        sub = [r for r in rows if r["p"] % 12 == mod]
        f2 = linfit2([r["m"] for r in sub], [r["h"] for r in sub], [r["S1"] for r in sub])
        W("    p≡%d: S1 регрессия: b(m)=%9.6f c(h)=%9.6f max|res|=%9.3f" %
          (mod, f2[1], f2[2], f2[3]))
    # средняя цифра первой половины vs 4.5
    mu1 = sum(r["S1"] / r["m"] for r in rows) / len(rows)
    W("  средняя цифра первой половины: %.6f (n=973);  второй половины: %.6f (=9 - первая)" %
      (mu1, 9 - mu1))

    # ---------- ИДЕЯ 4/8: counts ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 4: счётчики цифр (>4 vs <5 тривиально = m; нетривиальные: D45=c4-c5, H1-H2, He-Ho)")
    W("  H1+H2 == m (комплемент): %d/%d" %
      (sum(1 for r in rows if r["H1"] + r["H2"] == r["m"]), len(rows)))
    for name, key in [("H1-H2", lambda r: r["H1"] - r["H2"]),
                      ("He-Ho", lambda r: r["He"] - r["Ho"]),
                      ("D45=c4-c5", lambda r: r["D45"])]:
        xs = [key(r) for r in rows]
        ys = [r["h"] for r in rows]
        a, b, res = linfit(ys, xs)
        f2 = linfit2([r["m"] for r in rows], ys, xs)
        W("  %-12s r(h)=%7.4f slope=%9.5f int=%7.3f | регрессия (m,h): b=%9.6f c=%9.6f max|res|=%8.3f" %
          (name, pearson(xs, ys), b, a, f2[1], f2[2], f2[3]))
    # D45 против h по mod 12
    for mod in (7, 11):
        sub = [r for r in rows if r["p"] % 12 == mod]
        xs = [r["D45"] for r in sub]
        ys = [r["h"] for r in sub]
        W("    D45, p≡%d (mod 12): r=%7.4f" % (mod, pearson(xs, ys)))
    # counts всех цифр: средние
    W("  средние счётчики c_d (на m цифр половины, т.е. на T цифр):")
    W("    " + " ".join("c%d=%.3f" % (d, sum(r["c%d" % d] for r in rows) / len(rows) if False else
                                       sum((r["c4"] if d == 4 else r["c5"] if d == 5 else 0) for r in rows) / len(rows))
                        for d in [4, 5]))
    # полный счёт: временно посчитаем только c4,c5 есть в f; для остальных — вывод не делаем

    # ---------- ИДЕЯ 6 ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 6: Σd², знакопеременная квадратов, Σ i·d_i")
    for name, key in [("sq=Σd²", "sq"), ("sge=Σ_even d²-Σ_odd d²", "sge"), ("Wi=Σ i·d_i", "Wi")]:
        xs = [r[key] for r in rows]
        ys = [r["h"] for r in rows]
        a, b, res = linfit(ys, xs)
        f2 = linfit2([r["m"] for r in rows], ys, xs)
        W("  %-26s r(h)=%7.4f slope=%10.5f | регрессия (m,h): max|res|=%12.3f%s" %
          (name, pearson(xs, ys), b, f2[3], "   <-- ТОЧНО?" if f2[3] < 0.5 else ""))
    # Σd² ожидание: пары d+(9-d): минимум при d≈4.5...
    W("  примеры (p, Σd², h): " + str([(r["p"], r["sq"], r["h"]) for r in rows[:6]]))

    # ---------- ИДЕЯ 2: блочные ----------
    W("")
    W("=" * 100)
    W("ИДЕЯ 2: блочные (Миди). k=2: B1+B2 ≡ 10^m-1; вычеты B1-B2 mod 99")
    W("  (B1+B2) mod 99 == (10^m-1) mod 99: %d/%d" %
      (sum(1 for r in rows if r["bsum99"] == (pow(10, r["m"], 99) - 1) % 99), len(rows)))
    W("  11 | (B1-B2)  [=(B1-B2) mod 11 == 0]: %d/%d" %
      (sum(1 for r in rows if r["bdiff99"] % 11 == 0), len(rows)))
    W("  ((B1-B2)/11) mod 9 vs h mod 9 (таблица p≡7/11 mod 12 вместе):")
    tab = {}
    for r in rows:
        q = (r["bdiff99"] // 11) % 9 if r["bdiff99"] % 11 == 0 else None
        if q is None:
            continue
        tab.setdefault((q, r["h"] % 9), 0)
        tab[(q, r["h"] % 9)] += 1
    for (q, hm9), n in sorted(tab.items()):
        W("    ((B1-B2)/11 mod 9, h mod 9) = (%d,%d): %d шт" % (q, hm9, n))
    # ожидание: B1-B2 ≡ Σ(2d_i-9)10^{m-1-i} ≡ Σ(2d_i-9)(-1)^i = 2X - 9*Σ(-1)^i = 2X (mod 11)
    W("  теория: B1-B2 ≡ 2X ≡ 0 (mod 11) (10 ≡ -1 mod 11, Σ(-1)^i = 0). Проверка выше.")
    # k=3 (p≡7 mod 12): поциферные суммы блоков mod 9
    sub3 = [r for r in rows if r["has3"]]
    W("  k=3 (p ≡ 7 mod 12, %d шт): поциферные суммы блоков (sA,sB,sC) mod 9" % len(sub3))
    W("  sA+sB+sC ≡ 0 (mod 9): %d/%d  (Σ всех цифр = 9m ≡ 0 mod 9)" %
      (sum(1 for r in sub3 if (r["sA"] + r["sB"] + r["sC"]) % 9 == 0), len(sub3)))
    W("  sA ≡ sB ≡ sC (mod 9)?  %d/%d" %
      (sum(1 for r in sub3 if r["sA"] == r["sB"] == r["sC"]), len(sub3)))
    for nm, fn in [("sA-sB", lambda r: (r["sA"] - r["sB"]) % 9), ("sB-sC", lambda r: (r["sB"] - r["sC"]) % 9)]:
        xs = [fn(r) for r in sub3]
        ys = [r["h"] % 9 for r in sub3]
        dist = sorted(Counter(zip(xs, ys)).items())
        W("  распределение (%s mod 9, h mod 9): %s" % (nm, dist[:30]))

    # ---------- точные тождества: регрессия на (m,h) ----------
    W("")
    W("=" * 100)
    W("ПОИСК ТОЧНЫХ ТОЖДЕСТВ: линейные функционалы цифр vs (m, h), max|res|≈0 => кандидат")
    cands = [("S1", lambda r: r["S1"]), ("S2", lambda r: r["S2"]),
             ("Xf", lambda r: r["Xf"]),
             ("A (чёт 1-й пол.)", lambda r: r["A"]),
             ("B (нечёт 1-й пол.)", lambda r: r["Bv"]),
             ("Q0", lambda r: r["Q"][0]), ("Q1", lambda r: r["Q"][1]),
             ("Q2", lambda r: r["Q"][2]), ("Q3", lambda r: r["Q"][3]),
             ("Q8[0]", lambda r: r["Q8"][0]), ("Q8[1]", lambda r: r["Q8"][1]),
             ("Q8[2]", lambda r: r["Q8"][2]), ("Q8[3]", lambda r: r["Q8"][3]),
             ("Q8[4]", lambda r: r["Q8"][4]), ("Q8[5]", lambda r: r["Q8"][5]),
             ("Q8[6]", lambda r: r["Q8"][6]), ("Q8[7]", lambda r: r["Q8"][7]),
             ("H1", lambda r: r["H1"]), ("He", lambda r: r["He"]),
             ("c4", lambda r: r["c4"]), ("c5", lambda r: r["c5"]),
             ("W1(++--)", lambda r: (r["Q"][0] + r["Q"][1]) - (r["Q"][2] + r["Q"][3]))]
    for name, fn in cands:
        f2 = linfit2([r["m"] for r in rows], [r["h"] for r in rows], [fn(r) for r in rows])
        flag = "  <== ТОЧНОЕ ЛИН. ТОЖДЕСТВО (кандидат!)" if f2[3] < 0.5 else ""
        W("  %-20s a=%10.4f b(m)=%10.6f c(h)=%10.6f  max|res|=%9.3f%s" %
          (name, f2[0], f2[1], f2[2], f2[3], flag))
        # вывод рациональных коэффициентов при точном тождестве
        if f2[3] < 0.5:
            W("      -> V = %s*m + %s*h + %s  (рациональные приближения)" %
              (rat_of(f2[1]), rat_of(f2[2]), rat_of(f2[0])))

    W("")
    W("time %.1fs" % (time.time() - t0))
    with open("ath/lean/new_patterns_data.txt", "w") as f:
        f.write("\n".join(str(x) for x in L))
    print("[записан ath/lean/new_patterns_data.txt]")


if __name__ == "__main__":
    main()
