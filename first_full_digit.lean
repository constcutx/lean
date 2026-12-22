import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option exponentiation.threshold 5000

-- ============================================================
-- first_full_digit.lean — ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ (07.09, pro_math_prove), РАСШИРЕНИЕ F1:
-- Первая unfolded full-reptend база b = P + g (g — наименьший примитивный
-- корень mod P) содержит цифру P в периоде 1/P при остатке r = P−g+1:
--   ⌊(P+g)(P−g+1)/P⌋ = P
-- при условии g(g−1) < P (численно до 10^6; гипотеза Шанкса g < √P+1).
-- ЯДРО: (P+g)(P−g+1) = P²+P−g(g−1) ⟹ P² ≤ ... < P²+P ⟹ /P = P.
--
-- РАСШИРЕНИЕ (задача F1, ROADMAP_MULTIMACHINE.md блок F; theorems.md §IXc):
--   §1. first_full_digit_k — ОБОБЩЕНИЕ ЯДРА НА ПРОИЗВОЛЬНОЕ k ≥ 1:
--        если (k−1)·P < g·(g−k) ≤ k·P, то цифра P появляется при остатке
--        r = P−g+k (формула пользователя: (P+g)(P−g+k) = P(P+k)−g(g−k),
--        цифра = P+k−⌈g(g−k)/P⌉ = P при ⌈g(g−k)/P⌉ = k).  [first_full_digit_k]
--   §2. orderOf_eq_prime_sub_one — КРИТЕРИЙ ПОЛНОЙ БАЗЫ: b^(P−1) = 1 и для
--        каждого простого q | P−1: b^((P−1)/q) ≠ 1 (в ZMod P) ⟹ ord_P(b) = P−1.
--   §3. СВИДЕТЕЛИ ОСЛАБЛЕННОЙ ВЕРСИИ («для каждого P есть ХОТЯ БЫ ОДНА полная
--        база с цифрой P в периоде 1/P», проверено численно P < 30000):
--        для P ∈ {7, 11, 17, 191, 199, 409, 3001} предъявлена полная
--        unfolded-база b = P+s (s — примитивный корень mod P) с цифрой P
--        при остатке r = P−s+k; ord_P(b)=P−1 доказан в Lean (вычислением
--        b^((P−1)/q) mod P), цифра P — применением first_full_digit_k:
--            P     s  k   b     r    примечание
--            7     3  1   10    5    s = 3 = g (наим. прим. корень), k=1
--            11    2  1   13    10   s = 2 = g, k=1
--            17    3  1   20    15   s = 3 = g, k=1
--            191  19  2  210   174   s = 19 = g, k=2 (ИСКЛЮЧЕНИЕ: k=1 не даёт)
--            199   3  1  202   197   s = 3 = g, k=1
--            409  22  2  431   389   КОНТРПРИМЕР к первой базе: g=21 не даёт
--                                    цифру 409 («дыра» 408→410); s=22 — другой
--                                    примитивный корень, k=2
--            3001 14  1 3015  2988   s = 14 = g, k=1
-- ============================================================

theorem first_full_digit (P g : ℕ) (hg2 : 2 ≤ g) (hgle : g + 1 ≤ P)
    (hgg : g * (g - 1) < P) :
    (P + g) * (P - g + 1) / P = P := by
  have hg1 : 1 ≤ g := by omega
  have hgP : g ≤ P := by omega
  -- тождество в ℤ: (P+g)(P−g+1) = P·(P+1) − g·(g−1)
  have hident_Z : ((P + g) * (P - g + 1) : ℤ)
      = (P : ℤ) * (P + 1) - (g : ℤ) * ((g : ℤ) - 1) := by
    have hcastsub : (P - g + 1 : ℤ) = (P : ℤ) - (g : ℤ) + 1 := by
      omega
    rw [hcastsub]
    ring
  have hgsub : (g : ℤ) * ((g : ℤ) - 1) = (g * (g - 1) : ℕ) := by
    change (g : ℤ) * ((g : ℤ) - (1 : ℕ)) = (g * (g - 1) : ℕ)
    rw [← Nat.cast_sub hg1]
    rw [← Nat.cast_mul]
  rw [hgsub] at hident_Z
  have hPadd : (P : ℤ) * (P + 1) = (P * (P + 1) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [hPadd] at hident_Z
  have hle : g * (g - 1) ≤ P * (P + 1) := by
    calc
      g * (g - 1) ≤ P := le_of_lt hgg
      _ ≤ P * (P + 1) := by
        have hPpos : 1 ≤ P + 1 := by omega
        simpa using Nat.mul_le_mul_left P hPpos
  have hsub' : ((P * (P + 1) : ℕ) : ℤ) - ((g * (g - 1) : ℕ) : ℤ)
      = ((P * (P + 1) - g * (g - 1) : ℕ) : ℤ) := by
    rw [← Nat.cast_sub hle]
  rw [hsub'] at hident_Z
  have hprod : (P + g) * (P - g + 1) = P * (P + 1) - g * (g - 1) := by
    exact_mod_cast hident_Z
  -- левое неравенство: P·P ≤ (P+g)(P−g+1)
  have hleft : P * P ≤ (P + g) * (P - g + 1) := by
    rw [hprod]
    have hsub2 : P * (P + 1) - g * (g - 1) = P * P + (P - g * (g - 1)) := by
      have hPP : P * (P + 1) = P * P + P := by ring
      rw [hPP]
      exact Nat.add_sub_assoc (le_of_lt hgg) (P * P)
    rw [hsub2]
    omega
  -- правое неравенство: (P+g)(P−g+1) < P·(P+1)
  have hright : (P + g) * (P - g + 1) < P * (P + 1) := by
    rw [hprod]
    apply Nat.sub_lt_self
    · have hggpos : 1 ≤ g * (g - 1) := by
        exact Nat.mul_le_mul hg1 (by omega : 1 ≤ g - 1)
      omega
    · exact hle
  -- итог: Nat.div_eq_of_lt_le (lo : k*n ≤ m) (hi : m < (k+1)*n)
  exact Nat.div_eq_of_lt_le (k := P) (n := P) (m := (P + g) * (P - g + 1))
    hleft (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright)

-- ============================================================
-- §1. k-ОБОБЩЕНИЕ ЯДРА (theorems.md §IXc: цифра P в базе P+g при остатке
-- r = P−g+k ⟺ ∃k ≥ 1: (k−1)P < g(g−k) ≤ kP; здесь доказано ⟸).
-- ============================================================

/-- вспомогательный факт: из (k−1)·P < x ≤ k·P следует k·P − x < P
(«хвост» k·P − x — это остаток от деления на P, меньший P). -/
lemma kp_sub_lt {P k x : ℕ} (hk : 1 ≤ k) (hlt : (k - 1) * P < x) (hle : x ≤ k * P) :
    k * P - x < P := by
  have hkP' : k * P = (k - 1) * P + P := by
    have hkm : k = (k - 1) + 1 := by omega
    nth_rw 1 [hkm]
    rw [Nat.add_mul]
    rw [one_mul]
  rw [hkP']
  have hle' : x ≤ (k - 1) * P + P := by
    rw [hkP'] at hle
    exact hle
  omega

/-- ОБОБЩЕНИЕ ЯДРА НА ПРОИЗВОЛЬНОЕ k ≥ 1: если (k−1)·P < g·(g−k) ≤ k·P
(т.е. ⌈g(g−k)/P⌉ = k), то unfolded full-база b = P+g даёт цифру P при остатке
r = P−g+k:  ⌊(P+g)·(P−g+k)/P⌋ = P.
Доказательство: (P+g)(P−g+k) = P(P+k) − g(g−k); условия дают
P² ≤ (P+g)(P−g+k) < P²+P, откуда деление /P равно P. Случай k=1 — это
first_full_digit выше (при g(g−1) < P); k ≥ 2 — «хвосты» (пример: P=191, k=2). -/
theorem first_full_digit_k (P g k : ℕ) (hk1 : 1 ≤ k) (hkg : k ≤ g) (hgP : g ≤ P)
    (hgt : (k - 1) * P < g * (g - k)) (hgge : g * (g - k) ≤ k * P) :
    (P + g) * ((P - g) + k) / P = P := by
  -- тождество в ℤ: (P+g)·((P−g)+k) = P·(P+k) − g·(g−k)
  have hcastsub : ((P - g) + k : ℤ) = (P : ℤ) - (g : ℤ) + (k : ℤ) := by
    omega
  have hident_Z : ((P + g) * ((P - g) + k) : ℤ)
      = (P : ℤ) * ((P : ℤ) + (k : ℤ)) - (g : ℤ) * ((g : ℤ) - (k : ℤ)) := by
    rw [hcastsub]
    ring
  have hgsub : (g : ℤ) * ((g : ℤ) - (k : ℤ)) = (g * (g - k) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub hkg]
  rw [hgsub] at hident_Z
  have hPadd : (P : ℤ) * ((P : ℤ) + (k : ℤ)) = (P * (P + k) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_add]
  rw [hPadd] at hident_Z
  have hle2 : g * (g - k) ≤ P * (P + k) := by
    calc
      g * (g - k) ≤ k * P := hgge
      _ = P * k := by ring
      _ ≤ P * (P + k) := by
        exact Nat.mul_le_mul_left P (by omega : k ≤ P + k)
  have hsub' : ((P * (P + k) : ℕ) : ℤ) - ((g * (g - k) : ℕ) : ℤ)
      = ((P * (P + k) - g * (g - k) : ℕ) : ℤ) := by
    rw [← Nat.cast_sub hle2]
  rw [hsub'] at hident_Z
  have hprod : (P + g) * ((P - g) + k) = P * (P + k) - g * (g - k) := by
    exact_mod_cast hident_Z
  have hPP : P * (P + k) = P * P + P * k := by ring
  have hge : g * (g - k) ≤ P * k := by
    calc g * (g - k) ≤ k * P := hgge
         _ = P * k := by ring
  -- левое неравенство: P·P ≤ (P+g)(P−g+k)
  have hleft : P * P ≤ (P + g) * ((P - g) + k) := by
    rw [hprod]
    rw [hPP]
    rw [Nat.add_sub_assoc hge]
    exact Nat.le_add_right (P * P) (P * k - g * (g - k))
  -- правое неравенство: (P+g)(P−g+k) < P·(P+1)
  have hright : (P + g) * ((P - g) + k) < P * (P + 1) := by
    rw [hprod]
    rw [hPP]
    rw [Nat.add_sub_assoc hge]
    have hsmall : P * k - g * (g - k) < P := by
      have hmain : k * P - g * (g - k) < P := kp_sub_lt hk1 hgt hgge
      rwa [show P * k = k * P by ring]
    have hPP1 : P * (P + 1) = P * P + P := by ring
    rw [hPP1]
    omega
  -- итог: Nat.div_eq_of_lt_le (lo : k*n ≤ m) (hi : m < (k+1)*n)
  exact Nat.div_eq_of_lt_le (k := P) (n := P) (m := (P + g) * ((P - g) + k))
    hleft (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright)

-- ============================================================
-- §2. ПОЛНОТА БАЗЫ (ord_P(b) = P−1): перенос вычислений b^e % p = 1 / ≠ 1
-- (решаются `decide`) в ZMod + критерий порядка.
-- ============================================================

/-- b^e % p = 1 ⟹ (b : ZMod p)^e = 1 (для p > 1) -/
lemma zmod_pow_eq_one_of_mod {p b e : ℕ} (hp : 1 < p) (h : b ^ e % p = 1) :
    (b : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow]
  have hb : ((b ^ e : ℕ) : ZMod p) = ((b ^ e % p : ℕ) : ZMod p) :=
    (ZMod.natCast_mod (b ^ e) p).symm
  rw [hb, h]
  norm_num

/-- b^e % p ≠ 1 ⟹ (b : ZMod p)^e ≠ 1 (для p > 1) -/
lemma zmod_pow_ne_one_of_mod {p b e : ℕ} (hp : 1 < p) (h : b ^ e % p ≠ 1) :
    (b : ZMod p) ^ e ≠ 1 := by
  intro hz
  apply h
  have hc : ((b ^ e : ℕ) : ZMod p) = 1 := by
    simpa [Nat.cast_pow] using hz
  have hc' : ((b ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa using hc
  have hmod := (ZMod.natCast_eq_natCast_iff' (b ^ e) 1 p).mp hc'
  rwa [Nat.mod_eq_of_lt hp] at hmod

/-- unfolded база P+s равна s в ZMod P: ((P+s) : ZMod P) = s -/
lemma zmod_add_self {P s : ℕ} : ((P + s : ℕ) : ZMod P) = (s : ZMod P) := by
  rw [Nat.cast_add]
  simp

/-- q простое, q | p^k ⟹ q | p -/
lemma prime_dvd_of_dvd_pow {p q k : ℕ} (hqp : q.Prime) (h : q ∣ p ^ k) : q ∣ p := by
  induction k with
  | zero =>
      exfalso
      have h1 : q ∣ 1 := by simpa using h
      have hq1 : q ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < 1) h1
      have hq2 : 2 ≤ q := hqp.two_le
      omega
  | succ k ih =>
      rcases (Nat.Prime.dvd_mul hqp).mp (by simpa [pow_succ] using h) with hpk | hp
      · exact ih hpk
      · exact hp

/-- q простое, q | p (p — малое простое) ⟹ q = p -/
lemma eq_prime_of_dvd_prime {p q : ℕ} (hqp : q.Prime) (hp : p.Prime) (h : q ∣ p) : q = p := by
  rcases (Nat.dvd_prime (p := p) (m := q) hp).mp h with hq1 | hq2
  · exact False.elim (Nat.Prime.ne_one hqp hq1)
  · exact hq2

-- малые простые числа (метод: rw [Nat.prime_def_lt]; interval_cases; simp)
lemma prime_two : Nat.Prime 2 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

lemma prime_three : Nat.Prime 3 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

lemma prime_five : Nat.Prime 5 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

lemma prime_eleven : Nat.Prime 11 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

lemma prime_seventeen : Nat.Prime 17 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

lemma prime_nineteen : Nat.Prime 19 := by
  rw [Nat.prime_def_lt]
  constructor
  · norm_num
  · intro d hd hdiv
    interval_cases d <;> simp at hdiv ⊢

-- перечисление простых делителей p−1 для каждого свидетеля:
lemma prime_dvd_6 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 6) : q = 2 ∨ q = 3 := by
  have h : q ∣ 2 * 3 := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h2 | h3
  · left
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · right
    exact eq_prime_of_dvd_prime hqp prime_three h3

lemma prime_dvd_10 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 10) : q = 2 ∨ q = 5 := by
  have h : q ∣ 2 * 5 := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h2 | h5
  · left
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · right
    exact eq_prime_of_dvd_prime hqp prime_five h5

lemma prime_dvd_16 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 16) : q = 2 := by
  have h : q ∣ 2 ^ 4 := by simpa using hqd
  exact eq_prime_of_dvd_prime hqp prime_two (prime_dvd_of_dvd_pow hqp h)

lemma prime_dvd_190 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 190) : q = 2 ∨ q = 5 ∨ q = 19 := by
  have h : q ∣ 2 * (5 * 19) := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h2 | h519
  · left
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · rcases (Nat.Prime.dvd_mul hqp).mp h519 with h5 | h19
    · right; left
      exact eq_prime_of_dvd_prime hqp prime_five h5
    · right; right
      exact eq_prime_of_dvd_prime hqp prime_nineteen h19

lemma prime_dvd_198 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 198) : q = 2 ∨ q = 3 ∨ q = 11 := by
  have h : q ∣ 2 * (3 * (3 * 11)) := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h2 | hrest
  · left
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · rcases (Nat.Prime.dvd_mul hqp).mp hrest with h3a | hrest2
    · right; left
      exact eq_prime_of_dvd_prime hqp prime_three h3a
    · rcases (Nat.Prime.dvd_mul hqp).mp hrest2 with h3b | h11
      · right; left
        exact eq_prime_of_dvd_prime hqp prime_three h3b
      · right; right
        exact eq_prime_of_dvd_prime hqp prime_eleven h11

lemma prime_dvd_408 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 408) : q = 2 ∨ q = 3 ∨ q = 17 := by
  have h : q ∣ 8 * (3 * 17) := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h8 | hrest
  · left
    have h2 : q ∣ 2 := by
      have h8p : q ∣ 2 ^ 3 := by simpa using h8
      exact prime_dvd_of_dvd_pow hqp h8p
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · rcases (Nat.Prime.dvd_mul hqp).mp hrest with h3 | h17
    · right; left
      exact eq_prime_of_dvd_prime hqp prime_three h3
    · right; right
      exact eq_prime_of_dvd_prime hqp prime_seventeen h17

lemma prime_dvd_3000 {q : ℕ} (hqp : q.Prime) (hqd : q ∣ 3000) : q = 2 ∨ q = 3 ∨ q = 5 := by
  have h : q ∣ 8 * (3 * 125) := by simpa using hqd
  rcases (Nat.Prime.dvd_mul hqp).mp h with h8 | hrest
  · left
    have h2 : q ∣ 2 := by
      have h8p : q ∣ 2 ^ 3 := by simpa using h8
      exact prime_dvd_of_dvd_pow hqp h8p
    exact eq_prime_of_dvd_prime hqp prime_two h2
  · rcases (Nat.Prime.dvd_mul hqp).mp hrest with h3 | h125
    · right; left
      exact eq_prime_of_dvd_prime hqp prime_three h3
    · right; right
      have h5 : q ∣ 5 := by
        have h125p : q ∣ 5 ^ 3 := by simpa using h125
        exact prime_dvd_of_dvd_pow hqp h125p
      exact eq_prime_of_dvd_prime hqp prime_five h5

/-- КРИТЕРИЙ ПОЛНОЙ БАЗЫ (для p ≥ 2): если b^(p−1) = 1 и для каждого простого
q | p−1 выполнено b^((p−1)/q) ≠ 1 (в ZMod p), то порядок (b : ZMod p) равен p−1,
т.е. период 1/p в базе b имеет длину p−1 (b — full-reptend база). -/
theorem orderOf_eq_prime_sub_one {p b : ℕ} (hp2 : 2 ≤ p)
    (hb : (b : ZMod p) ^ (p - 1) = 1)
    (hdiv : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 → (b : ZMod p) ^ ((p - 1) / q) ≠ 1) :
    orderOf (b : ZMod p) = p - 1 := by
  have hpm1 : 0 < p - 1 := by omega
  have h1 : orderOf (b : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hb
  apply Nat.dvd_antisymm h1
  by_contra hnot
  let n := orderOf (b : ZMod p)
  have hn1 : n ∣ p - 1 := h1
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn1 hpm1
  have hle : n ≤ p - 1 := Nat.le_of_dvd hpm1 hn1
  have hne : n ≠ p - 1 := by
    intro heq
    apply hnot
    rw [show orderOf (b : ZMod p) = n by rfl, heq]
  have hlt : n < p - 1 := lt_of_le_of_ne hle hne
  -- (p−1)/n ≥ 2 (иначе (p−1)/n = 0 или 1, что противоречит n < p−1)
  have hquot : 1 < (p - 1) / n := by
    by_contra hq
    have hqle : (p - 1) / n ≤ 1 := le_of_not_gt hq
    have hcase : (p - 1) / n = 0 ∨ (p - 1) / n = 1 := by
      rcases (Nat.lt_or_eq_of_le hqle) with hlt0 | heq0
      · left
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt0)
      · right
        exact heq0
    have hdm : (p - 1) / n * n = p - 1 := Nat.div_mul_cancel hn1
    rcases hcase with h0 | h1c
    · have hz : p - 1 = 0 := by
        rw [← hdm, h0]
        simp
      exact (Nat.ne_of_gt hpm1) hz
    · have hpn : n = p - 1 := by
        rw [← hdm, h1c]
        simp
      exact hne hpn
  -- берём простой делитель q числа (p−1)/n
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hquot)
  have hq1 : n * q ∣ p - 1 := (Nat.dvd_div_iff_mul_dvd hn1).mp hqd
  have hq2 : q ∣ p - 1 := by
    rcases hq1 with ⟨t, ht⟩
    refine ⟨n * t, ?_⟩
    rw [ht]
    ring
  have hqpos : 0 < q := Nat.Prime.pos hqp
  have hnq : n ∣ (p - 1) / q := by
    rcases hq1 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : n * q * t = q * (n * t) := by ring
    rw [ht, hmul]
    exact Nat.mul_div_right (n * t) hqpos
  have hpowq : (b : ZMod p) ^ ((p - 1) / q) = 1 :=
    (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p)) (n := (p - 1) / q)).mp hnq
  exact hdiv q hqp hq2 hpowq

-- ============================================================
-- §3. СВИДЕТЕЛИ: для каждого P — digit_P (цифра P), order_P (полнота базы),
-- witness_P (конъюнкция).  b = P+s, r = P−s+k (см. таблицу в шапке).
-- ============================================================

/-! #### P = 7: b = 10 = 7+3 (s=3=g — наименьший примитивный корень mod 7), k=1 -/

theorem digit_7 : (7 + 3) * ((7 - 3) + 1) / 7 = 7 := by
  exact first_full_digit_k 7 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_7_10 : orderOf ((7 + 3 : ℕ) : ZMod 7) = 6 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 7) (b := 3) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 7) (b := 3) (e := 6) (by norm_num)
      (by decide : 3 ^ 6 % 7 = 1)
  · intro q hqp hqd
    rcases prime_dvd_6 hqp hqd with rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 7) (b := 3) (e := 3) (by norm_num)
        (by decide : 3 ^ 3 % 7 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 7) (b := 3) (e := 2) (by norm_num)
        (by decide : 3 ^ 2 % 7 ≠ 1)

theorem witness_7 : orderOf ((10 : ℕ) : ZMod 7) = 6 ∧ (10 * 5) / 7 = 7 := by
  constructor
  · simpa using order_7_10
  · norm_num

/-! #### P = 11: b = 13 = 11+2 (s=2=g — наименьший примитивный корень mod 11), k=1 -/

theorem digit_11 : (11 + 2) * ((11 - 2) + 1) / 11 = 11 := by
  exact first_full_digit_k 11 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_11_13 : orderOf ((11 + 2 : ℕ) : ZMod 11) = 10 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 11) (b := 2) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 11) (b := 2) (e := 10) (by norm_num)
      (by decide : 2 ^ 10 % 11 = 1)
  · intro q hqp hqd
    rcases prime_dvd_10 hqp hqd with rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 11) (b := 2) (e := 5) (by norm_num)
        (by decide : 2 ^ 5 % 11 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 11) (b := 2) (e := 2) (by norm_num)
        (by decide : 2 ^ 2 % 11 ≠ 1)

theorem witness_11 : orderOf ((13 : ℕ) : ZMod 11) = 10 ∧ (13 * 10) / 11 = 11 := by
  constructor
  · simpa using order_11_13
  · norm_num

/-! #### P = 17: b = 20 = 17+3 (s=3=g — наименьший примитивный корень mod 17), k=1 -/

theorem digit_17 : (17 + 3) * ((17 - 3) + 1) / 17 = 17 := by
  exact first_full_digit_k 17 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_17_20 : orderOf ((17 + 3 : ℕ) : ZMod 17) = 16 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 17) (b := 3) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 17) (b := 3) (e := 16) (by norm_num)
      (by decide : 3 ^ 16 % 17 = 1)
  · intro q hqp hqd
    have hq2 : q = 2 := prime_dvd_16 hqp hqd
    rw [hq2]
    exact zmod_pow_ne_one_of_mod (p := 17) (b := 3) (e := 8) (by norm_num)
      (by decide : 3 ^ 8 % 17 ≠ 1)

theorem witness_17 : orderOf ((20 : ℕ) : ZMod 17) = 16 ∧ (20 * 15) / 17 = 17 := by
  constructor
  · simpa using order_17_20
  · norm_num

/-! #### P = 191: b = 210 = 191+19 (s=19=g — наименьший примитивный корень mod 191).
ИСКЛЮЧЕНИЕ: для первой базы k=1 не подходит (19·18 = 342 > 191); k=2:
191 < 19·17 = 323 ≤ 382 = 2·191, цифра 191 при r = 191−19+2 = 174. -/

theorem digit_191 : (191 + 19) * ((191 - 19) + 2) / 191 = 191 := by
  exact first_full_digit_k 191 19 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_191_210 : orderOf ((191 + 19 : ℕ) : ZMod 191) = 190 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 191) (b := 19) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 191) (b := 19) (e := 190) (by norm_num)
      (by decide : 19 ^ 190 % 191 = 1)
  · intro q hqp hqd
    rcases prime_dvd_190 hqp hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 191) (b := 19) (e := 95) (by norm_num)
        (by decide : 19 ^ 95 % 191 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 191) (b := 19) (e := 38) (by norm_num)
        (by decide : 19 ^ 38 % 191 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 191) (b := 19) (e := 10) (by norm_num)
        (by decide : 19 ^ 10 % 191 ≠ 1)

theorem witness_191 : orderOf ((210 : ℕ) : ZMod 191) = 190 ∧ (210 * 174) / 191 = 191 := by
  constructor
  · simpa using order_191_210
  · norm_num

/-! #### P = 199: b = 202 = 199+3 (s=3=g — наименьший примитивный корень mod 199), k=1 -/

theorem digit_199 : (199 + 3) * ((199 - 3) + 1) / 199 = 199 := by
  exact first_full_digit_k 199 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_199_202 : orderOf ((199 + 3 : ℕ) : ZMod 199) = 198 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 199) (b := 3) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 199) (b := 3) (e := 198) (by norm_num)
      (by decide : 3 ^ 198 % 199 = 1)
  · intro q hqp hqd
    rcases prime_dvd_198 hqp hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 199) (b := 3) (e := 99) (by norm_num)
        (by decide : 3 ^ 99 % 199 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 199) (b := 3) (e := 66) (by norm_num)
        (by decide : 3 ^ 66 % 199 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 199) (b := 3) (e := 18) (by norm_num)
        (by decide : 3 ^ 18 % 199 ≠ 1)

theorem witness_199 : orderOf ((202 : ℕ) : ZMod 199) = 198 ∧ (202 * 197) / 199 = 199 := by
  constructor
  · simpa using order_199_202
  · norm_num

/-! #### P = 409: КОНТРПРИМЕР для ПЕРВОЙ базы (theorems.md §IXc): наименьший
примитивный корень g = 21, но 21·20 = 420 > 409 ≥ 399 = 21·19, т.е. для первой
базы 409+21 нет k с (k−1)·409 < 21(21−k) ≤ k·409 — цифра 409 отсутствует
(«дыра» 408 → 410). Ослабленная версия: база b = 431 = 409+22, где 22 —
примитивный корень mod 409 (численно ord=408), k=2: 409 < 22·20 = 440 ≤ 818,
цифра 409 при остатке r = 409−22+2 = 389. -/

theorem digit_409 : (409 + 22) * ((409 - 22) + 2) / 409 = 409 := by
  exact first_full_digit_k 409 22 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_409_431 : orderOf ((409 + 22 : ℕ) : ZMod 409) = 408 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 409) (b := 22) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 409) (b := 22) (e := 408) (by norm_num)
      (by decide : 22 ^ 408 % 409 = 1)
  · intro q hqp hqd
    rcases prime_dvd_408 hqp hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 409) (b := 22) (e := 204) (by norm_num)
        (by decide : 22 ^ 204 % 409 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 409) (b := 22) (e := 136) (by norm_num)
        (by decide : 22 ^ 136 % 409 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 409) (b := 22) (e := 24) (by norm_num)
        (by decide : 22 ^ 24 % 409 ≠ 1)

theorem witness_409 : orderOf ((431 : ℕ) : ZMod 409) = 408 ∧ (431 * 389) / 409 = 409 := by
  constructor
  · simpa using order_409_431
  · norm_num

/-! #### P = 3001: b = 3015 = 3001+14 (s=14=g — наименьший примитивный корень
mod 3001, численно), k=1: 14·13 = 182 < 3001. -/

theorem digit_3001 : (3001 + 14) * ((3001 - 14) + 1) / 3001 = 3001 := by
  exact first_full_digit_k 3001 14 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem order_3001_3015 : orderOf ((3001 + 14 : ℕ) : ZMod 3001) = 3000 := by
  rw [zmod_add_self]
  refine orderOf_eq_prime_sub_one (p := 3001) (b := 14) (by norm_num) ?hb ?hdiv
  · exact zmod_pow_eq_one_of_mod (p := 3001) (b := 14) (e := 3000) (by norm_num)
      (by decide : 14 ^ 3000 % 3001 = 1)
  · intro q hqp hqd
    rcases prime_dvd_3000 hqp hqd with rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_mod (p := 3001) (b := 14) (e := 1500) (by norm_num)
        (by decide : 14 ^ 1500 % 3001 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 3001) (b := 14) (e := 1000) (by norm_num)
        (by decide : 14 ^ 1000 % 3001 ≠ 1)
    · exact zmod_pow_ne_one_of_mod (p := 3001) (b := 14) (e := 600) (by norm_num)
        (by decide : 14 ^ 600 % 3001 ≠ 1)

theorem witness_3001 : orderOf ((3015 : ℕ) : ZMod 3001) = 3000 ∧
    (3015 * 2988) / 3001 = 3001 := by
  constructor
  · simpa using order_3001_3015
  · norm_num

-- ============================================================
-- ОСЛАБЛЕННАЯ ВЕРСИЯ (theorems.md §IXc; задача F1): для КАЖДОГО простого P
-- есть ХОТЯ БЫ ОДНА полная база с цифрой P в периоде 1/P (численно проверено
-- для всех P < 30000). Lean-свидетели: witness_7, witness_11, witness_17,
-- witness_191, witness_199, witness_409, witness_3001:
--   (а) ord_P(b) = P−1 — теоремы order_* (полнота через вычисление
--       b^((P−1)/q) ≢ 1 mod P для простых q | P−1; критерий orderOf_eq_prime_sub_one);
--   (б) цифра P в периоде — теоремы digit_* (применение first_full_digit_k).
-- P = 191 — исключение: цифра P в ПЕРВОЙ базе P+g появляется при k=2, а не k=1.
-- P = 409 — контрпример к первой базе (g=21): берётся другой примитивный
-- корень s=22. ГИПОТЕЗА (не доказана): для любого простого P существует
-- примитивный корень s mod P и k ≥ 1 с (k−1)·P < s(s−k) ≤ k·P; для
-- s = наименьший примитивный корень это верно для всех P < 10^6 (k=1 —
-- «основной случай» g(g−1) < P, см. first_full_digit), кроме P=191 (k=2)
-- и P=409 (нужен другой корень).
-- ============================================================
