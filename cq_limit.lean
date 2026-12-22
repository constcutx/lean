/-
================================================================================
cq_limit.lean — CQ-LIMIT (LEANIFY №59):  Σ_{q ≤ Q} c_q(n)/q = Σ_{d | n} M(Q/d)
================================================================================

ЗАДАЧА (двухслойная).
Слой 1 (конечная форма, формализуется полностью):
    Σ_{q=1}^{Q} c_q(n)/q = Σ_{d | n} M(Q/d),   M(x) = Σ_{m ≤ x} μ(m)/m,
для ВСЕХ Q и n ≥ 1.  Здесь c_q(n) — сумма Рамануджана (форма Клюйвера,
RamanujanSums2.ramanujanSum, файл ath/lean/ramanujan_sums2.lean):
    c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d).
Слой 2 (предел, PNT-зависимость; в Lean НЕ формализуется, но сформулирован
условно, см. §7):  предел Σ_{q ≤ Q} c_q(n)/q → 0 при n ≥ 1 равносилен
    Σ_{m ≤ x} μ(m)/m → 0,
что классически эквивалентно теореме о распределении простых чисел (PNT).

ВАЖНОЕ УТОЧНЕНИЕ ОБОЗНАЧЕНИЙ (проверено численно, см. отчёт).
В постановке написано «M(x) = Σ_{m ≤ x} μ(m)» — это классическая функция
Мертенса.  Но в тождестве ИМЕННО С ДЕЛЕНИЕМ на q правильный объект — сумма
Σ μ(m)/m, а не Σ μ(m): уже при Q = 2, n = 1 имеем Σ_{q≤2} c_q(1)/q =
μ(1) + μ(2)/2 = 1/2, тогда как Σ_{d|1} M(2/d) = μ(1)+μ(2) = 0.  Поэтому:
  * `mertensSum x = Σ_{m ≤ x} μ(m)/m` — стоит в конечном тождестве (§5);
  * `mertensFun x = Σ_{m ≤ x} μ(m)`  — классическая M; с ней верен компаньон
    без деления на q (доказан в §5 как `sum_ramanujanSum_eq_mertensFun`):
        Σ_{q ≤ Q} c_q(n) = Σ_{d | n} d·M(Q/d),   M(x) = Σ_{m ≤ x} μ(m).

СЛУЧАЙ n = 0.  c_q(0) = φ(q), поэтому левая часть Σ_{q≤Q} φ(q)/q. Формально
(§6): Σ_{q≤Q} c_q(0)/q = Σ_{d ∈ [1,Q]} M(Q/d)  (делители нуля — все натуральные),
а предел равен +∞ (это НЕ PNT: φ(q)/q ≥ 1/q и гармонический ряд расходится;
в Lean не формализуем — вынесено в комментарий).

ЗАПРЕЩЁННЫЕ ПРИЁМЫ: sorry / axiom / native_decide / admit / unsafe — нет.
Разрешён только ядерный `decide` (для конечных множеств-витрин).

СОСТАВ (файл): def mertensSum, mertensFun, termQ, termM, pairL, pairR;
§2 точечное разложение; §3 переиндексация делителей; §4 generic-леммы
сравнения сумм; §5 ГЛАВНАЯ ТЕОРЕМА + компаньон Мертенса + n = 1; §6 n = 0;
§7 условные предельные теоремы (гипотеза = PNT-эквивалент); §8 витрины.
================================================================================
-/
import Mathlib
import ramanujan_sums2

noncomputable section

open Finset Nat
open Filter
open scoped ArithmeticFunction.Moebius BigOperators

namespace CqLimit

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Слагаемое «ряда Мертенса»: μ(m)/m. -/
def termM (m : ℕ) : ℚ := (μ m : ℚ) / (m : ℚ)

/-- Слагаемое левой части: μ(q/d)/(q/d). -/
def termQ (q d : ℕ) : ℚ := (μ (q / d) : ℚ) / ((q / d : ℕ) : ℚ)

/-- Частичная сумма Σ_{m ≤ x} μ(m)/m (ℚ-значная). Именно она стоит в
конечном тождестве для Σ c_q(n)/q; её стремление к 0 — PNT-эквивалент (§7). -/
def mertensSum (x : ℕ) : ℚ := ∑ m ∈ Finset.Icc 1 x, termM m

/-- Классическая функция Мертенса M(x) = Σ_{m ≤ x} μ(m) (ℤ-значная).
Верна компаньон-теорема без 1/q: Σ_{q≤Q} c_q(n) = Σ_{d|n} d·M(Q/d). -/
def mertensFun (x : ℕ) : ℤ := ∑ m ∈ Finset.Icc 1 x, μ m

/-- Пары (q,d): 1 ≤ q ≤ Q, d | gcd(q,n) — область суммирования левой части. -/
def pairL (Q n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)).filter (fun p => p.2 ∣ Nat.gcd p.1 n)

/-- Пары (d,m): d | n, 1 ≤ m ≤ Q/d (эквивалентно d | n, 1 ≤ m, d·m ≤ Q) —
область суммирования правой части. -/
def pairR (Q n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 * p.2 ≤ Q)

-- ============================================================
-- §2. ТОЧЕЧНОЕ РАЗЛОЖЕНИЕ (Клюйвер для дроби c_q(n)/q)
-- ============================================================

/-- Ядро выкладки: при q ≥ 1
    c_q(n)/q = Σ_{d | gcd(q,n)} μ(q/d)/(q/d).
Каждое слагаемое Клюйвера d·μ(q/d) после деления на q = d·(q/d) даёт
μ(q/d)/(q/d). -/
theorem ramanujanSum_div_cast (q n : ℕ) (hq : 0 < q) :
    (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ)
      = ∑ d ∈ (Nat.gcd q n).divisors, termQ q d := by
  have hcast : (RamanujanSums2.ramanujanSum q n : ℚ)
      = ∑ d ∈ (Nat.gcd q n).divisors, (d : ℚ) * (μ (q / d) : ℚ) := by
    simp only [RamanujanSums2.ramanujanSum]
    push_cast
    rfl
  rw [hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvdgcd : d ∣ Nat.gcd q n := (Nat.mem_divisors.mp hd).1
  have hgpos : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hq
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvdgcd hgpos
  have hdq : d ∣ q := hdvdgcd.trans (Nat.gcd_dvd_left q n)
  have hqeq : (q : ℚ) = (d : ℚ) * ((q / d : ℕ) : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdq]
  rw [hqeq, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hdpos.ne'), termQ]

-- ============================================================
-- §3. ПЕРЕИНДЕКСАЦИЯ ДЕЛИТЕЛЕЙ (вспомогательные леммы о Finset)
-- ============================================================

/-- Делители gcd(q,n) при 1 ≤ q ≤ Q — это в точности элементы [1,Q],
делящие gcd(q,n). -/
theorem divisors_gcd_eq_filter_Icc (Q n q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
    (Nat.gcd q n).divisors = (Finset.Icc 1 Q).filter (fun d => d ∣ Nat.gcd q n) := by
  have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  have hgpos : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_left n hqpos
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hdvd, _⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hgpos
    have hdle : d ≤ Nat.gcd q n := Nat.le_of_dvd hgpos hdvd
    exact ⟨⟨hdpos, le_trans hdle (le_trans (Nat.gcd_le_left n hqpos) hqQ)⟩, hdvd⟩
  · rintro ⟨⟨_, _⟩, hdvd⟩
    exact ⟨hdvd, hgpos.ne'⟩

/-- Для d ≥ 1: m ≤ Q/d ⟺ m ∈ [1,Q] и d·m ≤ Q. -/
theorem Icc_div_eq_filter_mul (Q d : ℕ) (hd : 0 < d) :
    Finset.Icc 1 (Q / d) = (Finset.Icc 1 Q).filter (fun m => d * m ≤ Q) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨hm1, hm2⟩
    have hdm : d * m ≤ Q := by
      have h := (Nat.le_div_iff_mul_le hd).mp hm2
      simpa [mul_comm] using h
    exact ⟨⟨hm1, le_trans hm2 (Nat.div_le_self Q d)⟩, hdm⟩
  · rintro ⟨⟨hm1, _⟩, hdm⟩
    refine ⟨hm1, ?_⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hdm)

/-- [1,0] = ∅ и частичная сумма в нуле равна нулю. -/
theorem Icc_one_zero : (Finset.Icc 1 0 : Finset ℕ) = ∅ :=
  Finset.Icc_eq_empty_iff.mpr (by decide)

theorem mertensSum_zero : mertensSum 0 = 0 := by
  simp [mertensSum]

-- ============================================================
-- §4. GENERIC-ЛЕММЫ: ПЕРЕХОД К СУММАМ ПО ПАРАМ
-- ============================================================

/-- Двойная сумма по q ∈ [1,Q] и d | gcd(q,n) переписывается как сумма по
парам (q,d) ∈ pairL Q n. -/
theorem sum_Icc_divisors_eq_sum_pairL {M : Type*} [AddCommMonoid M]
    (Q n : ℕ) (F : ℕ → ℕ → M) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ (Nat.gcd q n).divisors, F q d)
      = ∑ p ∈ pairL Q n, F p.1 p.2 := by
  have h2 : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ (Nat.gcd q n).divisors, F q d)
      = ∑ q ∈ Finset.Icc 1 Q,
          ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => d ∣ Nat.gcd q n), F q d := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [divisors_gcd_eq_filter_Icc Q n q hq]
  have h3 : (∑ q ∈ Finset.Icc 1 Q,
        ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => d ∣ Nat.gcd q n), F q d)
      = ∑ q ∈ Finset.Icc 1 Q,
          ∑ d ∈ Finset.Icc 1 Q, (if d ∣ Nat.gcd q n then F q d else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter (p := fun d => d ∣ Nat.gcd q n) (f := fun d => F q d)]
  have h4 : (∑ q ∈ Finset.Icc 1 Q,
        ∑ d ∈ Finset.Icc 1 Q, (if d ∣ Nat.gcd q n then F q d else 0))
      = ∑ p ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
          (if p.2 ∣ Nat.gcd p.1 n then F p.1 p.2 else 0) := by
    rw [Finset.sum_product]
  have h5 : (∑ p ∈ (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q),
        (if p.2 ∣ Nat.gcd p.1 n then F p.1 p.2 else 0))
      = ∑ p ∈ pairL Q n, F p.1 p.2 := by
    rw [pairL]
    simp only [Finset.sum_filter]
  exact h2.trans (h3.trans (h4.trans h5))

/-- Двойная сумма по d | n и m ∈ [1, Q/d] переписывается как сумма по парам
(d,m) ∈ pairR Q n. -/
theorem sum_divisors_Icc_eq_sum_pairR {M : Type*} [AddCommMonoid M]
    (Q n : ℕ) (G : ℕ → ℕ → M) :
    (∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 (Q / d), G d m)
      = ∑ p ∈ pairR Q n, G p.1 p.2 := by
  have h2 : (∑ d ∈ n.divisors, ∑ m ∈ Finset.Icc 1 (Q / d), G d m)
      = ∑ d ∈ n.divisors,
          ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d * m ≤ Q), G d m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Icc_div_eq_filter_mul Q d (Nat.pos_of_mem_divisors hd)]
  have h3 : (∑ d ∈ n.divisors,
        ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => d * m ≤ Q), G d m)
      = ∑ p ∈ n.divisors ×ˢ Finset.Icc 1 Q,
          (if p.1 * p.2 ≤ Q then G p.1 p.2 else 0) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter (p := fun m => d * m ≤ Q) (f := fun m => G d m)]
  have h4 : (∑ p ∈ n.divisors ×ˢ Finset.Icc 1 Q,
        (if p.1 * p.2 ≤ Q then G p.1 p.2 else 0))
      = ∑ p ∈ pairR Q n, G p.1 p.2 := by
    rw [pairR]
    simp only [Finset.sum_filter]
  exact h2.trans (h3.trans h4)

-- ============================================================
-- §5. БИЕКЦИЯ ПАР И ГЛАВНАЯ ТЕОРЕМА
-- ============================================================

/-- Биекция областей суммирования: (q,d) ↦ (d, q/d). Обратное: (d,m) ↦ (d·m, d).
Тождество значений: F(q,d) = G(d, q/d). -/
theorem sum_pairL_eq_sum_pairR {M : Type*} [AddCommMonoid M] (Q n : ℕ) (hn : n ≠ 0)
    (F G : ℕ → ℕ → M) (hFG : ∀ p ∈ pairL Q n, F p.1 p.2 = G p.2 (p.1 / p.2)) :
    (∑ p ∈ pairL Q n, F p.1 p.2) = ∑ p ∈ pairR Q n, G p.1 p.2 := by
  unfold pairL pairR
  refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
  · -- образ лежит справа
    intro p hp
    obtain ⟨hpS, hpdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    have hp1pos : 0 < p.1 := (Finset.mem_Icc.mp hp1).1
    have hp2pos : 0 < p.2 := (Finset.mem_Icc.mp hp2).1
    have hp2dvdn : p.2 ∣ n := hpdvd.trans (Nat.gcd_dvd_right p.1 n)
    have hp2dvdq : p.2 ∣ p.1 := hpdvd.trans (Nat.gcd_dvd_left p.1 n)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨hp2dvdn, hn⟩
    · exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hp1pos hp2dvdq) hp2pos,
          le_trans (Nat.div_le_self p.1 p.2) (Finset.mem_Icc.mp hp1).2⟩
    · calc p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp2dvdq
        _ ≤ Q := (Finset.mem_Icc.mp hp1).2
  · -- инъективность
    intro p hp p' hp' h
    have hp2dvdq : p.2 ∣ p.1 := (Finset.mem_filter.mp hp).2.trans (Nat.gcd_dvd_left p.1 n)
    have hp2'dvdq : p'.2 ∣ p'.1 :=
      (Finset.mem_filter.mp hp').2.trans (Nat.gcd_dvd_left p'.1 n)
    simp only [Prod.mk.injEq] at h
    obtain ⟨h2, hdiv⟩ := h
    have h1 : p.1 = p'.1 := by
      calc p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hp2dvdq).symm
        _ = p'.2 * (p'.1 / p'.2) := by rw [← hdiv, ← h2]
        _ = p'.1 := Nat.mul_div_cancel' hp2'dvdq
    exact Prod.ext h1 h2
  · -- сюръективность
    intro b hb
    obtain ⟨hbS, hbmul⟩ := Finset.mem_filter.mp hb
    obtain ⟨hbd, hbm⟩ := Finset.mem_product.mp hbS
    have hdvd : b.1 ∣ n := (Nat.mem_divisors.mp hbd).1
    have hdpos : 0 < b.1 := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
    have hbm1 : 1 ≤ b.2 := (Finset.mem_Icc.mp hbm).1
    refine ⟨(b.1 * b.2, b.1), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hdpos (by omega), hbmul⟩
      · exact Finset.mem_Icc.mpr ⟨hdpos, Nat.le_mul_of_pos_right b.1 (by omega) |>.trans
          hbmul⟩
      · exact Nat.dvd_gcd (dvd_mul_right b.1 b.2) hdvd
    · exact Prod.ext rfl (Nat.mul_div_cancel_left b.2 hdpos)
  · -- сохранение слагаемого
    intro p hp
    exact hFG p hp

/-- ГЛАВНАЯ ТЕОРЕМА (конечная форма, слой 1) для n ≥ 1:
    Σ_{q ≤ Q} c_q(n)/q = Σ_{d | n} M(Q/d),   M(x) = Σ_{m ≤ x} μ(m)/m.
Доказательство: точечное разложение Клюйвера + биекция (q,d) ↦ (d, q/d). -/
theorem sum_ramanujanSum_div_eq_mertensSum (Q n : ℕ) (hn : n ≠ 0) :
    (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ))
      = ∑ d ∈ n.divisors, mertensSum (Q / d) := by
  have h1 : (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ))
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ (Nat.gcd q n).divisors, termQ q d := by
    refine Finset.sum_congr rfl fun q hq => ?_
    exact ramanujanSum_div_cast q n (Finset.mem_Icc.mp hq).1
  have h3 : (∑ d ∈ n.divisors, mertensSum (Q / d)) = ∑ p ∈ pairR Q n, termM p.2 := by
    have h := sum_divisors_Icc_eq_sum_pairR Q n (fun _ m => termM m)
    simpa only [mertensSum] using h
  rw [h1]
  refine (sum_Icc_divisors_eq_sum_pairL Q n termQ).trans ?_
  refine (sum_pairL_eq_sum_pairR Q n hn termQ (fun _ m => termM m)
    (fun p _ => rfl)).trans ?_
  rw [h3]

/-- КОМПАНЬОН (классическая функция Мертенса M(x) = Σ_{m ≤ x} μ(m)):
    Σ_{q ≤ Q} c_q(n) = Σ_{d | n} d·M(Q/d),   n ≥ 1.
Именно эта форма отвечает обозначению «M = Σ μ(m)» из постановки (без 1/q). -/
theorem sum_ramanujanSum_eq_mertensFun (Q n : ℕ) (hn : n ≠ 0) :
    (∑ q ∈ Finset.Icc 1 Q, RamanujanSums2.ramanujanSum q n)
      = ∑ d ∈ n.divisors, (d : ℤ) * mertensFun (Q / d) := by
  have h1 : (∑ q ∈ Finset.Icc 1 Q, RamanujanSums2.ramanujanSum q n)
      = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * μ (q / d) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [RamanujanSums2.ramanujanSum]
  have h3 : (∑ d ∈ n.divisors, (d : ℤ) * mertensFun (Q / d))
      = ∑ p ∈ pairR Q n, (p.1 : ℤ) * μ p.2 := by
    have h := sum_divisors_Icc_eq_sum_pairR Q n (fun d m => (d : ℤ) * μ m)
    simpa only [mertensFun, Finset.mul_sum] using h
  rw [h1]
  refine (sum_Icc_divisors_eq_sum_pairL Q n (fun q d => (d : ℤ) * μ (q / d))).trans ?_
  refine (sum_pairL_eq_sum_pairR Q n hn (fun q d => (d : ℤ) * μ (q / d))
    (fun d m => (d : ℤ) * μ m) (fun p _ => rfl)).trans ?_
  rw [h3]

/-- Частный случай n = 1: слева буквально Σ_{q ≤ Q} μ(q)/q, т.е. mertensSum Q
(правая часть: делители 1 — это {1}). -/
theorem sum_one_eq_mertensSum (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q 1 : ℚ) / (q : ℚ))
      = mertensSum Q := by
  rw [sum_ramanujanSum_div_eq_mertensSum Q 1 one_ne_zero, Nat.divisors_one]
  simp [mertensSum]

/-- Независимая перезапись n = 1 через c_q(1) = μ(q) (без главной теоремы). -/
theorem sum_one_eq_sum_termM (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q 1 : ℚ) / (q : ℚ))
      = ∑ q ∈ Finset.Icc 1 Q, termM q := by
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [RamanujanSums2.ramanujanSum_one_right]
  rfl

-- ============================================================
-- §6. СЛУЧАЙ n = 0 (конечная форма; предел +∞ — в комментарии)
-- ============================================================

/-- Случай n = 0. Так как c_q(0) = φ(q) (полная сумма), а «делители нуля» —
все натуральные числа, конечная форма принимает вид
    Σ_{q ≤ Q} c_q(0)/q = Σ_{d ∈ [1,Q]} M(Q/d).
Вывод из главной теоремы с n = Q!:  gcd(q, Q!) = q при q ≤ Q, а d | Q! для
всех d ≤ Q. Предел при Q → ∞ равен +∞: φ(q)/q ≥ 1/q, а гармонический ряд
расходится (PNT для этого не нужен; в Lean не формализовано). -/
theorem sum_ramanujanSum_zero_div_eq (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q 0 : ℚ) / (q : ℚ))
      = ∑ d ∈ Finset.Icc 1 Q, mertensSum (Q / d) := by
  have hL : (∑ q ∈ Finset.Icc 1 Q, (RamanujanSums2.ramanujanSum q 0 : ℚ) / (q : ℚ))
      = ∑ q ∈ Finset.Icc 1 Q,
          (RamanujanSums2.ramanujanSum q (Nat.factorial Q) : ℚ) / (q : ℚ) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    have hdvd : q ∣ Nat.factorial Q := Nat.dvd_factorial hqpos hqQ
    have h1 : RamanujanSums2.ramanujanSum q q = RamanujanSums2.ramanujanSum q 0 := by
      have h := RamanujanSums2.ramanujanSum_gcd q 0
      rwa [Nat.gcd_zero_right] at h
    have h2 : RamanujanSums2.ramanujanSum q q
        = RamanujanSums2.ramanujanSum q (Nat.factorial Q) := by
      have h := RamanujanSums2.ramanujanSum_gcd q (Nat.factorial Q)
      rwa [Nat.gcd_eq_left hdvd] at h
    rw [← h1, h2]
  have haux : (∑ d ∈ (Nat.factorial Q).divisors, mertensSum (Q / d))
      = ∑ d ∈ (Nat.factorial Q).divisors.filter (fun d => d ≤ Q), mertensSum (Q / d) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hdQ : d ≤ Q
    · simp [hdQ]
    · have h0 : Q / d = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdQ, h0, mertensSum_zero]
  have hfilter : (Nat.factorial Q).divisors.filter (fun d => d ≤ Q) = Finset.Icc 1 Q := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdQ⟩
      exact ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.factorial_pos Q), hdQ⟩
    · rintro ⟨hd1, hdQ⟩
      exact ⟨⟨Nat.dvd_factorial (by omega) hdQ, Nat.factorial_ne_zero Q⟩, hdQ⟩
  rw [hL, sum_ramanujanSum_div_eq_mertensSum Q (Nat.factorial Q) (Nat.factorial_ne_zero Q),
    haux, hfilter]

-- ============================================================
-- §7. ПРЕДЕЛ: УСЛОВНЫЕ ТЕОРЕМЫ (PNT-ЭКВИВАЛЕНТ — ГИПОТЕЗА)
-- ============================================================
--
-- PNT ⟺ Σ_{m ≤ x} μ(m)/m → 0 (классическая эквивалентность, ср. M(x) = o(x)).
-- В Lean PNT не формализован; ниже — честные УСЛОВНЫЕ теоремы: из гипотезы
-- hPNT выводится сходимость к нулю, а для n = 1 — и обратно (там левая часть
-- буквально равна mertensSum). Итоговая эквивалентность из постановки:
--   (∀ n ≥ 1, Σ_{q≤Q} c_q(n)/q → 0)  ⟺  Σ_{m≤x} μ(m)/m → 0  ⟺  PNT.

/-- Условный предел: если Σ μ(m)/m → 0 (PNT-эквивалент), то для каждого n ≥ 1
Σ_{q ≤ Q} c_q(n)/q → 0. -/
theorem tendsto_sum_div_of_mertens (n : ℕ) (hn : 1 ≤ n)
    (hPNT : Tendsto (fun x : ℕ => mertensSum x) atTop (nhds 0)) :
    Tendsto (fun Q : ℕ => ∑ q ∈ Finset.Icc 1 Q,
        (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ)) atTop (nhds 0) := by
  have hfun : (fun Q : ℕ => ∑ q ∈ Finset.Icc 1 Q,
        (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ))
      = fun Q : ℕ => ∑ d ∈ n.divisors, mertensSum (Q / d) := by
    funext Q
    exact sum_ramanujanSum_div_eq_mertensSum Q n (by omega)
  rw [hfun]
  have hcomp : ∀ d ∈ n.divisors,
      Tendsto (fun Q : ℕ => mertensSum (Q / d)) atTop (nhds 0) := by
    intro d hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
    have htend : Tendsto (fun Q : ℕ => Q / d) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b * d, fun a ha => (Nat.le_div_iff_mul_le hdpos).mpr ha⟩
    exact hPNT.comp htend
  have hsum := tendsto_finsetSum n.divisors hcomp
  simpa using hsum

/-- ЭКВИВАЛЕНТНОСТЬ ИЗ ПОСТАНОВКИ (условная честная форма): стремление к нулю
всех сумм Σ_{q≤Q} c_q(n)/q (n ≥ 1) равносильно Σ μ(m)/m → 0 (⟺ PNT).
Направление «⟸» — предыдущая теорема; «⟹» — случай n = 1, где левая часть
буквально равна mertensSum (теорема `sum_one_eq_mertensSum`). -/
theorem tendsto_zero_iff_mertens :
    (∀ n : ℕ, 1 ≤ n → Tendsto (fun Q : ℕ => ∑ q ∈ Finset.Icc 1 Q,
        (RamanujanSums2.ramanujanSum q n : ℚ) / (q : ℚ)) atTop (nhds 0))
      ↔ Tendsto (fun x : ℕ => mertensSum x) atTop (nhds 0) := by
  constructor
  · intro h
    have h1 := h 1 le_rfl
    have hfun : (fun Q : ℕ => ∑ q ∈ Finset.Icc 1 Q,
        (RamanujanSums2.ramanujanSum q 1 : ℚ) / (q : ℚ)) = mertensSum := by
      funext Q
      exact sum_one_eq_mertensSum Q
    rwa [hfun] at h1
  · intro h n hn
    exact tendsto_sum_div_of_mertens n hn h

-- ============================================================
-- §8. ВИТРИНЫ (числовые сверки)
-- ============================================================

theorem Icc_one_three : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide

theorem Icc_one_ten : (Finset.Icc 1 10 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  decide

theorem moebius_seven : μ 7 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem moebius_eight : μ 8 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 2) (k := 3)
    (by norm_num) (by norm_num)
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, h]
  norm_num

theorem mertensSum_one : mertensSum 1 = 1 := by
  rw [mertensSum, Finset.Icc_self, Finset.sum_singleton, termM,
    ArithmeticFunction.moebius_apply_one]
  norm_num

theorem mertensSum_three : mertensSum 3 = 1 / 6 := by
  rw [mertensSum, Icc_one_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, termM,
    ArithmeticFunction.moebius_apply_one,
    RamanujanSums2.moebius_two, RamanujanSums2.moebius_three]

theorem mertensFun_one : mertensFun 1 = 1 := by
  rw [mertensFun, Finset.Icc_self, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_one]

theorem mertensFun_three : mertensFun 3 = -1 := by
  rw [mertensFun, Icc_one_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
    RamanujanSums2.moebius_two, RamanujanSums2.moebius_three]

/-- Числовая сверка: Σ_{q ≤ 10} μ(q)/q = 19/210 (независимо от главной
теоремы: только явные значения μ). -/
theorem showcase_mu_sum_Q10 :
    (∑ q ∈ Finset.Icc 1 10, termM q) = 19 / 210 := by
  rw [Icc_one_ten]
  norm_num [Finset.sum_insert, Finset.sum_singleton, termM,
    ArithmeticFunction.moebius_apply_one,
    RamanujanSums2.moebius_two, RamanujanSums2.moebius_three, RamanujanSums2.moebius_four,
    RamanujanSums2.moebius_five, RamanujanSums2.moebius_six, moebius_seven, moebius_eight,
    RamanujanSums2.moebius_nine, RamanujanSums2.moebius_ten]

/-- Сверка главной теоремы при (Q,n) = (10,1): Σ_{q≤10} c_q(1)/q = 19/210
(ср. showcase_mu_sum_Q10; c_q(1) = μ(q)). -/
theorem showcase_Q10_n1 :
    (∑ q ∈ Finset.Icc 1 10, (RamanujanSums2.ramanujanSum q 1 : ℚ) / (q : ℚ))
      = 19 / 210 := by
  rw [sum_one_eq_mertensSum 10]
  exact showcase_mu_sum_Q10

/-- Сверка главной теоремы при (Q,n) = (3,3):
Σ_{q≤3} c_q(3)/q = c_1(3)/1 + c_2(3)/2 + c_3(3)/3 = 1 − 1/2 + 2/3 = 7/6
(правая часть: M(3) + M(1) = 1/6 + 1). -/
theorem showcase_Q3_n3 :
    (∑ q ∈ Finset.Icc 1 3, (RamanujanSums2.ramanujanSum q 3 : ℚ) / (q : ℚ))
      = 7 / 6 := by
  rw [sum_ramanujanSum_div_eq_mertensSum 3 3 (by norm_num), RamanujanSums2.divisors_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, mertensSum_one, mertensSum_three]

/-- Сверка компаньона Мертенса при (Q,n) = (3,3):
Σ_{q≤3} c_q(3) = 1 + (−1) + 2 = 2 = M(3) + 3·M(1). -/
theorem showcase_int_Q3_n3 :
    (∑ q ∈ Finset.Icc 1 3, RamanujanSums2.ramanujanSum q 3) = 2 := by
  rw [sum_ramanujanSum_eq_mertensFun 3 3 (by norm_num), RamanujanSums2.divisors_three]
  norm_num [Finset.sum_insert, Finset.sum_singleton, mertensFun_one, mertensFun_three]

end CqLimit
