import Mathlib
import midy_general
import px6_lean

-- ============================================================
-- px_motions.lean — ДВИЖЕНИЯ Δ И ЗИГЗАГ (namespace PxMotions)
-- (субагент, 08.09.2026; mathlib @5aedf732, Lean 4.34.0-rc2)
--
-- Источник формулировок: ТЕОРЕМА ПОЛЬЗОВАТЕЛЯ 3 (theorems.md §IXc, строки
-- 338–345; leftover_notes.md §3), пункт (3):
--
--   «Px простое, P > Px простое, T = ord_NS(P) = Px−1. Тогда …
--    (3) движения антисимметричны Δ_{i+T/2} = −Δ_i (зигзаг с симметричным
--    замыканием)»
--
-- Обозначения (leftover_notes.md §3): цифры периода дроби n/P в базе NS:
-- d_i, T = 2m — чётный период, Миди-комплемент d_{i+m} = NS−1−d_i.
-- «Движение» Δ_i := d_{i+1} − d_i (разностное; ср. Leftover.PxDelta —
-- leftover_lean.lean §4, где Δ_i = d_{i+1}−d_i в ℤ).
--
-- МАТЕМАТИКА (тривиально из комплемента; индексы mod T):
--   Δ_{i+m} = d_{i+m+1} − d_{i+m} = (c−d_{i+1}) − (c−d_i) = d_i − d_{i+1} = −Δ_i,
-- где c = NS−1 (в ℤ; комплемент применяется к j = i и j = i+1, оба < m при
-- i < m−1). Краевой случай i = m−1: Δ_{2m−1} = d_0 − d_{2m−1} (замыкание
-- периода d_T = d_0, T = 2m) = d_0 − (c−d_{m−1}) = d_0 + d_{m−1} − c =
-- −((c−d_0) − d_{m−1}) = −(d_m − d_{m−1}) = −Δ_{m−1} — тоже верно
-- (нужны комплемент в j = m−1 и периодичность d_T = d_0). Для i < m индекс
-- i+m ≤ 2m−1 = T−1, так что mod не нужен. Циклическая mod-форма
-- motion T d i = d_{(i+1) mod T} − d_{i mod T} даёт то же утверждение
-- БЕЗ гипотезы периодичности (индекс T «заворачивается» в 0 автоматически).
--
-- ЧТО В ФАЙЛЕ (0 sorry/axiom/admit/unsafe):
--   §1 def delta/motion/Periodic (движения: разностное и mod-замкнутое);
--   §2 антисимметрия движений: motions_antisym (Δ_{i+m} = −Δ_i, i < m,
--      краевой случай через d_T = d_0) и motions_antisym_cyclic (mod-форма,
--      без периодичности); реестровая форма moves_antisym_leftover
--      (Leftover.PxMovesAntisym T (delta d));
--   §3 ЗИГЗАГ-следствия: сумма Δ по периоду = 0 (телескоп d_T − d_0;
--      sum_delta_telescope, motions_sum_zero), «половина периода — зеркало»:
--      Σ_{i<m} Δ_{i+m} = −Σ_{i<m} Δ_i (motions_zigzag);
--   §4 свидетель 142857 (b=10, T=6): период/комплемент/движения
--      [3,−2,6,−3,2,−6]/антисимметрия/суммы (зигзаг);
--   §5 мост к общему Миди-комплементу (midy_general.lean): период степеней
--      mod p (pow_add_mod_period), период цифр длинного деления
--      (mg_digit_period, из b^T%p=1), замыкание b^{2m}%p=1 из b^m%p=p−1
--      (b_two_m_period), ℤ-форма поразрядного комплемента (mg_complement_z,
--      из MidyGeneral.mg_complement), СБОРКА motions_antisym_of_mg
--      (движения цифр mg_d антисимметричны);
--   §6 применение к px6-цифрам (T=6, Px6.digit — длинное деление 1/P в базе
--      NS из px6_lean.lean): мост mg_d (n=1) = Px6.digit, пары-свидетели
--      (P,NS) = (7,10) — период 142857 и (13,10) — период 076923:
--      комплемент остатков r_{3+i} = p−r_i, положительность, антисимметрия
--      движений цифр (через общую СБОРКУ §5), значения движений.
-- ============================================================

namespace PxMotions

-- ============================================================
-- §1. ДВИЖЕНИЯ: delta (разностное), motion (mod-замкнутое), Periodic
-- ============================================================

/-- «Движение» Δ_i := d_{i+1} − d_i (разностное движение периода-функции d;
работаем в ℤ — движения бывают отрицательными; ср. Leftover.PxDelta). -/
def delta (d : ℕ → ℤ) (i : ℕ) : ℤ := d (i + 1) - d i

/-- Циклическое движение с замыканием: motion T d i := d_{(i+1) mod T} −
d_{i mod T} (для i < T−1 равно delta d i; на i = T−1 «заворачивается»:
d_0 − d_{T−1} — симметричное замыкание периода). -/
def motion (T : ℕ) (d : ℕ → ℤ) (i : ℕ) : ℤ := d ((i + 1) % T) - d (i % T)

/-- T-периодичность функции d: d (i + T) = d i для всех i (цифры периода
дроби 1/P периодичны с периодом T = ord_NS(P)). -/
def Periodic (T : ℕ) (d : ℕ → ℤ) : Prop := ∀ i : ℕ, d (i + T) = d i

-- ============================================================
-- §2. АНТИСИММЕТРИЯ ДВИЖЕНИЙ (теорема пользователя 3(3))
-- ============================================================

/-- ТЕОРЕМА (антисимметрия движений, теорема пользователя 3(3), theorems.md
§IXc): пусть T = 2m — чётный период, цифры d : ℕ → ℤ удовлетворяют
Миди-комплементу d_{j+m} = c − d_j для всех j < m (c = NS−1 = b−1) и
замыканию периода d_T = d_0. Тогда движения антисимметричны:
Δ_{i+m} = −Δ_i для всех i < m. Доказательство: для i < m−1
Δ_{i+m} = d_{i+m+1} − d_{i+m} = (c−d_{i+1}) − (c−d_i) = d_i − d_{i+1} = −Δ_i
(комплемент к j = i и j = i+1 < m); краевой случай i = m−1 (j = m−1,
замыкание d_T = d_0):
Δ_{2m−1} = d_0 − (c−d_{m−1}) = d_0 + d_{m−1} − c = −((c−d_0) − d_{m−1}) = −Δ_{m−1}.
(Индексы i+m ≤ 2m−1 = T−1: mod не нужен.) -/
theorem motions_antisym {T m : ℕ} (hT : T = 2 * m) (hm : 1 ≤ m) (d : ℕ → ℤ)
    (hper : d T = d 0) {c : ℤ} (hcomp : ∀ j : ℕ, j < m → d (j + m) = c - d j) :
    ∀ i : ℕ, i < m → delta d (i + m) = -delta d i := by
  intro i hi
  by_cases hb : i + 1 < m
  · have hd1 : d (i + m + 1) = c - d (i + 1) := by
      have harg : i + m + 1 = (i + 1) + m := by omega
      rw [harg]
      exact hcomp (i + 1) hb
    have hd0 : d (i + m) = c - d i := hcomp i hi
    unfold delta
    rw [hd1, hd0]
    ring
  · have hi' : i = m - 1 := by omega
    subst i
    have hdT : d ((m - 1) + m + 1) = d 0 := by
      have harg : (m - 1) + m + 1 = 2 * m := by omega
      rw [harg, ← hT]
      exact hper
    have hdm : d ((m - 1) + m) = c - d (m - 1) := by
      have hjm : m - 1 < m := Nat.sub_lt (lt_of_lt_of_le (by norm_num : 0 < 1) hm)
        (by norm_num : 0 < 1)
      exact hcomp (m - 1) hjm
    have hd0m : d m = c - d 0 := by
      have hm0 : 0 < m := by omega
      simpa using hcomp 0 hm0
    have hdd : d (m - 1 + 1) = d m := by
      have h : m - 1 + 1 = m := by omega
      rw [h]
    unfold delta
    rw [hdT, hdm, hdd, hd0m]
    ring

/-- ТЕОРЕМА (антисимметрия движений, циклическая mod-форма): при тех же
условиях (T = 2m, комплемент d_{j+m} = c − d_j для j < m) mod-замкнутые
движения антисимметричны: motion T d (i+m) = −motion T d i для i < m.
Периодичность d_T = d_0 НЕ нужна: индекс i+m+1 = 2m «заворачивается»
((2m) mod T = 0) самой mod-формой. -/
theorem motions_antisym_cyclic {T m : ℕ} (hT : T = 2 * m) (hm : 1 ≤ m)
    (d : ℕ → ℤ) {c : ℤ} (hcomp : ∀ j : ℕ, j < m → d (j + m) = c - d j) :
    ∀ i : ℕ, i < m → motion T d (i + m) = -motion T d i := by
  intro i hi
  by_cases hb : i + 1 < m
  · have h1 : (i + m + 1) % T = i + m + 1 := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (i + m) % T = i + m := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    have h3 : (i + 1) % T = i + 1 := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    have h4 : i % T = i := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    unfold motion
    rw [h1, h2, h3, h4]
    have hd1 : d (i + m + 1) = c - d (i + 1) := by
      have harg : i + m + 1 = (i + 1) + m := by omega
      rw [harg]
      exact hcomp (i + 1) hb
    have hd0 : d (i + m) = c - d i := hcomp i hi
    rw [hd1, hd0]
    ring
  · have hi' : i = m - 1 := by omega
    subst i
    have h1 : ((m - 1) + m + 1) % T = 0 := by
      have harg : (m - 1) + m + 1 = 2 * m := by omega
      rw [harg, hT]
      exact Nat.mod_self (2 * m)
    have h2 : ((m - 1) + m) % T = (m - 1) + m := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    have h3 : ((m - 1) + 1) % T = m := by
      rw [hT]
      have hmm : (m - 1) + 1 = m := by omega
      rw [hmm]
      exact Nat.mod_eq_of_lt (by omega)
    have h4 : (m - 1) % T = m - 1 := by
      rw [hT]
      exact Nat.mod_eq_of_lt (by omega)
    unfold motion
    rw [h1, h2, h3, h4]
    have hdm : d ((m - 1) + m) = c - d (m - 1) := by
      have hjm : m - 1 < m := Nat.sub_lt (lt_of_lt_of_le (by norm_num : 0 < 1) hm)
        (by norm_num : 0 < 1)
      exact hcomp (m - 1) hjm
    have hd0m : d m = c - d 0 := by
      have hm0 : 0 < m := by omega
      simpa using hcomp 0 hm0
    rw [hdm, hd0m]
    ring

/-- РЕЕСТРОВАЯ ФОРМА (Leftover.PxMovesAntisym — def-цель п. (3), теорема
пользователя 3; leftover_lean.lean §4): Δ_{i+T/2} = −Δ_i для i < T/2
(при T = 2m и комплементе движений выполнено: m = T/2). -/
theorem moves_antisym_leftover {T m : ℕ} (hT : T = 2 * m) (hm : 1 ≤ m)
    (d : ℕ → ℤ) (hper : d T = d 0) {c : ℤ}
    (hcomp : ∀ j : ℕ, j < m → d (j + m) = c - d j) :
    Leftover.PxMovesAntisym T (delta d) := by
  unfold Leftover.PxMovesAntisym
  intro i hi
  have hT2 : T / 2 = m := by
    rw [hT]
    exact Nat.mul_div_right m (by norm_num : 0 < 2)
  rw [hT2] at hi
  rw [hT2]
  exact motions_antisym (T := T) (m := m) (hT := hT) (hm := hm) (d := d)
    (hper := hper) (c := c) (hcomp := hcomp) i hi

-- ============================================================
-- §3. ЗИГЗАГ-СЛЕДСТВИЯ: сумма Δ по периоду = 0 (телескоп), половина —
--      зеркало второй
-- ============================================================

/-- Телескоп: Σ_{i<T} Δ_i = d_T − d_0 (сумма разностей соседних цифр
сворачивается; в ℤ). -/
lemma sum_delta_telescope (d : ℕ → ℤ) (T : ℕ) :
    (∑ i ∈ Finset.range T, delta d i) = d T - d 0 := by
  induction T with
  | zero =>
      simp
  | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      unfold delta
      ring

/-- ЗИГЗАГ-следствие («сумма Δ по периоду = 0»): при замыкании периода
d_T = d_0 сумма движений по всему периоду равна 0 (телескоп d_T − d_0 = 0). -/
theorem motions_sum_zero {d : ℕ → ℤ} {T : ℕ} (hper0 : d T = d 0) :
    (∑ i ∈ Finset.range T, delta d i) = 0 := by
  rw [sum_delta_telescope, hper0]
  ring

/-- ЗИГЗАГ-следствие («половина периода — зеркало»): движение-профиль
периода антисимметричен — сумма движений второй половины равна минус сумме
движений первой: Σ_{i<m} Δ_{i+m} = −Σ_{i<m} Δ_i (поточечно Δ_{i+m} = −Δ_i). -/
theorem motions_zigzag {T m : ℕ} (hT : T = 2 * m) (hm : 1 ≤ m) (d : ℕ → ℤ)
    (hper : d T = d 0) {c : ℤ} (hcomp : ∀ j : ℕ, j < m → d (j + m) = c - d j) :
    (∑ i ∈ Finset.range m, delta d (i + m)) =
      -(∑ i ∈ Finset.range m, delta d i) := by
  have hanti := motions_antisym (hT := hT) (hm := hm) (d := d) (hper := hper)
    (c := c) (hcomp := hcomp)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact hanti i (Finset.mem_range.mp hi)

/-- Зигзаг и сумма вместе: Σ второй половины = −Σ первой И Σ по периоду = 0
(теорема пользователя 3(3): зигзаг с симметричным замыканием). -/
theorem motions_zigzag_total {T m : ℕ} (hT : T = 2 * m) (hm : 1 ≤ m)
    (d : ℕ → ℤ) (hper : d T = d 0) {c : ℤ}
    (hcomp : ∀ j : ℕ, j < m → d (j + m) = c - d j) :
    (∑ i ∈ Finset.range m, delta d (i + m)) = -(∑ i ∈ Finset.range m, delta d i) ∧
      (∑ i ∈ Finset.range T, delta d i) = 0 := by
  constructor
  · exact motions_zigzag (hT := hT) (hm := hm) (d := d) (hper := hper)
      (c := c) (hcomp := hcomp)
  · exact motions_sum_zero (d := d) (T := T) hper

-- ============================================================
-- §4. СВИДЕТЕЛЬ 142857 (b = 10, T = 6): d = [1,4,2,8,5,7],
--      движения Δ = [3,−2,6,−3,2,−6]: антисимметрия Δ_{i+3} = −Δ_i
-- ============================================================

/-- Классический период 1/7 в базе 10: 142857 (функция, продолженная
T-периодически: d (i+6) = d i). -/
def d142857 : ℕ → ℤ := fun i =>
  match i % 6 with
  | 0 => 1
  | 1 => 4
  | 2 => 2
  | 3 => 8
  | 4 => 5
  | _ => 7

/-- Периодичность 142857: d (i+6) = d i (замыкание периода). -/
theorem d142857_period (i : ℕ) : d142857 (i + 6) = d142857 i := by
  unfold d142857
  have hmod : (i + 6) % 6 = i % 6 := by
    rw [Nat.add_mod]
    simp
  rw [hmod]

/-- Миди-комплемент 142857 (b=10, m=3): d_{j+3} = 9 − d_j для j < 3
(1↔8, 4↔5, 2↔7 — суммы 9). -/
theorem d142857_complement : ∀ j : ℕ, j < 3 → d142857 (j + 3) = 9 - d142857 j := by
  intro j hj
  interval_cases j <;> native_decide

/-- Значения движений 142857: Δ = [3,−2,6,−3,2,−6]
(Δ_5 = d_6 − d_5 = 1 − 7 = −6 — замыкание периода). -/
theorem d142857_deltas :
    delta d142857 0 = 3 ∧ delta d142857 1 = -2 ∧ delta d142857 2 = 6 ∧
      delta d142857 3 = -3 ∧ delta d142857 4 = 2 ∧ delta d142857 5 = -6 := by
  native_decide

/-- Свидетель антисимметрии движений 142857 (T=6, m=3): Δ_{i+3} = −Δ_i
для i < 3 — Δ_3 = −3 = −Δ_0, Δ_4 = 2 = −Δ_1, Δ_5 = −6 = −Δ_2. -/
theorem d142857_motions_antisym :
    ∀ i : ℕ, i < 3 → delta d142857 (i + 3) = -delta d142857 i := by
  exact motions_antisym (T := 6) (m := 3) (hT := by norm_num) (hm := by norm_num)
    (d := d142857) (hper := by simpa using d142857_period 0) (c := 9)
    (hcomp := d142857_complement)

/-- Свидетель антисимметрии движений 142857 в mod-форме (motion, замыкание
без явной периодичности). -/
theorem d142857_motions_antisym_cyclic :
    ∀ i : ℕ, i < 3 → motion 6 d142857 (i + 3) = -motion 6 d142857 i := by
  exact motions_antisym_cyclic (T := 6) (m := 3) (hT := by norm_num) (hm := by norm_num)
    (d := d142857) (c := 9) (hcomp := d142857_complement)

/-- Свидетель зигзага 142857: сумма движений второй половины = минус сумма
первой (Δ_3+Δ_4+Δ_5 = −3+2−6 = −7 = −(3−2+6)) и сумма по периоду = 0
(3−2+6−3+2−6 = 0). -/
theorem d142857_zigzag :
    (∑ i ∈ Finset.range 3, delta d142857 (i + 3)) =
        -(∑ i ∈ Finset.range 3, delta d142857 i) ∧
      (∑ i ∈ Finset.range 6, delta d142857 i) = 0 := by
  exact motions_zigzag_total (T := 6) (m := 3) (hT := by norm_num) (hm := by norm_num)
    (d := d142857) (hper := by simpa using d142857_period 0) (c := 9)
    (hcomp := d142857_complement)

/-- Численная проверка сумм движений 142857: 3−2+6 = 7, −3+2−6 = −7,
полная сумма 0 (зигзаг). -/
theorem d142857_half_sums :
    (∑ i ∈ Finset.range 3, delta d142857 i) = 7 ∧
      (∑ i ∈ Finset.range 3, delta d142857 (i + 3)) = -7 := by
  native_decide

-- ============================================================
-- §5. МОСТ К ОБЩЕМУ МИДИ-КОМПЛЕМЕНТУ (midy_general.lean, MidyGeneral.mg_d)
--      Цифры длинного деления mg_d p b n, T = 2m, b^m ≡ −1 (mod p).
-- ============================================================

/-- Период степеней mod p: (b^{i+T}) % p = b^i % p при b^T % p = 1. -/
lemma pow_add_mod_period {b p i T : ℕ} (h : b ^ T % p = 1) :
    b ^ (i + T) % p = b ^ i % p := by
  calc
    b ^ (i + T) % p = (b ^ i * b ^ T) % p := by rw [pow_add]
    _ = ((b ^ i % p) * (b ^ T % p)) % p := by rw [Nat.mul_mod]
    _ = ((b ^ i % p) * 1) % p := by rw [h]
    _ = b ^ i % p := by
      rw [mul_one]
      exact Nat.mod_mod (b ^ i) p

/-- Период цифр длинного деления: mg_d (i+T) = mg_d i при b^T % p = 1
(остаток r_{i+T} = r_i — шаг длинного деления периодичен). -/
theorem mg_digit_period {p b n i T : ℕ} (hbm : b ^ T % p = 1) :
    MidyGeneral.mg_d p b n (i + T) = MidyGeneral.mg_d p b n i := by
  unfold MidyGeneral.mg_d
  have hper : MidyGeneral.mg_r p b n (i + T) = MidyGeneral.mg_r p b n i := by
    unfold MidyGeneral.mg_r
    have hre : n * b ^ (i + T) = (n * b ^ i) * b ^ T := by
      rw [pow_add]
      ring
    rw [hre]
    calc
      ((n * b ^ i) * b ^ T) % p = (((n * b ^ i) % p) * (b ^ T % p)) % p := by
        rw [Nat.mul_mod]
      _ = (((n * b ^ i) % p) * 1) % p := by rw [hbm]
      _ = (n * b ^ i) % p := by
        rw [mul_one]
        exact Nat.mod_mod (n * b ^ i) p
  rw [hper]

/-- Замыкание периода: из b^m % p = p−1 (b^m ≡ −1 mod p) следует
b^{2m} % p = 1 при 2 ≤ p (квадрат −1 по модулю p равен 1). -/
theorem b_two_m_period {b p m : ℕ} (hp : 2 ≤ p) (hbm : b ^ m % p = p - 1) :
    b ^ (2 * m) % p = 1 := by
  have hsplit : 2 * m = m + m := by omega
  rw [hsplit, pow_add]
  calc
    (b ^ m * b ^ m) % p = ((b ^ m % p) * (b ^ m % p)) % p := by rw [Nat.mul_mod]
    _ = ((p - 1) * (p - 1)) % p := by rw [hbm]
    _ = 1 := by
      have hp1 : 0 < p - 1 := by omega
      have hlt : p - 1 < p := by omega
      rw [MidyGeneral.mg_mul_pred_mod (p - 1) p hp1 hlt]
      omega

/-- Миди-комплемент цифр длинного деления в ℤ-форме: из комплемента остатков
r_{m+i} = p − r_i (i < m; следствие b^m ≡ −1 mod p — MidyGeneral.mg_rest_half)
и положительности остатков следует комплемент цифр
d_{j+m} = (b−1) − d_j как равенство в ℤ (гипотеза для motions_antisym;
перенос MidyGeneral.mg_complement из ℕ в ℤ через mg_digit_le). -/
theorem mg_complement_z {p b n m : ℕ} (hb : 0 < b) (hp : 0 < p)
    (hres : ∀ i : ℕ, i < m →
      MidyGeneral.mg_r p b n (m + i) = p - MidyGeneral.mg_r p b n i)
    (hpos : ∀ i : ℕ, i < m + 1 → 0 < MidyGeneral.mg_r p b n i) :
    ∀ j : ℕ, j < m →
      (MidyGeneral.mg_d p b n (j + m) : ℤ) =
        ((b - 1 : ℕ) : ℤ) - (MidyGeneral.mg_d p b n j : ℤ) := by
  intro j hj
  have hc := MidyGeneral.mg_complement p b n m hb hp hres hpos j hj
  have harg : m + j = j + m := by omega
  rw [harg] at hc
  rw [hc]
  have hle : MidyGeneral.mg_d p b n j ≤ b - 1 := MidyGeneral.mg_digit_le p b n j hb hp
  rw [Nat.cast_sub hle]

/-- СБОРКА (движения цифр длинного деления антисимметричны — теорема
пользователя 3(3) для общих цифр mg_d дроби n/p в базе b): пусть
T = 2m, b^m % p = p−1 (b^m ≡ −1 mod p: остатки комплементарны — гипотеза
hres), остатки r_0..r_m положительны (hpos), 1 ≤ m. Тогда разностные
движения цифр Δ_i = d_{i+1} − d_i антисимметричны: Δ_{i+m} = −Δ_i для
i < m (периодичность d_{2m} = d_0 — следствие b^{2m} % p = 1, см.
b_two_m_period + mg_digit_period). -/
theorem motions_antisym_of_mg {p b n m : ℕ} (hb : 0 < b) (hp2 : 2 ≤ p)
    (hm : 1 ≤ m) (hbm : b ^ m % p = p - 1)
    (hres : ∀ i : ℕ, i < m →
      MidyGeneral.mg_r p b n (m + i) = p - MidyGeneral.mg_r p b n i)
    (hpos : ∀ i : ℕ, i < m + 1 → 0 < MidyGeneral.mg_r p b n i) :
    ∀ i : ℕ, i < m →
      delta (fun k : ℕ => (MidyGeneral.mg_d p b n k : ℤ)) (i + m) =
        -delta (fun k : ℕ => (MidyGeneral.mg_d p b n k : ℤ)) i := by
  let dZ : ℕ → ℤ := fun k => (MidyGeneral.mg_d p b n k : ℤ)
  have hper0 : dZ (2 * m) = dZ 0 := by
    dsimp [dZ]
    have hper : MidyGeneral.mg_d p b n (0 + 2 * m) = MidyGeneral.mg_d p b n 0 :=
      mg_digit_period (p := p) (b := b) (n := n) (i := 0) (T := 2 * m)
        (b_two_m_period (p := p) (b := b) (m := m) hp2 hbm)
    rw [Nat.zero_add] at hper
    exact congrArg (fun x : ℕ => (x : ℤ)) hper
  have hcomp : ∀ j : ℕ, j < m → dZ (j + m) = ((b - 1 : ℕ) : ℤ) - dZ j := by
    intro j hj
    dsimp [dZ]
    exact mg_complement_z (p := p) (b := b) (n := n) (m := m) hb (by omega) hres hpos j hj
  change ∀ i : ℕ, i < m → delta dZ (i + m) = -delta dZ i
  exact motions_antisym (T := 2 * m) (m := m) (hT := rfl) (hm := hm) (d := dZ)
    (hper := hper0) (c := ((b - 1 : ℕ) : ℤ)) (hcomp := hcomp)

/-- Циклическая mod-форма сборки (без гипотезы периодичности; замыкание
индекса даёт сама motion). -/
theorem motions_antisym_cyclic_of_mg {p b n m : ℕ} (hb : 0 < b) (hp2 : 2 ≤ p)
    (hm : 1 ≤ m) (_hbm : b ^ m % p = p - 1)
    (hres : ∀ i : ℕ, i < m →
      MidyGeneral.mg_r p b n (m + i) = p - MidyGeneral.mg_r p b n i)
    (hpos : ∀ i : ℕ, i < m + 1 → 0 < MidyGeneral.mg_r p b n i) :
    ∀ i : ℕ, i < m →
      motion (2 * m) (fun k : ℕ => (MidyGeneral.mg_d p b n k : ℤ)) (i + m) =
        -motion (2 * m) (fun k : ℕ => (MidyGeneral.mg_d p b n k : ℤ)) i := by
  let dZ : ℕ → ℤ := fun k => (MidyGeneral.mg_d p b n k : ℤ)
  have hcomp : ∀ j : ℕ, j < m → dZ (j + m) = ((b - 1 : ℕ) : ℤ) - dZ j := by
    intro j hj
    dsimp [dZ]
    exact mg_complement_z (p := p) (b := b) (n := n) (m := m) hb (by omega) hres hpos j hj
  change ∀ i : ℕ, i < m → motion (2 * m) dZ (i + m) = -motion (2 * m) dZ i
  exact motions_antisym_cyclic (T := 2 * m) (m := m) (hT := rfl) (hm := hm) (d := dZ)
    (c := ((b - 1 : ℕ) : ℤ)) (hcomp := hcomp)

-- ============================================================
-- §6. ПРИМЕНЕНИЕ К px6-ЦИФРАМ (T = 6; Px6.digit — длинное деление 1/P
--      в базе NS из px6_lean.lean; n = 1)
-- ============================================================

/-- Мост определений: цифры длинного деления Px6.digit (числитель n = 1)
совпадают с общими цифрами MidyGeneral.mg_d при n = 1. -/
theorem mg_d_one_eq_px6_digit (P NS i : ℕ) :
    MidyGeneral.mg_d P NS 1 i = Px6.digit P NS i := by
  unfold MidyGeneral.mg_d MidyGeneral.mg_r Px6.digit
  simp

-- ------------------------------------------------------------
-- Пара (P, NS) = (7, 10): период 1/7 в базе 10 = 142857, T = 6, m = 3
-- ------------------------------------------------------------

/-- Комплемент остатков (7,10): r_{3+i} = 7 − r_i для i < 3 (10^3 ≡ −1
mod 7: 1000 = 7·142+6). -/
theorem px6_rest_complement_10_7 : ∀ i : ℕ, i < 3 →
    MidyGeneral.mg_r 7 10 1 (3 + i) = 7 - MidyGeneral.mg_r 7 10 1 i := by
  intro i hi
  interval_cases i <;> native_decide

/-- Положительность остатков (7,10): r_i > 0 для i < 4 (r = [1,3,2,6]). -/
theorem px6_rest_pos_10_7 : ∀ i : ℕ, i < 4 → 0 < MidyGeneral.mg_r 7 10 1 i := by
  intro i hi
  interval_cases i <;> native_decide

/-- Периодичность цифр (7,10): d_6 = d_0 (10^6 ≡ 1 mod 7 — замыкание
периода; через общий механизм b_two_m_period + mg_digit_period). -/
theorem px6_digit_period_10_7 : MidyGeneral.mg_d 7 10 1 6 = MidyGeneral.mg_d 7 10 1 0 := by
  have hbm : 10 ^ 3 % 7 = 7 - 1 := by norm_num
  have hper6 : 10 ^ (2 * 3) % 7 = 1 := b_two_m_period (p := 7) (b := 10) (m := 3) (by norm_num) hbm
  simpa using mg_digit_period (p := 7) (b := 10) (n := 1) (i := 0) (T := 2 * 3) hper6

/-- Миди-комплемент цифр (7,10): d_{j+3} = 9 − d_j в ℤ для j < 3. -/
theorem px6_complement_10_7 : ∀ j : ℕ, j < 3 →
    (Px6.digit 7 10 (j + 3) : ℤ) = ((10 - 1 : ℕ) : ℤ) - (Px6.digit 7 10 j : ℤ) := by
  intro j hj
  interval_cases j <;> native_decide

/-- ПРИМЕНЕНИЕ (7,10): движения цифр периода 1/7 в базе 10 (Px6.digit,
142857) антисимметричны: Δ_{i+3} = −Δ_i для i < 3 — общая СБОРКА §5 на
конкретной паре. -/
theorem px6_motions_antisym_10_7 : ∀ i : ℕ, i < 3 →
    delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) (i + 3) =
      -delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) i := by
  have hmg : ∀ i : ℕ, i < 3 →
      delta (fun k : ℕ => (MidyGeneral.mg_d 7 10 1 k : ℤ)) (i + 3) =
        -delta (fun k : ℕ => (MidyGeneral.mg_d 7 10 1 k : ℤ)) i :=
    motions_antisym_of_mg (p := 7) (b := 10) (n := 1) (m := 3)
      (by norm_num : 0 < 10) (by norm_num : 2 ≤ 7) (by norm_num : 1 ≤ 3)
      (by norm_num : 10 ^ 3 % 7 = 7 - 1) px6_rest_complement_10_7 px6_rest_pos_10_7
  have heq : (fun k : ℕ => (MidyGeneral.mg_d 7 10 1 k : ℤ)) =
      fun k : ℕ => (Px6.digit 7 10 k : ℤ) := by
    funext k
    congr 1
    exact mg_d_one_eq_px6_digit 7 10 k
  intro i hi
  rw [← heq]
  exact hmg i hi

/-- Значения движений цифр периода 1/7 в базе 10: Δ = [3,−2,6,−3,2,−6]. -/
theorem px6_motions_values_10_7 :
    delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 0 = 3 ∧
      delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 1 = -2 ∧
      delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 2 = 6 ∧
      delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 3 = -3 ∧
      delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 4 = 2 ∧
      delta (fun k : ℕ => (Px6.digit 7 10 k : ℤ)) 5 = -6 := by
  native_decide

-- ------------------------------------------------------------
-- Пара (P, NS) = (13, 10): период 1/13 в базе 10 = 076923, T = 6, m = 3
-- ------------------------------------------------------------

/-- Комплемент остатков (13,10): r_{3+i} = 13 − r_i для i < 3 (10^3 ≡ −1
mod 13: 1000 = 13·76+12). -/
theorem px6_rest_complement_10_13 : ∀ i : ℕ, i < 3 →
    MidyGeneral.mg_r 13 10 1 (3 + i) = 13 - MidyGeneral.mg_r 13 10 1 i := by
  intro i hi
  interval_cases i <;> native_decide

/-- Положительность остатков (13,10): r_i > 0 для i < 4 (r = [1,10,9,12]). -/
theorem px6_rest_pos_10_13 : ∀ i : ℕ, i < 4 → 0 < MidyGeneral.mg_r 13 10 1 i := by
  intro i hi
  interval_cases i <;> native_decide

/-- Миди-комплемент цифр (13,10): d_{j+3} = 9 − d_j в ℤ для j < 3
(076923: 0↔9, 7↔2, 6↔3). -/
theorem px6_complement_10_13 : ∀ j : ℕ, j < 3 →
    (Px6.digit 13 10 (j + 3) : ℤ) = ((10 - 1 : ℕ) : ℤ) - (Px6.digit 13 10 j : ℤ) := by
  intro j hj
  interval_cases j <;> native_decide

/-- ПРИМЕНЕНИЕ (13,10): движения цифр периода 1/13 в базе 10 (Px6.digit,
076923) антисимметричны: Δ_{i+3} = −Δ_i для i < 3. -/
theorem px6_motions_antisym_10_13 : ∀ i : ℕ, i < 3 →
    delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) (i + 3) =
      -delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) i := by
  have hmg : ∀ i : ℕ, i < 3 →
      delta (fun k : ℕ => (MidyGeneral.mg_d 13 10 1 k : ℤ)) (i + 3) =
        -delta (fun k : ℕ => (MidyGeneral.mg_d 13 10 1 k : ℤ)) i :=
    motions_antisym_of_mg (p := 13) (b := 10) (n := 1) (m := 3)
      (by norm_num : 0 < 10) (by norm_num : 2 ≤ 13) (by norm_num : 1 ≤ 3)
      (by norm_num : 10 ^ 3 % 13 = 13 - 1) px6_rest_complement_10_13 px6_rest_pos_10_13
  have heq : (fun k : ℕ => (MidyGeneral.mg_d 13 10 1 k : ℤ)) =
      fun k : ℕ => (Px6.digit 13 10 k : ℤ) := by
    funext k
    congr 1
    exact mg_d_one_eq_px6_digit 13 10 k
  intro i hi
  rw [← heq]
  exact hmg i hi

/-- Значения движений цифр периода 1/13 в базе 10: Δ = [7,−1,3,−7,1,−3]
(антисимметрия: Δ_{i+3} = −Δ_i: −7 = −7, 1 = −(−1), −3 = −3). -/
theorem px6_motions_values_10_13 :
    delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 0 = 7 ∧
      delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 1 = -1 ∧
      delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 2 = 3 ∧
      delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 3 = -7 ∧
      delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 4 = 1 ∧
      delta (fun k : ℕ => (Px6.digit 13 10 k : ℤ)) 5 = -3 := by
  native_decide

end PxMotions
