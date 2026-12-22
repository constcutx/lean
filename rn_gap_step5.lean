import rn_gap_step3
import rn_gap_step

/-!
# rn_gap_step5.lean — RN-GAP-5: LTE-слой в решёточно-целочисленной форме,
# слоёная формула (L5), изометрийный движок и окно κ mod 32

Пятый файл серии кирпичей к 2-адической «анатомии» гэпа Рамануджана–Нагеля:
`rnagell_lean.lean` → `rn_gap_step.lean` → `rn_gap_step2.lean` → `rn_gap_step3.lean`
→ `rn_gap_step4.lean` → этот.  Заметка-источник: `ath/docs/final/rn_note/`
(леммы L1–L10); отчёт RN-GAP-4 — `ath/research/rn_gap4_report.md`, §4 (план шага 5:
«LTE-лемма в решёточно-целочисленной форме»).

## 0. Инфраструктура: предикат точной оценки `HasV2`

`HasV2 a s : Prop` := `2^s ∣ a ∧ ¬ 2^(s+1) ∣ a` — «2-адический порядок a равен s».
Здесь доказываются рабочие правила: 0 ↔ нечётность, мультипликативность,
умножение на нечётный множитель, правила сложения (минимальность при разных
оценках; поглощение члена с большей оценкой), перенос по сравнимой разности,
и «половинка» (`2m` ↦ `m`).

## 1. LTE (Lifting the Exponent) в ℤ

Полностью целочисленная (без Z₂-библиотеки) форма основной формулы заметки
(лемма 2 заметки, L1, целая часть):

* `rn_gap_lte_odd` — нечётный показатель: `2^s ‖ x−1` ⟹ `2^s ‖ x^n−1` при
  нечётном n (индукция с шагом +2: `x^{n+2}−1 = x²(x^n−1) + (x²−1)`, где
  оценки `s` и `s+v₂(x+1) > s` различны);
* `rn_gap_lte_mod_four` — **главная лемма**: при `x ≡ 1 (mod 4)` и `2^s ‖ x−1`
  для всех n ≥ 1:  `2^{s+v₂(n)} ‖ x^n − 1.`
  Это целочисленная форма «равномерной LTE» `v₂(A^d − 1) = v₂(A−1) + v₂(d)`
  из леммы 2 заметки (для A = a^{2^11}, d ∈ ℤ_{≥1});
* `rn_gap_lte_even_three` — при `x ≡ 3 (mod 8)` и чётном n ≥ 2:
  `2^{2+v₂(n)} ‖ x^n − 1` (то самое `val = 2 + m₁₃` из разделов 2–3 заметки),
  вывод — через `y = x²` и главную лемму.

## 2. Применения к корню 91 (лемма 2 заметки, целочисленная форма)

* `rn_gap_residues_91` — из `x ≡ 91 (mod 2¹³)` следуют `2¹ ‖ x−1` и `2² ‖ x+1`
  (остатки по модулю малых степеней определяются классом 91);
* `rn_gap_lte_2048` — **`2¹³ ‖ x²⁰⁴⁸ − 1`**: машино-проверяемая форма ядра
  леммы 2 заметки (`A = a^{2¹¹} = 1 + 2¹³·A₀`, A₀ нечётно);
* `rn_gap_lte_2048_uniform` — равномерная форма для всех n:
  `2^{13+v₂(n)} ‖ x^{2048n} − 1` — «LTE-тень» утверждения `v₂(A^d − 1) = 13 + v₂(d)`
  для целых d ≥ 1.

## 3. Канцелляция степени 13 и слоёная формула (L5, Prop. 7 заметки)

* `rn_gap_h_poly` — при `x ≡ 8283 (mod 2¹⁴)` (поднятый по Гензелю корень):
  `2¹⁴ ∣ x¹³ + x + 90` (т.е. `h(x) = x¹³ + x + 90 ≡ 0` в классе a);
* `rn_gap_cancel_delta` — **`2¹³ ‖ x¹³ + 2x − 1`**: целочисленная форма равенства
  `a¹³ + u = δ`, `v₂(δ) = 13` (`u = 2a − 1`, `δ = a − 91`): из `x¹³+2x−1 =
  (x¹³+x+90) + (x−91)`, где первое слагаемое делится на 2¹⁴, а второе имеет
  точную оценку 13;
* `rn_gap_layer_low` / `rn_gap_layer_high` — **Proposition 7 заметки в решётке**:
  для `x ≡ 8283 (mod 2¹⁴)`, чётного n ≥ 1, `2^m ‖ n` (m ≥ 1):
  `m ≤ 10 ⟹ 2^{2+m} ‖ x^{n+13} + 2x − 1`;  `m ≥ 12 ⟹ 2¹³ ‖ x^{n+13} + 2x − 1`.
  Случай m = 11 (средний слой) этими сравнениями не решается — в нём и сидит
  цифровое условие κ (Corollary 6/11 заметки);
* `rn_gap_lte_pow_diff` — **изометрийный движок**: при `x ≡ 1 (mod 4)`, `2^s ‖ x−1`,
  для `V ≤ U`:  `2^{s+v₂(U−V)} ‖ x^U − x^V`.
  Это целочисленный скелет точной изометрии (Theorem 5 заметки) при целом сдвиге:
  `v₂(A^U − A^V) = 13 + v₂(U − V)`; «трансцендентная» часть (κ = log Z / log A,
  L2/L3 для d ∈ Z₂) требует Z₂-библиотеки exp/log, которой у проекта нет.

## 4. Окно κ mod 32: модульный движок и среднеслойные сертификаты U = 4…16

Сертифицированное в RN-GAP-2 значение κ ≡ 17 (mod 32) (v₂(κ − 1) = 4) определяет
w(U) = v₂(U − κ) = v₂(U − 17) для всех U ≤ 16: U − κ = (U − 17) − 32κ′, причём
v₂(U − 17) ≤ 4 < 5 ≤ v₂(32κ′). Поэтому для k = 13 + 2048U, U = 4…16,
предсказано: e_k = 13 + v₂(U − 17), val = 1 + e_k (все e_k < k). Ниже — машинные
сертификаты всех тринадцати точек (U = 4…16, k = 8205…32781) в s- и N-форме,
согласованные с этим окном; в RN-GAP-4 были U = 1,2,3 (k = 2061, 4109, 6157).

Инженерный приём (в духе находки RN-GAP-4 «decide vs norm_num»): вместо полного
s_k вычисляется **модульная рекуррентность** `rn_gap_s_mod M k` (s_k mod M,
малые числа); леммы согласованности переносят её к s_k по модулю 2^{t+1}, после
чего точная оценка устанавливается проверками на малых числах. Это убирает
килобайтные-мегабайтные термы больших сертификатов.

Политика файла: 0 sorry/axiom/admit/native_decide; числовые проверки — `decide`
(ядро), структурные леммы — обычные термы. -/

noncomputable section

set_option maxRecDepth 2000000

namespace Rnagell

-- =====================================================================
-- 0. Инфраструктура: HasV2 и правила
-- =====================================================================

/-- `HasV2 a s` — точная 2-адическая оценка: `2^s ∣ a`, но `2^{s+1} ∤ a`.
`abbrev` (reducible) — чтобы `decide` видел структуру (Decidable-синтез). -/
abbrev HasV2 (a : ℤ) (s : ℕ) : Prop := (2 : ℤ) ^ s ∣ a ∧ ¬ (2 : ℤ) ^ (s + 1) ∣ a

/-- `HasV2 a 0` ⟺ a нечётно. -/
lemma rn_gap_hasV2_zero (a : ℤ) : HasV2 a 0 ↔ Odd a := by
  constructor
  · intro h
    rcases Int.even_or_odd' a with ⟨k, hk | hk⟩
    · exfalso
      exact h.2 ⟨k, by rw [hk]; ring⟩
    · exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    constructor
    · rw [pow_zero]
      exact one_dvd _
    · rintro ⟨c, hc⟩
      norm_num at hc
      omega

/-- Носитель точной оценки ненулевой. -/
lemma rn_gap_hasV2_ne_zero {a : ℤ} {s : ℕ} (h : HasV2 a s) : a ≠ 0 := by
  rintro rfl
  exact h.2 (dvd_zero _)

/-- Мультипликативность: оценки складываются. -/
lemma rn_gap_hasV2_mul {a b : ℤ} {s t : ℕ} (ha : HasV2 a s) (hb : HasV2 b t) :
    HasV2 (a * b) (s + t) := by
  obtain ⟨a', ha'⟩ := ha.1
  obtain ⟨b', hb'⟩ := hb.1
  have hoda : Odd a' := by
    rcases Int.even_or_odd' a' with ⟨q, hq | hq⟩
    · exfalso
      apply ha.2
      refine ⟨q, ?_⟩
      rw [ha', hq, pow_succ]
      ring
    · exact ⟨q, hq⟩
  have hodb : Odd b' := by
    rcases Int.even_or_odd' b' with ⟨q, hq | hq⟩
    · exfalso
      apply hb.2
      refine ⟨q, ?_⟩
      rw [hb', hq, pow_succ]
      ring
    · exact ⟨q, hq⟩
  constructor
  · refine ⟨a' * b', ?_⟩
    rw [ha', hb', pow_add]
    ring
  · rintro ⟨c, hc⟩
    have hmul : (2 : ℤ) ^ (s + t) * (a' * b') = (2 : ℤ) ^ (s + t) * (2 * c) := by
      calc (2 : ℤ) ^ (s + t) * (a' * b')
          = ((2 : ℤ) ^ s * (2 : ℤ) ^ t) * (a' * b') := by rw [pow_add]
        _ = ((2 : ℤ) ^ s * a') * ((2 : ℤ) ^ t * b') := by ring
        _ = a * b := by rw [← ha', ← hb']
        _ = (2 : ℤ) ^ (s + t + 1) * c := hc
        _ = (2 : ℤ) ^ (s + t) * (2 * c) := by rw [pow_succ]; ring
    have h2c : a' * b' = 2 * c :=
      mul_left_cancel₀ (pow_ne_zero (s + t) (by norm_num : (2 : ℤ) ≠ 0)) hmul
    obtain ⟨q, hq⟩ := hoda.mul hodb
    omega

/-- Умножение на нечётное не меняет оценку. -/
lemma rn_gap_hasV2_mul_odd {a b : ℤ} {s : ℕ} (ha : Odd a) (hb : HasV2 b s) :
    HasV2 (a * b) s := by
  have h := rn_gap_hasV2_mul ((rn_gap_hasV2_zero a).mpr ha) hb
  simpa using h

/-- Минимальность: при разных оценках оценка суммы равна меньшей. -/
lemma rn_gap_hasV2_add_of_lt {a b : ℤ} {s t : ℕ} (ha : HasV2 a s) (hb : HasV2 b t)
    (hst : s < t) : HasV2 (a + b) s := by
  constructor
  · exact dvd_add ha.1 (dvd_trans (pow_dvd_pow 2 (le_of_lt hst)) hb.1)
  · intro hd
    have hb' : (2 : ℤ) ^ (s + 1) ∣ b :=
      dvd_trans (pow_dvd_pow 2 (Nat.succ_le_of_lt hst)) hb.1
    have hab : (2 : ℤ) ^ (s + 1) ∣ (a + b) - b := dvd_sub hd hb'
    rw [add_sub_cancel_right] at hab
    exact ha.2 hab

/-- Поглощение: слагаемое, делящееся на 2^{s+1}, не меняет точной оценки s. -/
lemma rn_gap_hasV2_add_of_dvd {a b : ℤ} {s : ℕ} (ha : HasV2 a s)
    (hb : (2 : ℤ) ^ (s + 1) ∣ b) : HasV2 (a + b) s := by
  constructor
  · exact dvd_add ha.1 (dvd_trans (pow_dvd_pow 2 (Nat.le_succ s)) hb)
  · intro hd
    have hab : (2 : ℤ) ^ (s + 1) ∣ (a + b) - b := dvd_sub hd hb
    rw [add_sub_cancel_right] at hab
    exact ha.2 hab

/-- Перенос оценки по сравнимой разности (модулю 2^{s+1}). -/
lemma rn_gap_hasV2_of_dvd_sub {a b : ℤ} {s : ℕ} (ha : HasV2 a s)
    (h : (2 : ℤ) ^ (s + 1) ∣ a - b) : HasV2 b s := by
  constructor
  · have h1 : (2 : ℤ) ^ s ∣ a - b := dvd_trans (pow_dvd_pow 2 (Nat.le_succ s)) h
    have h2 : (2 : ℤ) ^ s ∣ a - (a - b) := dvd_sub ha.1 h1
    rwa [sub_sub_cancel] at h2
  · intro hb
    have h2 : (2 : ℤ) ^ (s + 1) ∣ b + (a - b) := dvd_add hb h
    have h2' : (2 : ℤ) ^ (s + 1) ∣ a := by
      convert h2 using 1
      ring
    exact ha.2 h2'

/-- Половина: из оценки k+1 у 2m следует оценка k у m. -/
lemma rn_gap_hasV2_two_mul_succ {m k : ℕ}
    (h : HasV2 ((2 : ℤ) * (m : ℤ)) (k + 1)) : HasV2 (m : ℤ) k := by
  constructor
  · obtain ⟨c, hc⟩ := h.1
    refine ⟨c, ?_⟩
    have h2 : (2 : ℤ) * (m : ℤ) = (2 : ℤ) * ((2 : ℤ) ^ k * c) := by
      rw [hc, pow_succ]
      ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
  · intro hd
    obtain ⟨d, hd⟩ := hd
    apply h.2
    refine ⟨d, ?_⟩
    rw [hd, pow_succ]
    ring

/-- Константа + слагаемое, заведомо делящееся на 2^{s+1}: оценка сохраняется. -/
lemma rn_gap_hasV2_of_const_add (c : ℤ) (s : ℕ) (hc : HasV2 c s) (t : ℤ) :
    HasV2 (c + 2 ^ (s + 1) * t) s := by
  have hsub : (2 : ℤ) ^ (s + 1) ∣ c - (c + 2 ^ (s + 1) * t) := ⟨-t, by ring⟩
  exact rn_gap_hasV2_of_dvd_sub hc hsub

/-- Из делимости 4 ∣ y−1: `2¹ ‖ y+1`. -/
lemma rn_gap_hasV2_one_add (y : ℤ) (h4 : (2 : ℤ) ^ 2 ∣ y - 1) : HasV2 (y + 1) 1 := by
  obtain ⟨t, ht⟩ := h4
  norm_num at ht
  have hy : y + 1 = 2 * (2 * t + 1) := by linarith
  constructor
  · refine ⟨2 * t + 1, ?_⟩
    rw [hy]
    ring
  · intro hd
    obtain ⟨c, hc⟩ := hd
    rw [hy] at hc
    norm_num at hc
    omega

/-- Из `4 ∣ x−1` следует `4 ∣ x^n − 1` (геометрическая сумма). -/
lemma rn_gap_pow_mod_four (x : ℤ) (h4 : (2 : ℤ) ^ 2 ∣ x - 1) (n : ℕ) :
    (2 : ℤ) ^ 2 ∣ x ^ n - 1 := by
  have h : (2 : ℤ) ^ 2 ∣ (x - 1) * (∑ i ∈ Finset.range n, x ^ i) :=
    dvd_mul_of_dvd_left h4 _
  rwa [mul_geom_sum] at h

/-- Из `4 ∣ x−1` следует нечётность x. -/
lemma rn_gap_odd_of_four_dvd (x : ℤ) (h4 : (2 : ℤ) ^ 2 ∣ x - 1) : Odd x := by
  obtain ⟨t, ht⟩ := h4
  norm_num at ht
  exact ⟨2 * t, by linarith⟩

-- =====================================================================
-- 1. LTE в ℤ: нечётный показатель, главная лемма (x ≡ 1 mod 4),
--    чётный показатель при x ≡ 3 (mod 8)
-- =====================================================================

/-- LTE, нечётный показатель: `2^s ‖ x−1` ⟹ `2^s ‖ x^n − 1` для нечётного n.
Индукция с шагом +2: `x^{n+2}−1 = x²(x^n−1) + (x²−1)`; оценки s и s+v₂(x+1) > s
различны, поэтому оценка суммы равна s. -/
lemma rn_gap_lte_odd (x : ℤ) (s u : ℕ) (hs : 1 ≤ s) (h1 : HasV2 (x - 1) s)
    (h2 : HasV2 (x + 1) u) (hu : 1 ≤ u) :
    ∀ m : ℕ, HasV2 (x ^ (2 * m + 1) - 1) s := by
  have hxodd : Odd x := by
    have h2dvd : (2 : ℤ) ^ 1 ∣ x - 1 := dvd_trans (pow_dvd_pow 2 hs) h1.1
    obtain ⟨c, hc⟩ := h2dvd
    norm_num at hc
    exact ⟨c, by linarith⟩
  have hsq : Odd (x ^ 2) := hxodd.pow
  intro m
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have hA : HasV2 (x ^ 2 * (x ^ (2 * m + 1) - 1)) s :=
      rn_gap_hasV2_mul_odd hsq ih
    have hB : HasV2 (x ^ 2 - 1) (s + u) := by
      have hmul := rn_gap_hasV2_mul h1 h2
      have hfac : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      rw [hfac] at hmul
      exact hmul
    have hsum := rn_gap_hasV2_add_of_lt hA hB (by omega : s < s + u)
    have hgoal : x ^ 2 * (x ^ (2 * m + 1) - 1) + (x ^ 2 - 1)
        = x ^ (2 * (m + 1) + 1) - 1 := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add]
      ring
    rwa [hgoal] at hsum

/-- ГЛАВНАЯ LTE-ЛЕММА (целочисленная форма леммы 2 заметки, L1).
При `x ≡ 1 (mod 4)` и `2^s ‖ x−1` для всех n ≥ 1:  `2^{s+v₂(n)} ‖ x^n − 1`.

Индукция по n: нечётный случай — `rn_gap_lte_odd`; чётный n = 2q — разложение
`x^{2q}−1 = (x^q−1)(x^q+1)`, где `x^q ≡ 1 (mod 4)`, т.е. `2¹ ‖ x^q+1`. -/
lemma rn_gap_lte_mod_four (x : ℤ) (s : ℕ) (hs : 2 ≤ s) (hx : HasV2 (x - 1) s) :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, HasV2 (n : ℤ) k → HasV2 (x ^ n - 1) (s + k) := by
  have h4 : (2 : ℤ) ^ 2 ∣ x - 1 := dvd_trans (pow_dvd_pow 2 hs) hx.1
  have hxodd : Odd x := rn_gap_odd_of_four_dvd x h4
  have h2one : HasV2 (x + 1) 1 := rn_gap_hasV2_one_add x h4
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k hk
    rcases Nat.even_or_odd n with hne | hno
    · -- n = 2q
      obtain ⟨q, hq⟩ := hne
      have hn2q : n = 2 * q := by omega
      have hq1 : 1 ≤ q := by omega
      have hq_lt : q < n := by omega
      have hk1 : 1 ≤ k := by
        by_contra hklt
        have hk0 : k = 0 := by omega
        apply hk.2
        rw [hk0]
        show (2 : ℤ) ^ 1 ∣ (n : ℤ)
        rw [hn2q]
        push_cast
        exact ⟨(q : ℤ), by ring⟩
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hm' : HasV2 ((2 : ℤ) * (q : ℤ)) (k' + 1) := by
        rw [hk'] at hk
        rw [hn2q] at hk
        push_cast at hk
        exact hk
      have hqk : HasV2 (q : ℤ) k' := rn_gap_hasV2_two_mul_succ hm'
      have hIH : HasV2 (x ^ q - 1) (s + k') := ih q hq_lt hq1 k' hqk
      have hq4 : (2 : ℤ) ^ 2 ∣ x ^ q - 1 := rn_gap_pow_mod_four x h4 q
      have hq1' : HasV2 (x ^ q + 1) 1 := rn_gap_hasV2_one_add (x ^ q) hq4
      have hmul : HasV2 ((x ^ q - 1) * (x ^ q + 1)) (s + k' + 1) :=
        rn_gap_hasV2_mul hIH hq1'
      have hgoal : (x ^ q - 1) * (x ^ q + 1) = x ^ n - 1 := by
        rw [hn2q, show 2 * q = q * 2 by omega, pow_mul]
        ring
      rw [hgoal] at hmul
      have hval : s + k' + 1 = s + k := by omega
      rwa [hval] at hmul
    · -- n нечётно: k = 0
      have hk0 : k = 0 := by
        by_contra hkne
        have hk1 : 1 ≤ k := by omega
        have h2dvd : (2 : ℤ) ^ 1 ∣ (n : ℤ) := dvd_trans (pow_dvd_pow 2 hk1) hk.1
        have hn2 : (2 : ℕ) ∣ n := by
          rw [← Int.natCast_dvd_natCast]
          exact h2dvd
        have heven : Even n := even_iff_two_dvd.mpr hn2
        exact (Nat.not_even_iff_odd.mpr hno) heven
      obtain ⟨m, hm⟩ := hno
      have hmain : HasV2 (x ^ (2 * m + 1) - 1) s :=
        rn_gap_lte_odd x s 1 (by omega) hx h2one le_rfl m
      have hnm : n = 2 * m + 1 := hm
      rw [← hnm] at hmain
      rw [hk0, Nat.add_zero]
      exact hmain

/-- LTE для `x ≡ 3 (mod 8)` и чётного n: `2^{2+v₂(n)} ‖ x^n − 1`.
Вывод: `y = x²` удовлетворяет `2³ ‖ y−1` и `y ≡ 1 (mod 4)`; главная лемма даёт
`2^{3+v₂(q)} ‖ y^q − 1`, где n = 2q, а v₂(n) = v₂(q) + 1. -/
lemma rn_gap_lte_even_three (x : ℤ) (h1 : HasV2 (x - 1) 1) (h2 : HasV2 (x + 1) 2) :
    ∀ n : ℕ, Even n → 1 ≤ n → ∀ k : ℕ, HasV2 (n : ℤ) k → HasV2 (x ^ n - 1) (2 + k) := by
  intro n hne hn k hk
  obtain ⟨q, hq⟩ := hne
  have hn2q : n = 2 * q := by omega
  have hq1 : 1 ≤ q := by omega
  have hk1 : 1 ≤ k := by
    by_contra hklt
    have hk0 : k = 0 := by omega
    apply hk.2
    rw [hk0]
    show (2 : ℤ) ^ 1 ∣ (n : ℤ)
    rw [hn2q]
    push_cast
    exact ⟨(q : ℤ), by ring⟩
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm' : HasV2 ((2 : ℤ) * (q : ℤ)) (k' + 1) := by
    rw [hk'] at hk
    rw [hn2q] at hk
    push_cast at hk
    exact hk
  have hqk : HasV2 (q : ℤ) k' := rn_gap_hasV2_two_mul_succ hm'
  have hy3 : HasV2 (x ^ 2 - 1) 3 := by
    have hmul := rn_gap_hasV2_mul h1 h2
    have hfac : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
    rw [hfac] at hmul
    norm_num at hmul
    exact hmul
  have hmain : HasV2 ((x ^ 2) ^ q - 1) (3 + k') :=
    rn_gap_lte_mod_four (x ^ 2) 3 (by norm_num) hy3 q hq1 k' hqk
  have hgoal : (x ^ 2) ^ q = x ^ n := by
    rw [hn2q]
    rw [pow_mul]
  rw [hgoal] at hmain
  have hval : 3 + k' = 2 + k := by omega
  rwa [hval] at hmain

-- =====================================================================
-- 2. Применения: x ≡ 91 (mod 2¹³) — оценки малых остатков,
--    2¹³ ‖ x²⁰⁴⁸ − 1 и её равномерная форма
-- =====================================================================

/-- Из `x ≡ 91 (mod 2¹³)`: `2¹ ‖ x−1` и `2² ‖ x+1` (остатки 90 и 92). -/
lemma rn_gap_residues_91 (x : ℤ) (hx : (2 : ℤ) ^ 13 ∣ x - 91) :
    HasV2 (x - 1) 1 ∧ HasV2 (x + 1) 2 := by
  obtain ⟨t, ht⟩ := hx
  have hx1 : x = 91 + 2 ^ 13 * t := by linarith [ht]
  constructor
  · have heq : x - 1 = 8282 + 2 ^ 2 * (2 ^ 11 * t - 2048) := by rw [hx1]; ring
    rw [heq]
    exact rn_gap_hasV2_of_const_add 8282 1 (by decide) (2 ^ 11 * t - 2048)
  · have heq : x + 1 = 8284 + 2 ^ 3 * (2 ^ 10 * t - 1024) := by rw [hx1]; ring
    rw [heq]
    exact rn_gap_hasV2_of_const_add 8284 2 (by decide) (2 ^ 10 * t - 1024)

/-- **`2¹³ ‖ x²⁰⁴⁸ − 1`** при `x ≡ 91 (mod 2¹³)`: целочисленная форма ядра
леммы 2 заметки (`A = a^{2¹¹}`, `v₂(A−1) = 13`). -/
lemma rn_gap_lte_2048 (x : ℤ) (h1 : HasV2 (x - 1) 1) (h2 : HasV2 (x + 1) 2) :
    HasV2 (x ^ 2048 - 1) 13 := by
  have hk : HasV2 ((2048 : ℕ) : ℤ) 11 := by decide
  have h := rn_gap_lte_even_three x h1 h2 2048 (by decide) (by norm_num) 11 hk
  norm_num at h
  exact h

/-- Равномерная форма: для `x ≡ 91 (mod 2¹³)` и всех n ≥ 1
`2^{13+v₂(n)} ‖  x^{2048n} − 1` — целочисленная «тень» L1. -/
lemma rn_gap_lte_2048_uniform (x : ℤ) (hx : (2 : ℤ) ^ 13 ∣ x - 91) :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, HasV2 (n : ℤ) k → HasV2 (x ^ (2048 * n) - 1) (13 + k) := by
  obtain ⟨h1, h2⟩ := rn_gap_residues_91 x hx
  have h2048 : HasV2 (x ^ 2048 - 1) 13 := rn_gap_lte_2048 x h1 h2
  intro n hn k hk
  have hmain := rn_gap_lte_mod_four (x ^ 2048) 13 (by norm_num) h2048 n hn k hk
  have hgoal : (x ^ 2048) ^ n = x ^ (2048 * n) := by rw [pow_mul]
  rwa [hgoal] at hmain

-- =====================================================================
-- 3. Канцелляция степени 13 и слоёная формула (L5 в решётке)
-- =====================================================================

/-- Многочлен `h(x) = x¹³ + x + 90` обращается в 0 по модулю 2¹⁴ в классе
поднятого корня 8283: из `x ≡ 8283 (mod 2¹⁴)` следует `2¹⁴ ∣ x¹³ + x + 90`. -/
lemma rn_gap_h_poly (x : ℤ) (hx : (2 : ℤ) ^ 14 ∣ x - 8283) :
    (2 : ℤ) ^ 14 ∣ x ^ 13 + x + 90 := by
  have h1 : (2 : ℤ) ^ 14 ∣ x ^ 13 - 8283 ^ 13 :=
    dvd_trans hx (sub_dvd_pow_sub_pow x 8283 13)
  have h2 : (2 : ℤ) ^ 14 ∣ (8283 : ℤ) ^ 13 + 8283 + 90 := by decide
  have h3 : (2 : ℤ) ^ 14 ∣
      (x ^ 13 - 8283 ^ 13) + (x - 8283) + ((8283 : ℤ) ^ 13 + 8283 + 90) :=
    dvd_add (dvd_add h1 hx) h2
  convert h3 using 1
  ring

/-- **`2¹³ ‖ x¹³ + 2x − 1`** при `x ≡ 8283 (mod 2¹⁴)` — целочисленная форма
канцелляционного тождества `a¹³ + u = δ` (`v₂(δ) = 13`, `u = 2a−1`):
`x¹³+2x−1 = (x¹³+x+90) + (x−91)`, первое слагаемое `≡ 0 (mod 2¹⁴)`,
второе имеет точную оценку 13. -/
lemma rn_gap_cancel_delta (x : ℤ) (hx : (2 : ℤ) ^ 14 ∣ x - 8283) :
    HasV2 (x ^ 13 + 2 * x - 1) 13 := by
  have hB : HasV2 (x - 91) 13 := by
    obtain ⟨t, ht⟩ := hx
    have heq : x - 91 = 8192 + 2 ^ 14 * t := by linarith [ht]
    rw [heq]
    exact rn_gap_hasV2_of_const_add 8192 13 (by decide) t
  have hA : (2 : ℤ) ^ (13 + 1) ∣ x ^ 13 + x + 90 := rn_gap_h_poly x hx
  have hsum := rn_gap_hasV2_add_of_dvd hB hA
  convert hsum using 1
  ring

/-- Из `x ≡ 8283 (mod 2¹⁴)`: `2¹ ‖ x−1`, `2² ‖ x+1`. -/
lemma rn_gap_residues_8283 (x : ℤ) (hx : (2 : ℤ) ^ 14 ∣ x - 8283) :
    HasV2 (x - 1) 1 ∧ HasV2 (x + 1) 2 := by
  obtain ⟨t, ht⟩ := hx
  have hx1 : x = 8283 + 2 ^ 14 * t := by linarith [ht]
  constructor
  · have heq : x - 1 = 8282 + 2 ^ 2 * (2 ^ 12 * t) := by rw [hx1]; ring
    rw [heq]
    exact rn_gap_hasV2_of_const_add 8282 1 (by decide) (2 ^ 12 * t)
  · have heq : x + 1 = 8284 + 2 ^ 3 * (2 ^ 11 * t) := by rw [hx1]; ring
    rw [heq]
    exact rn_gap_hasV2_of_const_add 8284 2 (by decide) (2 ^ 11 * t)

/-- **Слоёная формула L5 (нижние слои), Proposition 7 заметки в решётке.**
При `x ≡ 8283 (mod 2¹⁴)`, чётном n ≥ 1, `2^m ‖ n`, `1 ≤ m ≤ 10`:
`2^{2+m} ‖ x^{n+13} + 2x − 1`.  (Здесь k = n + 13, m = m₁₃ = v₂(k − 13);
n = k − 13 чётно, поскольку k ≡ 5 (mod 8).) -/
lemma rn_gap_layer_low (x : ℤ) (hx : (2 : ℤ) ^ 14 ∣ x - 8283) :
    ∀ n : ℕ, Even n → 1 ≤ n → ∀ m : ℕ, HasV2 (n : ℤ) m → m ≤ 10 →
      HasV2 (x ^ (n + 13) + 2 * x - 1) (2 + m) := by
  obtain ⟨h1, h2⟩ := rn_gap_residues_8283 x hx
  intro n hne hn m hm hm10
  have hxodd : Odd x := by
    obtain ⟨c, hc⟩ := h1.1
    norm_num at hc
    exact ⟨c, by linarith⟩
  have hxn : HasV2 (x ^ n - 1) (2 + m) := rn_gap_lte_even_three x h1 h2 n hne hn m hm
  have hA : HasV2 (x ^ 13 * (x ^ n - 1)) (2 + m) :=
    rn_gap_hasV2_mul_odd (show Odd (x ^ 13) from hxodd.pow) hxn
  have hB : HasV2 (x ^ 13 + 2 * x - 1) 13 := rn_gap_cancel_delta x hx
  have hsum := rn_gap_hasV2_add_of_lt hA hB (by omega : 2 + m < 13)
  have hgoal : x ^ 13 * (x ^ n - 1) + (x ^ 13 + 2 * x - 1)
      = x ^ (n + 13) + 2 * x - 1 := by
    rw [pow_add]
    ring
  rwa [hgoal] at hsum

/-- **Слоёная формула L5 (верхние слои).** При `x ≡ 8283 (mod 2¹⁴)`, чётном
n ≥ 1, `2^m ‖ n`, `m ≥ 12`:  `2¹³ ‖ x^{n+13} + 2x − 1`. -/
lemma rn_gap_layer_high (x : ℤ) (hx : (2 : ℤ) ^ 14 ∣ x - 8283) :
    ∀ n : ℕ, Even n → 1 ≤ n → ∀ m : ℕ, HasV2 (n : ℤ) m → 12 ≤ m →
      HasV2 (x ^ (n + 13) + 2 * x - 1) 13 := by
  obtain ⟨h1, h2⟩ := rn_gap_residues_8283 x hx
  intro n hne hn m hm hm12
  have hxodd : Odd x := by
    obtain ⟨c, hc⟩ := h1.1
    norm_num at hc
    exact ⟨c, by linarith⟩
  have hxn : HasV2 (x ^ n - 1) (2 + m) := rn_gap_lte_even_three x h1 h2 n hne hn m hm
  have hA : HasV2 (x ^ 13 * (x ^ n - 1)) (2 + m) :=
    rn_gap_hasV2_mul_odd (show Odd (x ^ 13) from hxodd.pow) hxn
  have hB : HasV2 (x ^ 13 + 2 * x - 1) 13 := rn_gap_cancel_delta x hx
  have hsum := rn_gap_hasV2_add_of_lt hB hA (by omega : 13 < 2 + m)
  have hgoal : (x ^ 13 + 2 * x - 1) + x ^ 13 * (x ^ n - 1)
      = x ^ (n + 13) + 2 * x - 1 := by
    rw [pow_add]
    ring
  rwa [hgoal] at hsum

/-- **Изометрийный движок (целочисленный скелет Theorem 5 заметки).**
При `x ≡ 1 (mod 4)`, `2^s ‖ x−1`, для всех `V ≤ U`:
`2^{s+v₂(U−V)} ‖ x^U − x^V`, т.е. `v₂(A^U − A^V) = 13 + v₂(U − V)` при s = 13.
(Полная форма с κ = log Z/log A требует Z₂-библиотеки exp/log.) -/
lemma rn_gap_lte_pow_diff (x : ℤ) (s : ℕ) (hs : 2 ≤ s) (hx : HasV2 (x - 1) s) :
    ∀ U V : ℕ, V ≤ U → ∀ k : ℕ, HasV2 ((U - V : ℕ) : ℤ) k →
      HasV2 (x ^ U - x ^ V) (s + k) := by
  intro U V hVU k hk
  have hpos : 1 ≤ U - V := by
    rcases Nat.eq_zero_or_pos (U - V) with h0 | h
    · exfalso
      have hz : ((U - V : ℕ) : ℤ) = 0 := by rw [h0]; rfl
      rw [hz] at hk
      exact hk.2 (dvd_zero _)
    · exact h
  have hxd : HasV2 (x ^ (U - V) - 1) (s + k) :=
    rn_gap_lte_mod_four x s hs hx (U - V) hpos k hk
  have hxodd : Odd x := rn_gap_odd_of_four_dvd x (dvd_trans (pow_dvd_pow 2 hs) hx.1)
  have hmul : HasV2 (x ^ V * (x ^ (U - V) - 1)) (s + k) :=
    rn_gap_hasV2_mul_odd (show Odd (x ^ V) from hxodd.pow) hxd
  have hU : U = V + (U - V) := by omega
  have hpow : x ^ V * x ^ (U - V) = x ^ U := by
    rw [← pow_add, show V + (U - V) = U from hU.symm]
  have hgoal : x ^ V * (x ^ (U - V) - 1) = x ^ U - x ^ V := by
    rw [mul_sub, hpow]
    ring
  rwa [hgoal] at hmul

-- =====================================================================
-- 4. Окно κ mod 32: модульный движок и среднеслойные сертификаты U = 4…16
-- =====================================================================

/-- Модульная рекуррентность для s_k: значения в [0, M) (M ≥ 2). -/
def rn_gap_s_mod (M : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | k + 2 => (rn_gap_s_mod M (k + 1) - 2 * rn_gap_s_mod M k) % (M : ℤ)

/-- Модульная рекуррентность для t_k. -/
def rn_gap_t_mod (M : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => (rn_gap_t_mod M (k + 1) - 2 * rn_gap_t_mod M k) % (M : ℤ)

/-- Согласованность: `rn_gap_s_mod M k ≡ s_k (mod M)`. -/
lemma rn_gap_s_mod_congr (M k : ℕ) :
    rn_gap_s_mod M k ≡ lucas_s k [ZMOD (M : ℤ)] := by
  refine two_step_induction
    (P := fun k => rn_gap_s_mod M k ≡ lucas_s k [ZMOD (M : ℤ)])
    (Int.ModEq.refl 2) (Int.ModEq.refl 1) ?_ k
  intro n ih ih1
  have hstep : rn_gap_s_mod M (n + 2)
      = (rn_gap_s_mod M (n + 1) - 2 * rn_gap_s_mod M n) % (M : ℤ) := rfl
  rw [hstep]
  have h1 : (rn_gap_s_mod M (n + 1) - 2 * rn_gap_s_mod M n) % (M : ℤ)
      ≡ (rn_gap_s_mod M (n + 1) - 2 * rn_gap_s_mod M n) [ZMOD (M : ℤ)] :=
    Int.mod_modEq _ _
  have h2 : (rn_gap_s_mod M (n + 1) - 2 * rn_gap_s_mod M n)
      ≡ (lucas_s (n + 1) - 2 * lucas_s n) [ZMOD (M : ℤ)] :=
    Int.ModEq.sub ih1 (Int.ModEq.mul (Int.ModEq.refl 2) ih)
  have h3 := h1.trans h2
  rwa [← lucas_s_add_two n] at h3

/-- Согласованность: `rn_gap_t_mod M k ≡ t_k (mod M)`. -/
lemma rn_gap_t_mod_congr (M k : ℕ) :
    rn_gap_t_mod M k ≡ lucas_t k [ZMOD (M : ℤ)] := by
  refine two_step_induction
    (P := fun k => rn_gap_t_mod M k ≡ lucas_t k [ZMOD (M : ℤ)])
    (Int.ModEq.refl 0) (Int.ModEq.refl 1) ?_ k
  intro n ih ih1
  have hstep : rn_gap_t_mod M (n + 2)
      = (rn_gap_t_mod M (n + 1) - 2 * rn_gap_t_mod M n) % (M : ℤ) := rfl
  rw [hstep]
  have h1 : (rn_gap_t_mod M (n + 1) - 2 * rn_gap_t_mod M n) % (M : ℤ)
      ≡ (rn_gap_t_mod M (n + 1) - 2 * rn_gap_t_mod M n) [ZMOD (M : ℤ)] :=
    Int.mod_modEq _ _
  have h2 : (rn_gap_t_mod M (n + 1) - 2 * rn_gap_t_mod M n)
      ≡ (lucas_t (n + 1) - 2 * lucas_t n) [ZMOD (M : ℤ)] :=
    Int.ModEq.sub ih1 (Int.ModEq.mul (Int.ModEq.refl 2) ih)
  have h3 := h1.trans h2
  rwa [← lucas_t_add_two n] at h3

/-- Сертификатный трансфер (s-форма): если модульный вычет s_k mod 2^{t+1}
сравним с W, а `2^t ‖ W²+7`, то `2^t ‖ s_k²+7`. -/
lemma rn_gap_hasV2_of_mod (k t : ℕ) (W : ℤ)
    (hmod : rn_gap_s_mod (2 ^ (t + 1)) k ≡ W [ZMOD ((2 : ℤ) ^ (t + 1))])
    (hW : HasV2 (W ^ 2 + 7) t) :
    HasV2 ((lucas_s k) ^ 2 + 7) t := by
  have hsk := rn_gap_s_mod_congr (2 ^ (t + 1)) k
  have h1 : lucas_s k ≡ W [ZMOD ((2 : ℤ) ^ (t + 1))] := hsk.symm.trans hmod
  have hdvd : (2 : ℤ) ^ (t + 1) ∣ W - lucas_s k := Int.modEq_iff_dvd.mp h1
  have hsq : (2 : ℤ) ^ (t + 1) ∣ W ^ 2 - (lucas_s k) ^ 2 :=
    dvd_trans hdvd (sub_dvd_pow_sub_pow W (lucas_s k) 2)
  refine rn_gap_hasV2_of_dvd_sub hW ?_
  convert hsq using 1
  ring

/-- Сертификатный трансфер (N-форма): если `1 + t_k ≡ V (mod 2^{e+1})` и
`2^e ‖ 7V`, то `2^e ‖ 7(1+t_k)`. -/
lemma rn_gap_hasV2_of_mod_t (k e : ℕ) (V : ℤ)
    (hmod : 1 + rn_gap_t_mod (2 ^ (e + 1)) k ≡ V [ZMOD ((2 : ℤ) ^ (e + 1))])
    (hV : HasV2 (7 * V) e) :
    HasV2 (7 * (1 + lucas_t k)) e := by
  have htk := rn_gap_t_mod_congr (2 ^ (e + 1)) k
  have h1 : 1 + rn_gap_t_mod (2 ^ (e + 1)) k ≡ 1 + lucas_t k [ZMOD ((2 : ℤ) ^ (e + 1))] :=
    Int.ModEq.add (Int.ModEq.refl 1) htk
  have h2 : 1 + lucas_t k ≡ V [ZMOD ((2 : ℤ) ^ (e + 1))] := h1.symm.trans hmod
  have hdvd : (2 : ℤ) ^ (e + 1) ∣ V - (1 + lucas_t k) := Int.modEq_iff_dvd.mp h2
  refine rn_gap_hasV2_of_dvd_sub hV ?_
  have h7 := dvd_mul_of_dvd_right hdvd 7
  rwa [mul_sub] at h7

/-- Мост к N-форме заметки: при e < k оценка `2^e ‖ 7(1+t_k)` эквивалентна
`2^e ‖ 2^k + 7(1+t_k)` (член 2^k делится на 2^{e+1}). -/
lemma rn_gap_norm_form_bridge {k e : ℕ} (he : e < k)
    (h : HasV2 (7 * (1 + lucas_t k)) e) :
    HasV2 ((2 : ℤ) ^ k + 7 * (1 + lucas_t k)) e := by
  have hdvd : (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ k := pow_dvd_pow 2 (by omega)
  have hsum := rn_gap_hasV2_add_of_dvd h hdvd
  rwa [add_comm] at hsum

/-- k = 8205 (U = 4, w(4) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7 (s-форма). -/
lemma rn_gap_mid_8205_val : HasV2 ((lucas_s 8205) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 8205 14 (W := 8011) ?_ ?_ <;> decide

/-- k = 8205: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_8205_norm : HasV2 ((2 : ℤ) ^ 8205 + 7 * (1 + lucas_t 8205)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 8205 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 10253 (U = 5, w(5) = 2, e_k = 15): 2¹⁶ ‖ s_k² + 7. -/
lemma rn_gap_mid_10253_val : HasV2 ((lucas_s 10253) ^ 2 + 7) 16 := by
  refine rn_gap_hasV2_of_mod 10253 16 (W := 114507) ?_ ?_ <;> decide

/-- k = 10253: N-форма, 2¹⁵ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_10253_norm : HasV2 ((2 : ℤ) ^ 10253 + 7 * (1 + lucas_t 10253)) 15 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 10253 15 (V := 32768) ?_ ?_ <;> decide

/-- k = 12301 (U = 6, w(6) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7. -/
lemma rn_gap_mid_12301_val : HasV2 ((lucas_s 12301) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 12301 14 (W := 24395) ?_ ?_ <;> decide

/-- k = 12301: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_12301_norm : HasV2 ((2 : ℤ) ^ 12301 + 7 * (1 + lucas_t 12301)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 12301 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 14349 (U = 7, w(7) = 1, e_k = 14): 2¹⁵ ‖ s_k² + 7. -/
lemma rn_gap_mid_14349_val : HasV2 ((lucas_s 14349) ^ 2 + 7) 15 := by
  refine rn_gap_hasV2_of_mod 14349 15 (W := 65355) ?_ ?_ <;> decide

/-- k = 14349: N-форма, 2¹⁴ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_14349_norm : HasV2 ((2 : ℤ) ^ 14349 + 7 * (1 + lucas_t 14349)) 14 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 14349 14 (V := 16384) ?_ ?_ <;> decide

/-- k = 16397 (U = 8, w(8) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7. -/
lemma rn_gap_mid_16397_val : HasV2 ((lucas_s 16397) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 16397 14 (W := 8011) ?_ ?_ <;> decide

/-- k = 16397: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_16397_norm : HasV2 ((2 : ℤ) ^ 16397 + 7 * (1 + lucas_t 16397)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 16397 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 18445 (U = 9, w(9) = 3, e_k = 16): 2¹⁷ ‖ s_k² + 7. -/
lemma rn_gap_mid_18445_val : HasV2 ((lucas_s 18445) ^ 2 + 7) 17 := by
  refine rn_gap_hasV2_of_mod 18445 17 (W := 147275) ?_ ?_ <;> decide

/-- k = 18445: N-форма, 2¹⁶ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_18445_norm : HasV2 ((2 : ℤ) ^ 18445 + 7 * (1 + lucas_t 18445)) 16 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 18445 16 (V := 65536) ?_ ?_ <;> decide

/-- k = 20493 (U = 10, w(10) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7. -/
lemma rn_gap_mid_20493_val : HasV2 ((lucas_s 20493) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 20493 14 (W := 24395) ?_ ?_ <;> decide

/-- k = 20493: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_20493_norm : HasV2 ((2 : ℤ) ^ 20493 + 7 * (1 + lucas_t 20493)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 20493 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 22541 (U = 11, w(11) = 1, e_k = 14): 2¹⁵ ‖ s_k² + 7. -/
lemma rn_gap_mid_22541_val : HasV2 ((lucas_s 22541) ^ 2 + 7) 15 := by
  refine rn_gap_hasV2_of_mod 22541 15 (W := 32587) ?_ ?_ <;> decide

/-- k = 22541: N-форма, 2¹⁴ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_22541_norm : HasV2 ((2 : ℤ) ^ 22541 + 7 * (1 + lucas_t 22541)) 14 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 22541 14 (V := 16384) ?_ ?_ <;> decide

/-- k = 24589 (U = 12, w(12) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7. -/
lemma rn_gap_mid_24589_val : HasV2 ((lucas_s 24589) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 24589 14 (W := 8011) ?_ ?_ <;> decide

/-- k = 24589: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_24589_norm : HasV2 ((2 : ℤ) ^ 24589 + 7 * (1 + lucas_t 24589)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 24589 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 26637 (U = 13, w(13) = 2, e_k = 15): 2¹⁶ ‖ s_k² + 7. -/
lemma rn_gap_mid_26637_val : HasV2 ((lucas_s 26637) ^ 2 + 7) 16 := by
  refine rn_gap_hasV2_of_mod 26637 16 (W := 48971) ?_ ?_ <;> decide

/-- k = 26637: N-форма, 2¹⁵ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_26637_norm : HasV2 ((2 : ℤ) ^ 26637 + 7 * (1 + lucas_t 26637)) 15 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 26637 15 (V := 32768) ?_ ?_ <;> decide

/-- k = 28685 (U = 14, w(14) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7. -/
lemma rn_gap_mid_28685_val : HasV2 ((lucas_s 28685) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 28685 14 (W := 24395) ?_ ?_ <;> decide

/-- k = 28685: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_28685_norm : HasV2 ((2 : ℤ) ^ 28685 + 7 * (1 + lucas_t 28685)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 28685 13 (V := 8192) ?_ ?_ <;> decide

/-- k = 30733 (U = 15, w(15) = 1, e_k = 14): 2¹⁵ ‖ s_k² + 7. -/
lemma rn_gap_mid_30733_val : HasV2 ((lucas_s 30733) ^ 2 + 7) 15 := by
  refine rn_gap_hasV2_of_mod 30733 15 (W := 65355) ?_ ?_ <;> decide

/-- k = 30733: N-форма, 2¹⁴ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_30733_norm : HasV2 ((2 : ℤ) ^ 30733 + 7 * (1 + lucas_t 30733)) 14 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 30733 14 (V := 16384) ?_ ?_ <;> decide

/-- k = 32781 (U = 16, w(16) = 0, e_k = 13): 2¹⁴ ‖ s_k² + 7 —
последняя точка окна κ ≡ 17 (mod 32). -/
lemma rn_gap_mid_32781_val : HasV2 ((lucas_s 32781) ^ 2 + 7) 14 := by
  refine rn_gap_hasV2_of_mod 32781 14 (W := 8011) ?_ ?_ <;> decide

/-- k = 32781: N-форма, 2¹³ ‖ 2^k + 7(1+t_k). -/
lemma rn_gap_mid_32781_norm : HasV2 ((2 : ℤ) ^ 32781 + 7 * (1 + lucas_t 32781)) 13 := by
  apply rn_gap_norm_form_bridge
  · norm_num
  · refine rn_gap_hasV2_of_mod_t 32781 13 (V := 8192) ?_ ?_ <;> decide

end Rnagell

end
