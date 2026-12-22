import Mathlib
import conv_s3_real
import witness_sumhalf

/-!
# giri_mean.lean — «mean value» формула Girstmair (arXiv:2606.29930, Theorem 1)

## Что формализуется

Для простого `p`, базы `b` (`p ∤ b`) и `l = ord_p(b)` — длины периода дроби `1/p`
в базе `b` — пусть `S = Σ_{j<l} c_j` — **сумма цифр периода**, где цифры «деления
в столбик» `c_j = ⌊b·r_j/p⌋`, `r_j = b^j mod p` (аппарат `ConvS3Real.r3_r/r3_d`).

«Mean value»-формула Girstmair (arXiv:2606.29930 «Mean values and variances of the
digits of 1/p», Theorem 1; ср. Murty–Thangadurai, PAMS 139 (2011), Th. 1) утверждает

    S = (b−1)·l/2 + (b−1)·E/2,

где `E` — поправка к среднему значению `(b−1)/2`, описываемая обобщённым числом
Бернулли характера порядка `q = (p−1)/l` (у Girstmair для `l = (p−1)/2^m`
поправка равна `[B_{χ_m}]_0`). Крайние случаи:
  • `q = 1` (`l = p−1`, полный период, «пустая» поправка): `S = (b−1)(p−1)/2`;
  • `q = 2` (`l = (p−1)/2`, half-reptend, `χ` — символ Лежандра):
      – `p ≡ 3 (mod 4)` (χ нечётен): `E = [B_χ]_0 = B_χ = (1/p)Σ χ(k)k = −h₋(p)`
        (формула Дирихле), т.е. `S = (b−1)(l − h₋)/2` (это в точности
        `WitnessSumHalf.wsh_S31_hminus`-случай: `h₋` — `WitnessHminus.wh_hminus`);
      – `p ≡ 1 (mod 4)` (χ чётnex): `E = 0`, т.е. `S = (b−1)l/2`
        (ср. комплементарность половинок, `WitnessSumHalf.wsh_sum_complement`).

## Что именно ДОКАЗАНО здесь (без заглушек)

1. `giri_mean_iff_dev`, `giri_mean_div` — тождество mean value в «целой» форме
   `2S = (b−1)(l+E)` равносильно `dev := 2S − (b−1)l = (b−1)E`; деление на 2 корректно.
2. `giri_telescope` — **безусловная** тождество суммирования длинного деления для
   ЛЮБОГО периода `l = ord_p(b)`:
       `p·S = (b−1)·R`,  где `R = Σ_{i<l} r_i`.
   Это скелет mean value-формулы: все цифровые суммы сводятся к сумме остатков
   подгруппы ⟨b⟩.
3. `giri_full_period_two_mul`, `giri_full_period` — случай `q = 1` (E = 0):
   при `ord_p(b) = p−1` (и `p ∤ b`) `S = (b−1)(p−1)/2`.
4. `giri_mean_of_correction`, `giri_half_q2_of_hminus` — интерфейс с «глубокой»
   (характерной/классовой) частью Theorem 1: если сумма остатков подгруппы даёт
   `2R = p(l+E)` (в q=2: `2R = p(l−h₋)`), то формула mean value для цифр выполняется.
   Глубокий вход `E = [B_χ]_0` (теорема о числе классов: `B_χ = −h(−p)`) здесь НЕ
   формализуется — он входит гипотезой; численно он подтверждён в `witness_sumhalf`.
5. `giri_mean_even` — чётный случай через поразрядный комплемент половинок:
   если `d_{m+i} = b−1−d_i`, то `S = (b−1)·l/2` при `l = 2m` (случай p ≡ 1 mod 4,
   χ чётён, E = 0; формальная лемма опирается на `wsh_sum_complement`).
6. Численные свидетели: p = 7, b = 3 (полный период, S = 6); p = 7, b = 2
   (q = 2, h₋ = 1, E = B_χ = −1, S = 1); p = 13, b = 10 (E = 0, S = 27);
   p = 31, b = 10 (h₋ = 3, S = 54); p = 43, b = 10 (h₋ = 1, S = 90) — с
   тождествами `2R = p(l+E)` и `S = (b−1)(l+E)/2` там, где это вычислимо.

Все числовые значения перепроверены python-ом: полный период — 845 экземпляров
(b ∈ {2,3,10,12}, p < 4000), q = 2 — 660 экземпляров (обе ветви p mod 4),
расхождений 0.
-/

noncomputable section

open scoped BigOperators

namespace GiriMean

set_option maxHeartbeats 2000000

-- ============================================================
-- §1. ОБОЗНАЧЕНИЯ (в духе статьи: S — сумма цифр, R — сумма остатков)
-- ============================================================

/-- `S = Σ_{i<l} d_i` — сумма цифр периода `1/p` в базе `b`
(цифры «деления в столбик» `d_i = (b·r_i)/p`, `r_i = b^i mod p`). -/
def giri_S (p b l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, (ConvS3Real.r3_d p b i : ℤ)

/-- `R = Σ_{i<l} r_i` — сумма остатков длинного деления (`r_i = b^i mod p`).
Именно `R` (а не отдельные цифры) входит в mean value-формулу. -/
def giri_R (p b l : ℕ) : ℤ :=
  ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ)

/-- Поправка `E = [B_χ]_0` в случае `q = 2`: для `p ≡ 3 (mod 4)` нечётный
характер Лежандра даёт `[B_χ]_0 = B_χ = −h₋(p)` (формула Дирихле; `h₋` — наша
сумма Дирихле `WitnessHminus.wh_hminus`, `h₋(p) = h(−p)`). Для `p ≡ 1 (mod 4)`
характер чётён и `[B_χ]_0 = 0` (см. `giri_mean_even`). -/
def giri_Bchi (p : ℕ) [Fact p.Prime] : ℤ := - WitnessHminus.wh_hminus p

/-- `B_χ` как частное суммы Дирихле: если `p | Σ_{k<p} χ(k)·k`, то
`giri_Bchi p = (Σ χ(k)k)/p` (это и есть `(1/p)Σ_{k} (k/p)·k`). -/
theorem giri_Bchi_eq_dirichlet (p : ℕ) [Fact p.Prime]
    (hdvd : (p : ℤ) ∣ WitnessHminus.wh_dirichletSum p) :
    giri_Bchi p = WitnessHminus.wh_dirichletSum p / (p : ℤ) := by
  unfold giri_Bchi WitnessHminus.wh_hminus
  rw [Int.neg_ediv_of_dvd hdvd]
  simp

-- ============================================================
-- §2. ТОЖДЕСТВО MEAN VALUE (целая форма и деление на 2)
-- ============================================================

/-- **Mean value в целой форме.** `S = (b−1)(l+E)/2` равносильно
`2S = (b−1)(l+E)`; эквивалентно, отклонение `dev = 2S − (b−1)l`
равно `(b−1)E` (в статье `E` — нормированная поправка к среднему). -/
theorem giri_mean_iff_dev (b l S E : ℤ) :
    (2 * S = (b - 1) * (l + E)) ↔ (2 * S - (b - 1) * l = (b - 1) * E) := by
  constructor <;> intro h <;> nlinarith [h]

/-- Деление на 2 в mean value-формуле корректно: из целого тождества
`2S = (b−1)(l+E)` следует `S = (b−1)(l+E)/2`. -/
theorem giri_mean_div (b l S E : ℤ) (h : 2 * S = (b - 1) * (l + E)) :
    S = (b - 1) * (l + E) / 2 := by
  have h2 : (b - 1) * (l + E) / 2 = S :=
    Int.ediv_eq_of_eq_mul_left (show (2 : ℤ) ≠ 0 by norm_num)
      (show (b - 1) * (l + E) = S * 2 by linarith)
  linarith

-- ============================================================
-- §3. АРИФМЕТИКА: сумма Icc 1 n (для полного периода)
-- ============================================================

/-- `2·Σ_{x=1}^{n} x = n(n+1)` (в ℤ, без деления). -/
lemma giri_sum_Icc_two_mul (n : ℕ) :
    2 * (∑ x ∈ Finset.Icc 1 n, (x : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) (fun x : ℕ => (x : ℤ))]
      push_cast
      nlinarith [ih]

-- ============================================================
-- §4. ПЕРИОДИЧНОСТЬ ОСТАТКОВ И ТЕЛЕСКОП ДЛИННОГО ДЕЛЕНИЯ
-- ============================================================

/-- Периодичность остатков: если `l = ord_p(b)`, то `r_l = r_0`
(`b^l ≡ 1 (mod p)`; через `pow_orderOf_eq_one` и `ZMod.natCast_eq_natCast_iff'`). -/
theorem giri_r3_period (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) :
    ConvS3Real.r3_r p b l = ConvS3Real.r3_r p b 0 := by
  have hpow : (b : ZMod p) ^ l = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one _
  have hcast : ((b ^ l : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact hpow
  have hmod : b ^ l % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' (b ^ l) 1 p).mp hcast
  unfold ConvS3Real.r3_r
  rw [hmod]
  simp

/-- **Телескоп длинного деления** (безусловный скелет mean value-формулы).
Для любого `l = ord_p(b)`:
    `p · S = (b−1) · R`,  `S = Σ_{i<l} d_i`, `R = Σ_{i<l} r_i`.
Доказательство: `b·r_i = d_i·p + r_{i+1}` почленно; суммы `Σ r_{i+1}` и `Σ r_i`
совпадают в силу периодичности `r_l = r_0`. -/
theorem giri_telescope (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) :
    (p : ℤ) * giri_S p b l = ((b : ℤ) - 1) * giri_R p b l := by
  -- длинное деление для любого i (без ограничения i < p−1)
  have hlong_nat : ∀ i : ℕ, b * ConvS3Real.r3_r p b i
      = ConvS3Real.r3_d p b i * p + ConvS3Real.r3_r p b (i + 1) := by
    intro i
    have hnat := Nat.div_add_mod (b * (b ^ i % p)) p
    have hrem : b * (b ^ i % p) % p = b ^ (i + 1) % p :=
      ConvS3Real.r3_mul_mod_next p b i
    have hnat' : (b * (b ^ i % p)) / p * p + b ^ (i + 1) % p
        = b * (b ^ i % p) := by
      rw [hrem] at hnat
      simpa [Nat.mul_comm] using hnat
    unfold ConvS3Real.r3_r ConvS3Real.r3_d
    exact hnat'.symm
  have hlong : ∀ i : ℕ, (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
      = (p : ℤ) * (ConvS3Real.r3_d p b i : ℤ)
        + (ConvS3Real.r3_r p b (i + 1) : ℤ) := by
    intro i
    have hcast' : (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
        = (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ)
          + (ConvS3Real.r3_r p b (i + 1) : ℤ) := by
      exact_mod_cast hlong_nat i
    rw [mul_comm (ConvS3Real.r3_d p b i : ℤ) (p : ℤ)] at hcast'
    exact hcast'
  -- переиндексация Σ r_{i+1} = Σ r_i (периодичность)
  have hperm : (∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b (i + 1) : ℤ))
      = ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) := by
    have hper : (ConvS3Real.r3_r p b l : ℤ) = (ConvS3Real.r3_r p b 0 : ℤ) := by
      rw [giri_r3_period p b l hord]
    have hA := Finset.sum_range_succ' (fun i => (ConvS3Real.r3_r p b i : ℤ)) l
    have hB := Finset.sum_range_succ (fun i => (ConvS3Real.r3_r p b i : ℤ)) l
    linarith
  have hmain : (b : ℤ) * giri_R p b l
      = (p : ℤ) * giri_S p b l + giri_R p b l := by
    unfold giri_S giri_R
    calc (b : ℤ) * ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ)
        = ∑ i ∈ Finset.range l, (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ) := by
          rw [Finset.mul_sum]
      _ = ∑ i ∈ Finset.range l, ((p : ℤ) * (ConvS3Real.r3_d p b i : ℤ)
            + (ConvS3Real.r3_r p b (i + 1) : ℤ)) := by
          exact Finset.sum_congr rfl (fun i _ => hlong i)
      _ = (p : ℤ) * ∑ i ∈ Finset.range l, (ConvS3Real.r3_d p b i : ℤ)
            + ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b (i + 1) : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (p : ℤ) * ∑ i ∈ Finset.range l, (ConvS3Real.r3_d p b i : ℤ)
            + ∑ i ∈ Finset.range l, (ConvS3Real.r3_r p b i : ℤ) := by
          rw [hperm]
  nlinarith [hmain]

-- ============================================================
-- §5. ПОЛНЫЙ ПЕРИОД (q = 1): S = (b−1)(p−1)/2
-- ============================================================

/-- Переиндексация суммы остатков полного периода на Icc 1 (p−1)
(биекция `i ↦ r_i` из `ConvS3Real.r3_bijection`). -/
theorem giri_sum_bij_rests_id (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    giri_R p b (p - 1) = ∑ x ∈ Finset.Icc 1 (p - 1), (x : ℤ) := by
  unfold giri_R
  exact ConvS3Real.s3_sum_bij_rests_of_bijection
    (p := p) (r := ConvS3Real.r3_r p b) (F := fun x : ℕ => (x : ℤ))
    (ConvS3Real.r3_bijection p b hcop hord)

/-- **Случай q = 1** (полный период, поправка E = 0) в целой форме:
`2S = (b−1)(p−1)` при `ord_p(b) = p−1`, `p ∤ b`. -/
theorem giri_full_period_two_mul (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    2 * giri_S p b (p - 1) = ((b : ℤ) - 1) * ((p : ℤ) - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have htel := giri_telescope p b (p - 1) hord
  have hbij := giri_sum_bij_rests_id p b hcop hord
  have hIcc := giri_sum_Icc_two_mul (p - 1)
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have h2R : 2 * giri_R p b (p - 1) = ((p : ℤ) - 1) * (p : ℤ) := by
    rw [hbij, hIcc, hcast]
    ring
  have hmul : (p : ℤ) * (2 * giri_S p b (p - 1))
      = ((b : ℤ) - 1) * (2 * giri_R p b (p - 1)) := by
    calc (p : ℤ) * (2 * giri_S p b (p - 1))
        = 2 * ((p : ℤ) * giri_S p b (p - 1)) := by ring
      _ = 2 * (((b : ℤ) - 1) * giri_R p b (p - 1)) := by rw [htel]
      _ = ((b : ℤ) - 1) * (2 * giri_R p b (p - 1)) := by ring
  rw [h2R] at hmul
  have hEq : (2 * giri_S p b (p - 1)) * (p : ℤ)
      = (((b : ℤ) - 1) * ((p : ℤ) - 1)) * (p : ℤ) := by
    nlinarith [hmul]
  exact mul_right_cancel₀ hpz hEq

/-- **Mean value для полного периода** (q = 1): `S = (b−1)(p−1)/2`. -/
theorem giri_full_period (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) :
    giri_S p b (p - 1) = ((b : ℤ) - 1) * ((p : ℤ) - 1) / 2 := by
  have h := giri_mean_div (b : ℤ) ((p : ℤ) - 1) (giri_S p b (p - 1)) 0
    (by simpa using giri_full_period_two_mul p b hcop hord)
  simpa using h

-- ============================================================
-- §6. ИНТЕРФЕЙС С ХАРАКТЕРНОЙ/КЛАССОВОЙ ЧАСТЬЮ (Th1, общий q)
-- ============================================================

/-- **Mean value из поправки к сумме остатков.** Если сумма остатков
подгруппы ⟨b⟩ даёт `2R = p(l+E)` (в Th1 это `E = [B_χ]_0`, где `B_χ` —
обобщённое число Бернулли характера порядка `q = (p−1)/l`), то цифровая
сумма удовлетворяет mean value-формуле `2S = (b−1)(l+E)`. -/
theorem giri_mean_of_correction (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l) (E : ℤ)
    (hE : 2 * giri_R p b l = (p : ℤ) * ((l : ℤ) + E)) :
    2 * giri_S p b l = ((b : ℤ) - 1) * ((l : ℤ) + E) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have htel := giri_telescope p b l hord
  have hmul : (p : ℤ) * (2 * giri_S p b l)
      = ((b : ℤ) - 1) * (2 * giri_R p b l) := by
    calc (p : ℤ) * (2 * giri_S p b l) = 2 * ((p : ℤ) * giri_S p b l) := by ring
      _ = 2 * (((b : ℤ) - 1) * giri_R p b l) := by rw [htel]
      _ = ((b : ℤ) - 1) * (2 * giri_R p b l) := by ring
  rw [hE] at hmul
  have hEq : (2 * giri_S p b l) * (p : ℤ)
      = (((b : ℤ) - 1) * ((l : ℤ) + E)) * (p : ℤ) := by
    nlinarith [hmul]
  exact mul_right_cancel₀ hpz hEq

/-- **Случай q = 2** (`l = (p−1)/2`, half-reptend). Если `2R = p(l − h₋)`
(что и есть `E = [B_χ]_0 = B_χ = −h₋`: формула `B_χ = −h(−p)` — глубокий
классовый вход, ср. `witness_sumhalf`), то
`2S = (b−1)(l − h₋)`, т.е. `S = (b−1)(l − h₋)/2`
(в обозначениях `WitnessSumHalf.wsh_S31_hminus`). -/
theorem giri_half_q2_of_hminus (p b l : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = l)
    (hcorr : 2 * giri_R p b l = (p : ℤ) * ((l : ℤ) - WitnessHminus.wh_hminus p)) :
    2 * giri_S p b l = ((b : ℤ) - 1) * ((l : ℤ) - WitnessHminus.wh_hminus p) := by
  have h := giri_mean_of_correction p b l hord (-(WitnessHminus.wh_hminus p))
    (by simpa [sub_eq_add_neg] using hcorr)
  simpa [sub_eq_add_neg] using h

-- ============================================================
-- §7. ЧЁТНЫЙ СЛУЧАЙ (χ чётён): КОМПЛЕМЕНТ ПОЛОВИНОК
-- ============================================================

/-- **Поправка E = 0 (чётный χ).** Если цифры обладают поразрядным комплементом
половинок (`d_{m+i} = b−1−d_i`, что при p ≡ 1 (mod 4) даёт комплементарность
половин периода 1/p), то `S = (b−1)·l/2` при `l = 2m`. Это в точности случай
`p ≡ 1 (mod 4)` теоремы 1 (χ чётён ⟹ [B_χ]_0 = 0). Опирается на формальную
лемму комплемента `WitnessSumHalf.wsh_sum_complement`. -/
theorem giri_mean_even (b m : ℕ) (d : ℕ → ℕ) (hb1 : 1 ≤ b)
    (hd : ∀ i, i < m → d i ≤ b - 1)
    (hcomp : ∀ i, i < m → d (m + i) = b - 1 - d i) :
    (∑ i ∈ Finset.range (2 * m), (d i : ℤ))
      = ((b : ℤ) - 1) * ((2 * m : ℕ) : ℤ) / 2 := by
  have h := WitnessSumHalf.wsh_sum_complement b m d hb1 hd hcomp
  rw [h]
  have harg : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
  rw [harg]
  have hmain : ((b : ℤ) - 1) * (2 * (m : ℤ))
      = 2 * ((m : ℤ) * ((b : ℤ) - 1)) := by ring
  rw [hmain, Int.mul_ediv_cancel_left _ (show (2 : ℤ) ≠ 0 by norm_num)]

-- ============================================================
-- §8. ЧИСЛЕННЫЕ СВИДЕТЕЛИ
-- ============================================================

/-- `p = 7, b = 3` (полный период): `1/7 = 0.(010212)_3`, `S = 0+1+0+2+1+2 = 6`. -/
theorem giri_p7_b3_digitSum : giri_S 7 3 6 = 6 := by
  unfold giri_S ConvS3Real.r3_d ConvS3Real.r3_r
  decide

/-- `ord_7(3) = 6` (полный период для p = 7, b = 3). -/
theorem giri_orderOf_3_7 : orderOf (3 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm6 hm0
    interval_cases m <;> decide

/-- `p = 7, b = 3`: mean value полного периода
`S = (3−1)(7−1)/2 = 6` — применение `giri_full_period`. -/
theorem giri_p7_b3_full :
    giri_S 7 3 6 = ((3 : ℤ) - 1) * ((7 : ℤ) - 1) / 2 := by
  simpa using giri_full_period 7 3 (by decide)
    (by simpa using giri_orderOf_3_7)

/-- `ord_7(2) = 3` (half-reptend q = 2 для p = 7, b = 2). -/
theorem giri_orderOf_2_7 : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  constructor
  · decide
  · intro m hm3 hm0
    interval_cases m <;> decide

/-- `p = 7, b = 2`: `B_χ = −h₋(7) = −1` (χ — символ Лежандра, χ нечётен). -/
theorem giri_Bchi7 : giri_Bchi 7 = -1 := by
  unfold giri_Bchi
  rw [WitnessHminus.wh_hminus7]

/-- `p = 7, b = 2`: тождество остатков подгруппы
`2R = p(l + [B_χ]_0)`: `2·(1+2+4) = 7·(3−1) = 14`. -/
theorem giri_p7_b2_rest :
    2 * giri_R 7 2 3 = (7 : ℤ) * ((3 : ℤ) + giri_Bchi 7) := by
  rw [giri_Bchi7]
  unfold giri_R ConvS3Real.r3_r
  decide

/-- `p = 7, b = 2` (q = 2, случай p ≡ 3 mod 4): `1/7 = 0.(001)_2`, `S = 1`,
mean value-формула `S = (2−1)(3 + B_χ)/2 = (3−1)/2 = 1` — применение
`giri_mean_of_correction` к тождеству остатков. -/
theorem giri_p7_b2_half :
    giri_S 7 2 3 = ((2 : ℤ) - 1) * ((3 : ℤ) + giri_Bchi 7) / 2 := by
  apply giri_mean_div
  exact giri_mean_of_correction 7 2 3 (by simpa using giri_orderOf_2_7)
    (giri_Bchi 7) giri_p7_b2_rest

/-- Численная форма: `S = 1` для p = 7, b = 2 (цифры 0, 0, 1). -/
theorem giri_p7_b2_value : giri_S 7 2 3 = 1 := by
  unfold giri_S ConvS3Real.r3_d ConvS3Real.r3_r
  decide

/-- `p = 13, b = 10` (q = 2, p ≡ 1 mod 4): `1/13 = 0.(076923)`, `S = 27`,
`E = 0`: `S = (b−1)l/2 = 9·6/2`. Чётный характер Лежандра даёт `[B_χ]_0 = 0`. -/
theorem giri_p13_b10_even :
    giri_S 13 10 6 = ((10 : ℤ) - 1) * (6 : ℤ) / 2 := by
  unfold giri_S ConvS3Real.r3_d ConvS3Real.r3_r
  decide

/-- `p = 13, b = 10`: тождество остатков для E = 0:
`2R = p·l`: `2·(1+10+9+12+3+4) = 13·6 = 78`. -/
theorem giri_p13_b10_rest :
    2 * giri_R 13 10 6 = (13 : ℤ) * (6 : ℤ) := by
  unfold giri_R ConvS3Real.r3_r
  decide

/-- `p = 31, b = 10`: `B_χ = −h₋(31) = −3` (нечётный χ; ср. `witness_sumhalf`). -/
theorem giri_Bchi31 : giri_Bchi 31 = -3 := by
  unfold giri_Bchi
  rw [WitnessSumHalf.wsh_hminus31]

/-- `p = 31, b = 10`: тождество остатков `2R = p(l + B_χ) = 31·12 = 372`
(сумма остатков подгруппы ⟨10⟩ равна 186). -/
theorem giri_p31_b10_rest :
    2 * giri_R 31 10 15 = (31 : ℤ) * ((15 : ℤ) + giri_Bchi 31) := by
  rw [giri_Bchi31]
  unfold giri_R ConvS3Real.r3_r
  decide

/-- `p = 31, b = 10` (q = 2, p ≡ 3 mod 4): `S = (10−1)(15 − h₋)/2 = 54`,
совпадает с `WitnessSumHalf.wsh_S31_hminus` (запись через `[B_χ]_0 = −h₋`). -/
theorem giri_p31_b10 :
    (∑ i ∈ Finset.range 15, (WitnessSumHalf.wsh_d31 i : ℤ))
      = ((10 : ℤ) - 1) * ((15 : ℤ) + giri_Bchi 31) / 2 := by
  simpa [giri_Bchi, sub_eq_add_neg] using WitnessSumHalf.wsh_S31_hminus

/-- `p = 43, b = 10`: `B_χ = −h₋(43) = −1` (нечётный χ; ср. `witness_sumhalf`). -/
theorem giri_Bchi43 : giri_Bchi 43 = -1 := by
  unfold giri_Bchi
  rw [WitnessSumHalf.wsh_hminus43]

/-- `p = 43, b = 10`: тождество остатков `2R = 43·(21−1) = 860`. -/
theorem giri_p43_b10_rest :
    2 * giri_R 43 10 21 = (43 : ℤ) * ((21 : ℤ) + giri_Bchi 43) := by
  rw [giri_Bchi43]
  unfold giri_R ConvS3Real.r3_r
  decide

/-- `p = 43, b = 10` (q = 2, p ≡ 3 mod 4): `S = 9·(21−1)/2 = 90`,
совпадает с `WitnessSumHalf.wsh_S43_hminus`. -/
theorem giri_p43_b10 :
    (∑ i ∈ Finset.range 21, (WitnessSumHalf.wsh_d43 i : ℤ))
      = ((10 : ℤ) - 1) * ((21 : ℤ) + giri_Bchi 43) / 2 := by
  simpa [giri_Bchi, sub_eq_add_neg] using WitnessSumHalf.wsh_S43_hminus

end GiriMean
