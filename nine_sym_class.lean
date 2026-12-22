import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
# nine_sym_class.lean — V13: полная классификация 9-симметрии для D | 999999

Источник постановки: ath/research/v13_9symmetry.py (волна V13, 2026-08-13),
ath/research/SURVEY_WAVE3.md §V13, ath/progress_20260813_1405.md (стр. 377).
Гипотеза HY-2 (уточняет S38): «набор цифр каждой орбиты 9-симметричен ⟺
10^{T/2} ≡ −1 (mod D)».

## Постановка (база 10)

D | 10⁶ − 1 = 999999 = 3³·7·11·13·37; для n, взаимно простого с D, берётся
период дроби n/D; его блок M = (n·(10⁶ − 1)/D) mod (10⁶ − 1) длины 6.
Цифры блока — длинное деление: r_i(n) = n·10^i mod D, d_i(n) = ⌊10·r_i(n)/D⌋
(i = 0..5). Множество цифр блока {d_i(n)} не зависит от выбора представителя
орбиты ⟨10⟩ (сдвиг периода) и от сокращения периода (t | 6 — повторение).

Набор S ⊆ {0,…,9} *9-симметричен*, если замкнут относительно d ↦ 9 − d
(комплемент Миди; пары (0,9),(1,8),(2,7),(3,6),(4,5)).

## Результаты (сверено с v13_9symmetry.py, полный перебор за 5 с)

* HY-2 (достаточность, общая лемма §3): 10^h ≡ −1 (mod D) ⟹ d_{i+h} = 9 − d_i,
  в частности набор цифр блока длины 2h 9-симметричен;
* T = 6: 10³ ≡ −1 (mod D) ⟺ D | 1001 = 7·11·13 ⟹ symAll D (§4);
* КЛАССИФИКАЦИЯ (§5): для всех 64 делителей D числа 999999 (D ≥ 2)
  «все орбиты 9-симметричны» ⟺ D | 1001. Симметричных делителей — 8
  (делители 1001: 1, 7, 11, 13, 77, 91, 143, 1001; нетривиальных D ≥ 2 — 7);
  для остальных 56 (D ≥ 2) предъявлен свидетель-единица n ∈ {1,2,4,16}
  с несимметричным блоком (bad_witness).
* Поорбитная форма неверна «в одиночку»: орбита n = 1 mod 111 9-симметрична
  ({0, 9}), хотя 111 ∤ 1001 (§6).

## Организация вычислений

Явный список 64 делителей — `divs64` (литерал Finset). Полнота списка
(`divisors_eq : Nat.divisors 999999 = divs64`) проверена БЕЗ перебора 10⁶:
half_check (все делители ≤ 1000) + cofactor_check (кофактор 999999/c) +
аргумент sqrt-пары «D > 1000 ⟹ кофактор < 1000» (mem_divs64_of_dvd).
Все ядровые проверки — на 10²–10³ шагов (дефолтные maxRecDepth/heartbeats
подняты из-за `decide` по спискам). 0 sorry, без аксиом и native_decide.-/

namespace NineSymClass

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ: ОСТАТКИ, ЦИФРЫ, НАБОРЫ ЦИФР
-- ============================================================

/-- Остаток длинного деления n/D на позиции i: r_i = n·10^i mod D. -/
def rD (D n i : ℕ) : ℕ := (n * 10 ^ i) % D

/-- Цифра на позиции i: d_i = ⌊10·r_i/D⌋ (0 ≤ d_i ≤ 9 при D > 0). -/
def dg (D n i : ℕ) : ℕ := (10 * rD D n i) / D

/-- Набор цифр блока длины T: {d_i : i < T}. -/
def perDigitsT (D T n : ℕ) : Finset ℕ := (Finset.range T).image (fun i => dg D n i)

/-- Набор цифр 6-значного блока периода n/D (D | 999999). -/
def perDigits (D n : ℕ) : Finset ℕ := perDigitsT D 6 n

/-- 9-симметрия набора цифр: замкнутость относительно d ↦ 9 − d.
`@[reducible]` — чтобы `decide` синтезировал `Decidable (NineSym S)`. -/
@[reducible] def NineSym (S : Finset ℕ) : Prop := ∀ d ∈ S, 9 - d ∈ S

/-- «Все орбиты ⟨10⟩ mod D 9-симметричны» (через все единицы n). -/
def symAll (D : ℕ) : Prop := ∀ n : ℕ, Nat.Coprime n D → NineSym (perDigits D n)

-- ============================================================
-- §2. АРИФМЕТИКА ОСТАТКОВ, ЦИФР И ХЕЛПЕРЫ ZMod
-- ============================================================

/-- (a % D : ZMod D) = (a : ZMod D). -/
lemma zmod_nat_mod_cast (D a : ℕ) : (((a % D : ℕ) : ZMod D)) = (a : ZMod D) :=
  (ZMod.natCast_eq_natCast_iff (a % D) a D).mpr (Nat.mod_modEq a D)

/-- ((D − r : ℕ) : ZMod D) = −(r : ZMod D) при r ≤ D. -/
lemma zmod_natCast_sub_eq_neg (D r : ℕ) (h : r ≤ D) :
    (((D - r : ℕ) : ZMod D)) = -((r : ℕ) : ZMod D) := by
  have h1 : (D - r) + r = D := Nat.sub_add_cancel h
  have hz : (((D - r : ℕ) : ZMod D)) + ((r : ℕ) : ZMod D) = 0 := by
    rw [← Nat.cast_add, h1]
    exact ZMod.natCast_self D
  exact eq_neg_of_add_eq_zero_left hz

/-- Равенство в ZMod D + обе стороны < D ⟹ равенство в ℕ. -/
lemma zmod_inj_lt (D : ℕ) {a b : ℕ} (ha : a < D) (hb : b < D)
    (h : (a : ZMod D) = (b : ZMod D)) : a = b := by
  have hmod : a % D = b % D := (ZMod.natCast_eq_natCast_iff a b D).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- r_i < D. -/
lemma rD_lt (D n i : ℕ) (hD : 0 < D) : rD D n i < D := Nat.mod_lt _ hD

/-- d_i ≤ 9. -/
lemma dg_le_nine (D n i : ℕ) (hD : 0 < D) : dg D n i ≤ 9 := by
  unfold dg
  have h : 10 * rD D n i < 10 * D :=
    (Nat.mul_lt_mul_left (by norm_num : (0 : ℕ) < 10)).mpr (rD_lt D n i hD)
  have h2 : 10 * rD D n i < D * 10 := by simpa [Nat.mul_comm] using h
  have h3 : (10 * rD D n i) / D < 10 := Nat.div_lt_of_lt_mul h2
  omega

/-- r_i ≠ 0 при 1 < D и взаимной простоте n и 10 с D. -/
lemma rD_ne_zero (D n i : ℕ) (hD : 1 < D) (hn : Nat.Coprime n D)
    (h10 : Nat.Coprime 10 D) : rD D n i ≠ 0 := by
  intro hz
  have hc : Nat.Coprime (n * 10 ^ i) D := Nat.Coprime.mul_left hn (h10.pow_left i)
  have hdvd : D ∣ n * 10 ^ i := Nat.dvd_of_mod_eq_zero (by simpa [rD] using hz)
  have hg : D ∣ Nat.gcd (n * 10 ^ i) D := Nat.dvd_gcd hdvd (dvd_refl D)
  have hg1 : Nat.gcd (n * 10 ^ i) D = 1 := hc.gcd_eq_one
  have h1 : D ∣ 1 := by rwa [hg1] at hg
  have hle : D ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  omega

/-- Шаг длинного деления: (10·r_i) % D = r_{i+1}. -/
lemma rD_succ (D n i : ℕ) : (10 * rD D n i) % D = rD D n (i + 1) := by
  unfold rD
  have harg : n * 10 ^ (i + 1) = (n * 10 ^ i) * 10 := by rw [pow_succ]; ring
  rw [harg]
  calc
    (10 * ((n * 10 ^ i) % D)) % D = (((n * 10 ^ i) % D) * 10) % D := by
      rw [Nat.mul_comm]
    _ = ((n * 10 ^ i) * 10) % D := by
      rw [← Nat.mod_mul_mod (n * 10 ^ i) 10 D]

/-- ЦИФРОВОЙ КОМПЛЕМЕНТ (алгебра шага): если r' = D − r (0 < r < D) и
(b·r) % D ≠ 0 (т.е. D ∤ b·r), то ⌊b·r'/D⌋ = (b−1) − ⌊b·r/D⌋.
[копия MidyGeneral.mg_compl_digit_aux, адаптированная (p → D)] -/
lemma div_compl_digit (b D r : ℕ) (hb : 0 < b) (hr0 : 0 < r) (hrD : r < D)
    (hnd : (b * r) % D ≠ 0) : (b * (D - r)) / D = b - 1 - (b * r) / D := by
  set q : ℕ := (b * r) / D
  set u : ℕ := (b * r) % D
  have hD : 0 < D := by omega
  have hq : q < b := by
    dsimp [q]
    have hb1 : b * r < b * D := (Nat.mul_lt_mul_left hb).mpr hrD
    have hb2 : b * r < D * b := by simpa [Nat.mul_comm] using hb1
    exact Nat.div_lt_of_lt_mul hb2
  have hq1 : q ≤ b - 1 := by omega
  have hu : u < D := by dsimp [u]; exact Nat.mod_lt (b * r) hD
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have hbr : q * D + u = b * r := by
    dsimp [q, u]
    simpa [Nat.mul_comm] using (Nat.div_add_mod (b * r) D)
  -- b·(D−r) = (b−1−q)·D + (D−u): доказываем кастом в ℤ
  have hsplitN : b * (D - r) = (b - 1 - q) * D + (D - u) := by
    have hbrZ : (b : ℤ) * (r : ℤ) = (q : ℤ) * (D : ℤ) + (u : ℤ) := by
      exact_mod_cast hbr.symm
    have hcast1 : (((b - 1 - q : ℕ) : ℤ)) = (b : ℤ) - 1 - (q : ℤ) := by
      rw [Nat.cast_sub hq1]
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      ring
    have hcast2 : (((D - u : ℕ) : ℤ)) = (D : ℤ) - (u : ℤ) := by
      exact Nat.cast_sub (le_of_lt hu)
    have hz : ((b * (D - r) : ℕ) : ℤ) = ((((b - 1 - q) * D + (D - u)) : ℕ) : ℤ) := by
      calc
        ((b * (D - r) : ℕ) : ℤ) = (b : ℤ) * (((D - r : ℕ) : ℤ)) := by
          rw [Nat.cast_mul]
        _ = (b : ℤ) * ((D : ℤ) - (r : ℤ)) := by rw [Nat.cast_sub (le_of_lt hrD)]
        _ = (b : ℤ) * (D : ℤ) - (b : ℤ) * (r : ℤ) := by ring
        _ = (b : ℤ) * (D : ℤ) - ((q : ℤ) * (D : ℤ) + (u : ℤ)) := by rw [hbrZ]
        _ = ((b : ℤ) - 1 - (q : ℤ)) * (D : ℤ) + ((D : ℤ) - (u : ℤ)) := by ring
        _ = (((b - 1 - q : ℕ) : ℤ)) * (D : ℤ) + (((D - u : ℕ) : ℤ)) := by
            rw [hcast1, hcast2]
        _ = ((((b - 1 - q) * D + (D - u)) : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_mul]
    exact_mod_cast hz
  have hs2 : D - u < D := by omega
  have hdiv : (b * (D - r)) / D = b - 1 - q := by
    apply Nat.div_eq_of_lt_le <;> nlinarith [hsplitN, hs2]
  simpa [q] using hdiv

-- ============================================================
-- §3. ГЛАВНАЯ ЛЕММА HY-2 (⟸): 10^h ≡ −1 (mod D) ⟹ 9-симметрия
-- ============================================================

/-- Сдвиг-комплемент остатков: если (10 : ZMod D)^h = −1, то r_{i+h} = D − r_i
(1 < D, gcd(n,D) = gcd(10,D) = 1). Доказательство: r_{i+h} ≡ n·10^{i+h} ≡
−n·10^i ≡ −r_i (mod D); обе стороны в (0, D); равенство классов + обе < D. -/
lemma rD_shift (D n h i : ℕ) (hD : 1 < D) (hn : Nat.Coprime n D)
    (h10 : Nat.Coprime 10 D) (hw : (10 : ZMod D) ^ h = -1) :
    rD D n (i + h) = D - rD D n i := by
  have hD0 : 0 < D := by omega
  have hr0 : 0 < rD D n i := Nat.pos_of_ne_zero (rD_ne_zero D n i hD hn h10)
  have hrD : rD D n i < D := rD_lt D n i hD0
  have hrcast : ((rD D n i : ℕ) : ZMod D) = (n : ZMod D) * (10 : ZMod D) ^ i := by
    calc
      ((rD D n i : ℕ) : ZMod D) = (((n * 10 ^ i) % D : ℕ) : ZMod D) := rfl
      _ = ((n * 10 ^ i : ℕ) : ZMod D) := zmod_nat_mod_cast D (n * 10 ^ i)
      _ = (n : ZMod D) * (10 : ZMod D) ^ i := by push_cast; ring
  have hlhs : ((rD D n (i + h) : ℕ) : ZMod D) =
      -((n : ZMod D) * (10 : ZMod D) ^ i) := by
    calc
      ((rD D n (i + h) : ℕ) : ZMod D) = (((n * 10 ^ (i + h)) % D : ℕ) : ZMod D) := rfl
      _ = ((n * 10 ^ (i + h) : ℕ) : ZMod D) := zmod_nat_mod_cast D (n * 10 ^ (i + h))
      _ = (n : ZMod D) * (10 : ZMod D) ^ (i + h) := by push_cast; ring
      _ = (n : ZMod D) * (10 : ZMod D) ^ i * (10 : ZMod D) ^ h := by
        rw [pow_add]; ring
      _ = (n : ZMod D) * (10 : ZMod D) ^ i * (-1) := by rw [hw]
      _ = -((n : ZMod D) * (10 : ZMod D) ^ i) := by ring
  have hrhs : (((D - rD D n i : ℕ)) : ZMod D) =
      -((n : ZMod D) * (10 : ZMod D) ^ i) := by
    rw [zmod_natCast_sub_eq_neg D (rD D n i) (Nat.le_of_lt hrD), hrcast]
  have ha : rD D n (i + h) < D := rD_lt D n (i + h) hD0
  have hb : D - rD D n i < D := by omega
  exact zmod_inj_lt D ha hb (by rw [hlhs, hrhs])

/-- Сдвиг-комплемент цифр: если (10 : ZMod D)^h = −1, то d_{i+h} = 9 − d_i
(комплемент Миди; ср. OrbitSymmetry.os_digit_shift_h для простого модуля). -/
lemma dg_shift (D n h i : ℕ) (hD : 1 < D) (hn : Nat.Coprime n D)
    (h10 : Nat.Coprime 10 D) (hw : (10 : ZMod D) ^ h = -1) :
    dg D n (i + h) = 9 - dg D n i := by
  have hD0 : 0 < D := by omega
  have hr' : rD D n (i + h) = D - rD D n i := rD_shift D n h i hD hn h10 hw
  have hr0 : 0 < rD D n i := Nat.pos_of_ne_zero (rD_ne_zero D n i hD hn h10)
  have hrD : rD D n i < D := rD_lt D n i hD0
  have hnd : (10 * rD D n i) % D ≠ 0 := by
    rw [rD_succ]
    exact rD_ne_zero D n (i + 1) hD hn h10
  unfold dg
  rw [hr']
  exact div_compl_digit 10 D (rD D n i) (by norm_num) hr0 hrD hnd

/-- ГЛАВНАЯ ЛЕММА (HY-2, достаточность): если (10 : ZMod D)^h = −1, то набор
цифр блока длины 2h 9-симметричен. Для d = d_i (i < 2h): при i < h комплемент —
это d_{i+h} (dg_shift), при i ≥ h имеем d_i = 9 − d_{i−h}, т.е. 9 − d_i = d_{i−h}. -/
theorem nine_sym_of_pow_half (D n h : ℕ) (hD : 1 < D) (hn : Nat.Coprime n D)
    (h10 : Nat.Coprime 10 D) (hw : (10 : ZMod D) ^ h = -1) :
    NineSym (perDigitsT D (2 * h) n) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
  have hi2 : i < 2 * h := Finset.mem_range.mp hi
  rcases lt_or_ge i h with hlt | hge
  · have h1 : dg D n (i + h) = 9 - dg D n i := dg_shift D n h i hD hn h10 hw
    rw [← h1]
    exact Finset.mem_image.mpr ⟨i + h, Finset.mem_range.mpr (by omega), rfl⟩
  · have hih : (i - h) + h = i := Nat.sub_add_cancel hge
    have h2 : dg D n i = 9 - dg D n (i - h) := by
      simpa [hih] using dg_shift D n h (i - h) hD hn h10 hw
    have hle : dg D n (i - h) ≤ 9 := dg_le_nine D n (i - h) (by omega)
    have hval : 9 - dg D n i = dg D n (i - h) := by
      rw [h2]
      exact Nat.sub_sub_self hle
    rw [hval]
    exact Finset.mem_image.mpr ⟨i - h, Finset.mem_range.mpr (by omega), rfl⟩

-- ============================================================
-- §4. T = 6: 10³ ≡ −1 (mod D) ⟺ D | 1001 ⟹ symAll
-- ============================================================

/-- 10³ = 1000 = 1001 − 1: из D | 1001 следует (10 : ZMod D)³ = −1. -/
theorem ten_cube_of_dvd_1001 (D : ℕ) (h : D ∣ 1001) : (10 : ZMod D) ^ 3 = -1 := by
  have h0 : ((1001 : ℕ) : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff 1001 D).mpr h
  have h1000 : ((1000 : ℕ) : ZMod D) = -1 := by
    have h1 : ((1000 : ℕ) : ZMod D) + 1 = 0 := by
      calc ((1000 : ℕ) : ZMod D) + 1 = ((1000 : ℕ) : ZMod D) + ((1 : ℕ) : ZMod D) := by
            norm_num
        _ = ((1001 : ℕ) : ZMod D) := by norm_num
        _ = 0 := h0
    exact eq_neg_of_add_eq_zero_left h1
  calc (10 : ZMod D) ^ 3 = ((10 ^ 3 : ℕ) : ZMod D) := by norm_num
    _ = ((1000 : ℕ) : ZMod D) := by norm_num
    _ = -1 := h1000

/-- gcd(10, D) = 1 при D | 1001 = 7·11·13. -/
lemma coprime_ten_of_dvd_1001 {D : ℕ} (h : D ∣ 1001) : Nat.Coprime 10 D :=
  (Nat.Coprime.of_dvd_right h (by decide : Nat.Coprime 10 1001))

/-- T = 6 (h = 3): 10³ ≡ −1 (mod D) ⟹ набор цифр 6-блока 9-симметричен. -/
theorem nine_sym_of_cube (D n : ℕ) (hD : 1 < D) (hn : Nat.Coprime n D)
    (h10 : Nat.Coprime 10 D) (hw : (10 : ZMod D) ^ 3 = -1) :
    NineSym (perDigits D n) := by
  have h := nine_sym_of_pow_half D n 3 hD hn h10 hw
  simpa [perDigits] using h

/-- Достаточность в классификации: D | 1001 ⟹ все орбиты mod D 9-симметричны.
Безразлично, делит ли D число 999999 (важно лишь D ≥ 2). -/
theorem symAll_of_dvd_1001 (D : ℕ) (h2 : 2 ≤ D) (h : D ∣ 1001) : symAll D := by
  intro n hn
  exact nine_sym_of_cube D n (by omega) hn (coprime_ten_of_dvd_1001 h)
    (ten_cube_of_dvd_1001 D h)

-- ============================================================
-- §5. КЛАССИФИКАЦИЯ ДЛЯ 64 ДЕЛИТЕЛЕЙ 999999
-- ============================================================

/-- Явный список 64 делителей 999999 = 3³·7·11·13·37. -/
def divs64 : Finset ℕ :=
  {1, 3, 7, 9, 11, 13, 21, 27, 33, 37, 39, 63, 77, 91, 99, 111, 117, 143, 189, 231,
   259, 273, 297, 333, 351, 407, 429, 481, 693, 777, 819, 999, 1001, 1221, 1287, 1443,
   2079, 2331, 2457, 2849, 3003, 3367, 3663, 3861, 4329, 5291, 6993, 8547, 9009, 10101,
   10989, 12987, 15873, 25641, 27027, 30303, 37037, 47619, 76923, 90909, 111111,
   142857, 333333, 999999}

/-- Каждый элемент списка делит 999999 (дешёвая проверка, 64 деления). -/
theorem divs64_dvd : ∀ D ∈ divs64, D ∣ 999999 := by decide

/-- Все делители ≤ 1000 перечислены в divs64 (проверка по 1001 значению). -/
theorem half_check : ∀ D ∈ Finset.range 1001, D ∣ 999999 → D ∈ divs64 := by decide

/-- Парная проверка (sqrt): для c ∈ divs64, c ≤ 1000, кофактор 999999/c ∈ divs64. -/
theorem cofactor_check : ∀ c ∈ divs64, c ≤ 1000 → 999999 / c ∈ divs64 := by decide

/-- ПОЛНОТА СПИСКА (без перебора 10⁶): каждый делитель D числа 999999 лежит
в divs64. Если D ≤ 1000 — half_check; если D > 1000, то кофактор c = 999999/D
удовлетворяет c ≤ 999 < 1000 и c | 999999, значит c ∈ divs64 (half_check),
а D = 999999/c ∈ divs64 (cofactor_check). -/
theorem mem_divs64_of_dvd {D : ℕ} (h : D ∣ 999999) : D ∈ divs64 := by
  by_cases hle : D ≤ 1000
  · exact half_check D (Finset.mem_range.mpr (by omega)) h
  · push_neg at hle
    have hDpos : 0 < D := Nat.pos_of_dvd_of_pos h (by norm_num)
    have hDle : D ≤ 999999 := Nat.le_of_dvd (by norm_num) h
    let c : ℕ := 999999 / D
    have hc_mul : D * c = 999999 := Nat.mul_div_cancel' h
    have hc_pos : 0 < c := Nat.div_pos hDle hDpos
    have hc_dvd : c ∣ 999999 := ⟨D, by rw [Nat.mul_comm]; exact hc_mul.symm⟩
    have hc_le : c ≤ 1000 := by
      have h1 : c * D = 999999 := by rw [Nat.mul_comm]; exact hc_mul
      have h2 : c * 1001 ≤ 999999 :=
        le_trans (Nat.mul_le_mul_left c (by omega : 1001 ≤ D)) (le_of_eq h1)
      omega
    have hc_mem : c ∈ divs64 :=
      half_check c (Finset.mem_range.mpr (by omega)) hc_dvd
    have hD_eq : 999999 / c = D := by
      apply Nat.div_eq_of_lt_le
      · exact le_of_eq hc_mul
      · have h2 : (D + 1) * c = D * c + c := by ring
        rw [h2, hc_mul]
        omega
    have := cofactor_check c hc_mem hc_le
    rwa [hD_eq] at this

/-- ПОЛНЫЙ СПИСОК (форма равенства): Nat.divisors 999999 = divs64. -/
theorem divisors_eq : Nat.divisors 999999 = divs64 := by
  ext D
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, -⟩
    exact mem_divs64_of_dvd hdvd
  · intro h
    exact ⟨divs64_dvd D h, by norm_num⟩

theorem card_divs64 : divs64.card = 64 := by decide

/-- 64 делителя (через Nat.divisors, без повторного перебора — rewrite). -/
theorem card_divisors : (Nat.divisors 999999).card = 64 := by
  rw [divisors_eq]; exact card_divs64

/-- Делители 999999, 2 ≤ D, D | 1001 (7 штук). -/
def goodF : Finset ℕ := divs64.filter (fun D => 2 ≤ D ∧ D ∣ 1001)

/-- Делители 999999, 2 ≤ D, D ∤ 1001 (56 штук — «несимметричные»). -/
def badF : Finset ℕ := divs64.filter (fun D => 2 ≤ D ∧ ¬ D ∣ 1001)

theorem card_goodF : goodF.card = 7 := by decide
theorem card_badF : badF.card = 56 := by decide

theorem goodF_eq : goodF = {7, 11, 13, 77, 91, 143, 1001} := by decide

/-- Полнота разбиения: каждый делитель D ≥ 2 числа 999999 попадает ровно
в один из классов goodF / badF (goodF ∪ badF = делители без 1). -/
theorem good_bad_partition : divs64.erase 1 = goodF ∪ badF := by decide

/-- СВИДЕТЕЛИ нарушения 9-симметрии: для каждого D ∈ badF существует
единица n ∈ {1, 2, 4, 16} с несимметричным блоком (48+6+1+1 = 56 случаев).
Полный перебор всех орбит даёт те же значения (v13_9symmetry.py, [T2]). -/
theorem bad_witness : ∀ D ∈ badF,
    (Nat.Coprime 1 D ∧ ¬ NineSym (perDigits D 1)) ∨
    (Nat.Coprime 2 D ∧ ¬ NineSym (perDigits D 2)) ∨
    (Nat.Coprime 4 D ∧ ¬ NineSym (perDigits D 4)) ∨
    (Nat.Coprime 16 D ∧ ¬ NineSym (perDigits D 16)) := by decide

/-- Обратная сторона классификации (через свидетеля): D | 999999, D ≥ 2,
D ∤ 1001 ⟹ не все орбиты 9-симметричны. -/
theorem not_symAll_of_not_dvd (D : ℕ) (hD : D ∈ divs64) (h2 : 2 ≤ D)
    (hnd : ¬ D ∣ 1001) : ¬ symAll D := by
  intro hs
  have hb : D ∈ badF := Finset.mem_filter.mpr ⟨hD, h2, hnd⟩
  rcases bad_witness D hb with ⟨hc, hns⟩ | ⟨hc, hns⟩ | ⟨hc, hns⟩ | ⟨hc, hns⟩
  · exact hns (hs 1 hc)
  · exact hns (hs 2 hc)
  · exact hns (hs 4 hc)
  · exact hns (hs 16 hc)

/-- **КЛАССИФИКАЦИЯ V13** (полная форма HY-2 для 64 делителей 999999):
для D из списка divs64 (все делители 999999), D ≥ 2, равносильны:
(а) набор цифр блока КАЖДОЙ орбиты ⟨10⟩ mod D 9-симметричен (symAll D);
(б) D | 1001 = 7·11·13 (⟺ 10³ ≡ −1 mod D).
(⇒) — свидетели bad_witness (56 случаев, by decide);
(⇐) — общая лемма nine_sym_of_pow_half (10³ = −1 в ZMod D). -/
theorem nine_sym_classification (D : ℕ) (hD : D ∈ divs64) (h2 : 2 ≤ D) :
    symAll D ↔ D ∣ 1001 :=
  ⟨fun hs => by
      by_contra hnd
      exact not_symAll_of_not_dvd D hD h2 hnd hs,
    fun h => symAll_of_dvd_1001 D h2 h⟩

/-- Та же классификация для D ∈ Nat.divisors 999999. -/
theorem nine_sym_classification' (D : ℕ) (hD : D ∈ Nat.divisors 999999) (h2 : 2 ≤ D) :
    symAll D ↔ D ∣ 1001 :=
  nine_sym_classification D (by rw [← divisors_eq]; exact hD) h2

-- ============================================================
-- §6. СВОДКА: ЧИСЛО 9-СИММЕТРИЧНЫХ ДЕЛИТЕЛЕЙ; ВИТРИНА
-- ============================================================

/-- СВОДКА (нетривиальные D ≥ 2): 9-симметричных делителей ровно 7 —
это {7, 11, 13, 77, 91, 143, 1001} (по nine_sym_classification это в точности
D из divs64 с 2 ≤ D и symAll D). -/
theorem nine_sym_count :
    (divs64.filter (fun D => 2 ≤ D ∧ D ∣ 1001)).card = 7 := by decide

/-- СВОДКА (нетривиальные D ≥ 2): список 9-симметричных делителей. -/
theorem nine_sym_divisors :
    divs64.filter (fun D => 2 ≤ D ∧ D ∣ 1001) = {7, 11, 13, 77, 91, 143, 1001} := by
  decide

/-- СВОДКА (включая тривиальный D = 1, как в отчёте V13): 8 из 64 делителей
9-симметричны — это в точности делители 1001 = 7·11·13. -/
theorem nine_sym_count_all : (divs64.filter (fun D => D ∣ 1001)).card = 8 := by decide

theorem nine_sym_divisors_all :
    divs64.filter (fun D => D ∣ 1001) = {1, 7, 11, 13, 77, 91, 143, 1001} := by decide

-- ---------- Витрина: явные наборы цифр ----------

/-- Наборы цифр блоков (сверка с TABLE 1 v13_9symmetry.py). -/
theorem showcase_digits :
    perDigits 7 1 = {1, 2, 4, 5, 7, 8} ∧
    perDigits 13 1 = {0, 2, 3, 6, 7, 9} ∧
    perDigits 77 1 = {0, 1, 2, 7, 8, 9} ∧
    perDigits 91 1 = {0, 1, 8, 9} ∧
    perDigits 143 1 = {0, 3, 6, 9} ∧
    perDigits 1001 1 = {0, 9} ∧
    perDigits 21 1 = {0, 1, 4, 6, 7, 9} ∧
    perDigits 33 1 = {0, 3} ∧
    perDigits 37 1 = {0, 2, 7} ∧
    perDigits 99 1 = {0, 1} ∧
    perDigits 111 1 = {0, 9} ∧
    perDigits 111 2 = {0, 1, 8} ∧
    perDigits 3367 4 = {0, 1, 8} ∧
    perDigits 10101 16 = {0, 1, 4, 5, 8} ∧
    perDigits 999999 1 = {0, 1} := by decide

-- ---------- Витрина: статусы (17 делителей из 64) ----------

/-- 9-симметричны (D | 1001): статус для n = 1 и ещё одной единицы
у крупных D. -/
theorem showcase_good :
    NineSym (perDigits 7 1) ∧ NineSym (perDigits 11 1) ∧ NineSym (perDigits 13 1) ∧
    NineSym (perDigits 77 1) ∧ NineSym (perDigits 91 1) ∧ NineSym (perDigits 143 1) ∧
    NineSym (perDigits 1001 1) ∧ NineSym (perDigits 1001 720) ∧
    NineSym (perDigits 91 90) := by decide

/-- НЕ 9-симметричны (D ∤ 1001): свидетели из bad_witness. -/
theorem showcase_bad :
    ¬ NineSym (perDigits 3 1) ∧ ¬ NineSym (perDigits 9 1) ∧
    ¬ NineSym (perDigits 21 1) ∧ ¬ NineSym (perDigits 27 1) ∧
    ¬ NineSym (perDigits 33 1) ∧ ¬ NineSym (perDigits 37 1) ∧
    ¬ NineSym (perDigits 63 1) ∧ ¬ NineSym (perDigits 99 1) ∧
    ¬ NineSym (perDigits 111 2) ∧ ¬ NineSym (perDigits 333 1) ∧
    ¬ NineSym (perDigits 999 1) ∧ ¬ NineSym (perDigits 999999 1) := by decide

/-- Замечание (граница применимости): 9-симметрия ОДНОЙ орбиты не влечёт
D | 1001 — орбита n = 1 mod 111 даёт набор {0, 9}, но 111 = 3·37 не делит 1001.
Поэтому в классификации V13 квантор «все орбиты» существен. -/
theorem single_orbit_not_enough :
    NineSym (perDigits 111 1) ∧ ¬ (111 ∣ 1001) := by decide

end NineSymClass
