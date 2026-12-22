import Mathlib

import x_alt_half
import witness_half

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# x_alt_half_full.lean — КОНКРЕТНЫЙ ψ₄ для p = 13 (b = 10): xh_main БЕЗ аксиом

Цель B2-конкретики (k=2, half-reptend): в x_alt_half.lean теорема xh_main
доказана для АБСТРАКТНОГО характера ψ : ℕ → ℂ с аксиомами b2a_char
(hmod/hmul/hne0), «QR-аксиомами» hOrb/hNRe и условием ψ(b) = −1. Здесь
строится КОНКРЕТНЫЙ характер порядка 4 по модулю p = 13:

    xf_psi13 (r) := ψ₄(r mod 13),   ψ₄(2^j) = i^j   (g = 2 — примитивный
    корень mod 13; значения: 2^j mod 13 = 1,2,4,8,3,6,12,11,9,5,10,7).

и для него ДОКАЗЫВАЮТСЯ все аксиомы (b2a_char, ψ₄(10) = −1 — 10 = 2^10,
hOrb — ψ₄ = ±1 на орбите ⟨10⟩ = {1,10,9,12,3,4} (QR, (10/p) = 1), hNRe —
Re ψ₄ = 0 вне орбиты (не-вычеты: значения ±i)). После этого xh_main
применяется БЕЗ абстрактных гипотез (только p, b, порядок):

  xf_main13 : Σ_{i<6} d_i·ψ₄(r_i) = (10+1)·Re B₁,ψ₄ ;  ψ₄(r_i) = (−1)^i
  ⟹ xf_digit13 : Σ_{i<6} (цифра_i : ℂ)·(−1)^i = 11·Re B₁,ψ₄
  ⟹ xf_X13 : Σ = −11 (сверка с witness_half: X = −11, Re B₁,ψ₄ = −1).

САМОДОСТАТОЧНОСТЬ: import Mathlib + x_alt_half (XAltHalf.xh_main/xh_orbit,
XAltHalfPre.b2a_char/b2a_bern, ConvS3Real.r3_r/r3_d) + witness_half
(WitnessHalf.whf_d13 — цифры 0.(076923); instance Fact (Nat.Prime 13));
namespace XAltHalfFull, префикс xf_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalfFull

-- ============================================================
-- §1. КОНКРЕТНЫЙ ХАРАКТЕР ψ₄ ПО МОДУЛЮ 13 (ψ₄(2^j) = i^j, g = 2)
-- ============================================================

/-- ψ₄ : ℕ → ℂ — характер порядка 4 по mod 13: ψ₄(r) = ψ₄(r mod 13),
значения по дискретному логарифму по основанию 2 (2^j mod 13 для
j = 0..11 пробегают 1..12): ψ₄(2^j) = i^j. Таблица значений на вычетах:
j:  0  1  2  3  4  5  6   7   8  9   10  11
r:  1  2  4  8  3  6  12  11  9  5   10  7
i^j:1  i -1 -i  1  i -1  -i  1  i  -1  -i
Вне вычетов-единиц (r mod 13 = 0) — 0. -/
def xf_psi13 (r : ℕ) : ℂ :=
  match r % 13 with
  | 0 => 0
  | 1 => 1
  | 2 => Complex.I
  | 3 => 1
  | 4 => -1
  | 5 => Complex.I
  | 6 => Complex.I
  | 7 => -Complex.I
  | 8 => -Complex.I
  | 9 => 1
  | 10 => -1
  | 11 => -Complex.I
  | 12 => -1
  | _ => 0

-- значения на вычетах (для case-анализов аксиом)
lemma xf_psi13_0 : xf_psi13 0 = 0 := by norm_num [xf_psi13]
lemma xf_psi13_1 : xf_psi13 1 = 1 := by norm_num [xf_psi13]
lemma xf_psi13_2 : xf_psi13 2 = Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_3 : xf_psi13 3 = 1 := by norm_num [xf_psi13]
lemma xf_psi13_4 : xf_psi13 4 = -1 := by norm_num [xf_psi13]
lemma xf_psi13_5 : xf_psi13 5 = Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_6 : xf_psi13 6 = Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_7 : xf_psi13 7 = -Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_8 : xf_psi13 8 = -Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_9 : xf_psi13 9 = 1 := by norm_num [xf_psi13]
lemma xf_psi13_10 : xf_psi13 10 = -1 := by norm_num [xf_psi13]
lemma xf_psi13_11 : xf_psi13 11 = -Complex.I := by norm_num [xf_psi13]
lemma xf_psi13_12 : xf_psi13 12 = -1 := by norm_num [xf_psi13]

-- ============================================================
-- §2. АКСИОМЫ b2a_char ДЛЯ xf_psi13 (hmod/hmul/hne0)
-- ============================================================

/-- hmod: ψ₄ зависит только от класса mod 13. -/
lemma xf_hmod13 (x : ℕ) : xf_psi13 (x % 13) = xf_psi13 x := by
  simp [xf_psi13]

/-- Значения ψ₄ на вычетах 1..12 не равны нулю. -/
lemma xf_psi13_ne_zero_res (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 13) : xf_psi13 r ≠ 0 := by
  interval_cases r <;> norm_num [xf_psi13]

/-- hne0: ψ₄ не зануляется на вычетах-единицах. -/
lemma xf_hne0_13 (x : ℕ) (hx : x % 13 ≠ 0) : xf_psi13 x ≠ 0 := by
  rw [← xf_hmod13 x]
  exact xf_psi13_ne_zero_res (x % 13) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hx))
    (Nat.mod_lt x (by norm_num))

/-- (x·y) mod 13 = (x mod 13 · y mod 13) mod 13. -/
lemma xf_mul_mod13 (x y : ℕ) : (x * y) % 13 = (x % 13 * (y % 13)) % 13 := by
  simp [Nat.mul_mod]

/-- Мультипликативность ψ₄ на вычетах a, b < 13 (перебор interval_cases:
169 случаев, каждый — norm_num: произведение значений из {1, i, −1, −i}). -/
lemma xf_mul_residue (a b : ℕ) (ha : a < 13) (hb : b < 13) :
    xf_psi13 ((a * b) % 13) = xf_psi13 a * xf_psi13 b := by
  have ha0 : 0 ≤ a := Nat.zero_le a
  have hb0 : 0 ≤ b := Nat.zero_le b
  interval_cases a <;> interval_cases b <;> norm_num [xf_psi13]

/-- hmul: мультипликативность на единицах (сводится к xf_mul_residue
через hmod и xf_mul_mod13). -/
lemma xf_hmul13 (x y : ℕ) (hx : x % 13 ≠ 0) (hy : y % 13 ≠ 0) :
    xf_psi13 (x * y) = xf_psi13 x * xf_psi13 y := by
  rw [← xf_hmod13 (x * y), ← xf_hmod13 x, ← xf_hmod13 y]
  rw [xf_mul_mod13]
  exact xf_mul_residue (x % 13) (y % 13) (Nat.mod_lt x (by norm_num))
    (Nat.mod_lt y (by norm_num))

/-- b2a_char 13 xf_psi13 — все три аксиомы характера. -/
lemma xf_char13 : XAltHalfPre.b2a_char 13 xf_psi13 := by
  unfold XAltHalfPre.b2a_char
  constructor
  · exact xf_hmod13
  · constructor
    · intro x y hx hy
      exact xf_hmul13 x y hx hy
    · intro x hx
      exact xf_hne0_13 x hx

-- ============================================================
-- §3. QR-АКСИОМЫ ДЛЯ b = 10: орбита ⟨10⟩ и значения ±1 / ±i
-- ============================================================

/-- Орбита ⟨10⟩ (полупериод p = 13): {10^i mod 13 : i < 6} = {1,10,9,12,3,4}
(= QR mod 13: {1,3,4,9,10,12} — квадратичные вычеты; (10/13) = 1). -/
lemma xf_orbit13_eq : XAltHalf.xh_orbit 13 10 = ({1, 10, 9, 12, 3, 4} : Finset ℕ) := by
  decide

/-- hOrb: ψ₄ = ±1 на орбите (значения 1,−1,1,−1,1,−1 на {1,10,9,12,3,4}). -/
lemma xf_hOrb13 : ∀ r : ℕ, r ∈ XAltHalf.xh_orbit 13 10 → xf_psi13 r = 1 ∨ xf_psi13 r = -1 := by
  intro r hr
  rw [xf_orbit13_eq] at hr
  simp at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · left
    exact xf_psi13_1
  · right
    exact xf_psi13_10
  · left
    exact xf_psi13_9
  · right
    exact xf_psi13_12
  · left
    exact xf_psi13_3
  · right
    exact xf_psi13_4

/-- hNRe: Re ψ₄ = 0 вне орбиты в Icc 1 12 (не-вычеты {2,5,6,7,8,11}:
значения ±i). -/
lemma xf_hNRe13 : ∀ r : ℕ, r ∈ Finset.Icc 1 (13 - 1) → r ∉ XAltHalf.xh_orbit 13 10 →
    Complex.re (xf_psi13 r) = 0 := by
  intro r hrIcc hrnot
  rcases Finset.mem_Icc.mp hrIcc with ⟨h1, hle⟩
  have hrlt : r < 13 := by omega
  rw [xf_orbit13_eq] at hrnot
  interval_cases r
  · simp at hrnot
  · norm_num [xf_psi13]
  · simp at hrnot
  · simp at hrnot
  · norm_num [xf_psi13]
  · norm_num [xf_psi13]
  · norm_num [xf_psi13]
  · norm_num [xf_psi13]
  · simp at hrnot
  · simp at hrnot
  · norm_num [xf_psi13]
  · simp at hrnot

/-- ψ₄(b) = ψ₄(10) = −1 (10 = 2^10, i^10 = −1). -/
lemma xf_psi13_b : xf_psi13 10 = -1 := xf_psi13_10

-- ============================================================
-- §4. ВХОДНЫЕ ФАКТЫ xh_main: p % 8 = 5, gcd, orderOf (10) = 6
-- ============================================================

lemma xf_hp5 : 13 % 8 = 5 := by norm_num
lemma xf_hcop13 : Nat.Coprime 10 13 := by norm_num

/-- orderOf (10 : ZMod 13) = 6 (10^6 = 1, 10^m ≠ 1 для 1 ≤ m < 6). -/
lemma xf_ord10_13 : orderOf (10 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm hpos
    interval_cases m <;> decide

lemma xf_hord13 : orderOf (10 : ZMod 13) = (13 - 1) / 2 := by
  exact xf_ord10_13.trans (by norm_num)

-- ============================================================
-- §5. ПРИМЕНЕНИЕ xh_main: X = (10+1)·Re B₁,ψ₄ БЕЗ аксиом
-- ============================================================

/-- ФИНАЛ (p = 13, b = 10, ψ = xf_psi13): xh_main применён с конкретным
характером — все аксиомы (b2a_char, ψ(b) = −1, hOrb, hNRe) доказаны выше,
гипотез на ψ нет. -/
theorem xf_main13 :
    (∑ i ∈ Finset.range ((13 - 1) / 2),
        (ConvS3Real.r3_d 13 10 i : ℂ) * xf_psi13 (ConvS3Real.r3_r 13 10 i))
      = ((10 : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) := by
  simpa using (XAltHalf.xh_main 13 10 xf_hp5 xf_hcop13 xf_hord13
    (ψ := xf_psi13) xf_char13 xf_psi13_b xf_hOrb13 xf_hNRe13)

-- ============================================================
-- §6. ПЕРЕХОД К ЦИФРАМ: ψ₄(10^i mod 13) = (−1)^i, d_i = whf_d13 i
-- ============================================================

/-- ψ₄(10^i) = (−1)^i для i < 6 (10 = 2^10, i^10i = i^{2i} = (−1)^i). -/
lemma xf_psi13_pow10 (i : ℕ) (hi : i < 6) : xf_psi13 (10 ^ i) = (-1 : ℂ) ^ i := by
  have hi0 : 0 ≤ i := Nat.zero_le i
  interval_cases i <;> norm_num [xf_psi13]

/-- ψ₄(r_i) = (−1)^i, r_i = 10^i mod 13 (остаток орбиты). -/
lemma xf_psi13_r3 (i : ℕ) (hi : i < 6) :
    xf_psi13 (ConvS3Real.r3_r 13 10 i) = (-1 : ℂ) ^ i := by
  simp only [ConvS3Real.r3_r]
  rw [xf_hmod13 (10 ^ i)]
  exact xf_psi13_pow10 i hi

/-- Цифры длинного деления совпадают с whf_d13 (период 0.(076923)). -/
lemma xf_r3d_eq_whf (i : ℕ) (hi : i < 6) : ConvS3Real.r3_d 13 10 i = WitnessHalf.whf_d13 i := by
  have hi0 : 0 ≤ i := Nat.zero_le i
  interval_cases i <;> norm_num [ConvS3Real.r3_d, ConvS3Real.r3_r, WitnessHalf.whf_d13]

/-- ЦИФРОВАЯ ФОРМА k=2 (p = 13): Σ_{i<6} d_i·(−1)^i = (10+1)·Re B₁,ψ₄
(с ψ₄(r_i) = (−1)^i — знакопеременная сумма цифр периода). -/
theorem xf_digit13 :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℂ) * (-1 : ℂ) ^ i)
      = ((10 : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) := by
  calc
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℂ) * (-1 : ℂ) ^ i)
        = ∑ i ∈ Finset.range 6,
            (ConvS3Real.r3_d 13 10 i : ℂ) * xf_psi13 (ConvS3Real.r3_r 13 10 i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← xf_r3d_eq_whf i (by simpa using hi), ← xf_psi13_r3 i (by simpa using hi)]
    _ = ((10 : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) := xf_main13

-- ============================================================
-- §7. ЧИСЛЕННАЯ СВЕРКА: Σ d_i·(−1)^i = −11, Re B₁,ψ₄ = −1
-- ============================================================

/-- Знакопеременная сумма цифр 0.(076923): 0−7+6−9+2−3 = −11 (в ℂ). -/
lemma xf_X13 :
    (∑ i ∈ Finset.range 6, (WitnessHalf.whf_d13 i : ℂ) * (-1 : ℂ) ^ i) = -11 := by
  norm_num [Finset.sum_range_succ, WitnessHalf.whf_d13]

/-- Сверка: (10+1)·Re B₁,ψ₄ = −11 (X = −11 как в witness_half.whf_X13). -/
lemma xf_full13_num : ((10 : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) = -11 := by
  rw [← xf_digit13]
  exact xf_X13

/-- Re B₁,ψ₄ = −1 (в ℂ; witness_half: Re B = X/11 = −1). -/
lemma xf_ReB13 : (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) = -1 := by
  have h' : (11 : ℂ) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) = (11 : ℂ) * -1 := by
    calc
      (11 : ℂ) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ)
          = ((10 : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern 13 xf_psi13) : ℂ) := by norm_num
      _ = -11 := xf_full13_num
      _ = (11 : ℂ) * -1 := by norm_num
  exact mul_left_cancel₀ (by norm_num : (11 : ℂ) ≠ 0) h'

end XAltHalfFull
