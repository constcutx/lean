import Mathlib
import x_alt_half_n

/-!
# x_alt_half_n2.lean — σ₂-ФОРМАЛИЗАЦИЯ ЧЕРЕЗ ЗАКОН (★): X(2/P) = (b+1)·σ₂·Im B₁,ψ
#   (res-S2 (M1): σ₂-вариант X(2/P)-закона (★) M3G-файла x_alt_half_n.lean)

МАТЕМАТИКА. Закон (★) (XAltHalfN.xah_n_main, x_alt_half_n.lean — обобщение
XAltHalf.xah_main на произвольный числитель n) для half-reptend p ≡ 1 (mod 4)
(ord_p(b) = T = (p−1)/2), 1 ≤ n < p и характера ψ с ψ(b) = −1, ψ² = χ₂:

    X(n/P) = Σ_{i<T} (−1)^i·d'_i = (b+1)·Re(ψ(n)⁻¹·B₁,ψ),
    B₁,ψ = (1/p)·Σ_{a∈ZMod p} ψ(a)·(a.val).   [СИГНАТУРА xah_n_main (p b n : ℕ)
    [Fact p.Prime] (hp1 : p % 4 = 1) (hord : orderOf (b : ZMod p) = (p−1)/2)
    (hn1 : 1 ≤ n) (hnp : n < p) (ψ) (hψb : ψ (b : ZMod p) = −1)
    (hψsq : ∀ a, (ψ ^ 2) a = (quadraticChar (ZMod p) a : ℤ)) — УЖЕ Re-форма:
    редукция «ψ³-член = сопряжение» (ψ³ = ψ̄, B₁,ψ̄ = conj B₁,ψ) встроена в ядро
    (xah_n_SH_eq_Re_res/_nonres, секции 12–14 x_alt_half_n.lean); DFT-полусумма
    (b+1)/2·(ψ(n)⁻¹B₁,ψ + ψ(n)⁻³B₁,ψ³) там не нужна: счёт классов nH = H или
    nH ⊎ H = (ZMod p) minus {0} (секции 7–8) + conj-факты ψ на H и вне H.]

ЗДЕСЬ — σ₂-ШАГ для n = 2 (p ≡ 5 (mod 8)): 2 — невычет по дополнительному закону
QR (ZMod.exists_sq_eq_two_iff: IsSquare 2 ⟺ p % 8 = 1 ∨ p % 8 = 7; p % 8 = 5
⟹ не-вычет) ⟹ для порядка-4 ψ (ψ² = χ₂): w := ψ(2): w² = χ₂(2) = −1 ⟹ w = ±I,
и чистая ℂ-алгебра даёт

    sn2_reduce:  Re(w⁻¹·B) = σ₂(w)·Im B,
        σ₂(w) := −w·I = w/I = ±1  — «сигма-двойка» (σ₂ = ψ₄(2)/i в приложении);
    sn2_sigma_main (закон (★) + QR, p ≡ 5 mod 8, half-reptend, безусловно):
        ∃ ψ порядка 4:  X(2/P) = (b+1)·σ₂(ψ(2))·Im B₁,ψ .

Численная сверка p = 13, b = 10 (S8/witness_xh2_13.lean: X(2/13) = 11·(−1) = −11):
σ₂-инстанс sn2_sigma_main (пример) + sn2_X2_13/sn2_num13 (decide). Для
ψ₄-конвенции наименьшего первообразного корня g = 2 (x_alt_half_full.lean:
ψ₄(2) = I) σ₂ = ψ₄(2)/I = 1 и ImB₁,ψ₄ = −1 (расчёт как ReB₁,ψ₄ = −1 в
XAltHalfFull.xf_ReB13), т.е. X(2/13) = 11·1·(−1) = −11.

0 sorry/axiom/admit. Только полные имена. QR-леммы mathlib (QuadraticReciprocity/
QuadraticChar.Basic) входят в import Mathlib (тянется через x_alt_half_n → x_alt_half).
-/

noncomputable section

open scoped BigOperators

namespace XAltHalfN2

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

-- ============================================================
-- 1. σ₂-ОПРЕДЕЛЕНИЕ И ℂ-АЛГЕБРА: σ₂(w) = −w·I = w/I при w² = −1
-- ============================================================

/-- σ₂(w) := −w·I. Для w с w² = −1 (w = ±I): σ₂(w) = ±1 и σ₂(w) = w/I
(= ψ₄(2)/i в приложении: X(2/P) = (b+1)·σ₂·ImB₁,ψ — «сигма-двойка»). -/
def sn2_sigma (w : ℂ) : ℂ := -w * Complex.I

/-- I² = −1. -/
private lemma sn2_I_sq : (Complex.I : ℂ) ^ 2 = -1 := by
  rw [pow_two]
  exact Complex.I_mul_I

/-- w² = −1 ⟹ w⁻¹ = −w (w·(−w) = −w² = 1; w ≠ 0, так как w² = −1 ≠ 0). -/
private lemma sn2_inv_eq_neg {w : ℂ} (hw2 : w ^ 2 = -1) : w⁻¹ = -w := by
  have hw0 : w ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hw2
    norm_num at hw2
  have hmul : w * (-w) = 1 := by
    calc
      w * (-w) = -(w * w) := by rw [mul_neg]
      _ = -(w ^ 2) := by rw [← pow_two]
      _ = 1 := by rw [hw2]; norm_num
  apply mul_left_cancel₀ hw0
  rw [mul_inv_cancel₀ hw0]
  exact hmul.symm

/-- I⁻¹ = −I. -/
private lemma sn2_inv_I : (Complex.I : ℂ)⁻¹ = -Complex.I :=
  sn2_inv_eq_neg sn2_I_sq

/-- σ₂(w) = w/I для любого w (I⁻¹ = −I: w·(−I) = −(w·I) = (−w)·I). -/
lemma sn2_sigma_eq_div (w : ℂ) : sn2_sigma w = w / Complex.I := by
  unfold sn2_sigma
  rw [div_eq_mul_inv, sn2_inv_I]
  rw [mul_neg, neg_mul]

/-- Корни x² = −1 в ℂ: w = ±I ((w−I)(w+I) = w² − I² = 0). -/
private lemma sn2_w_cases {w : ℂ} (hw2 : w ^ 2 = -1) :
    w = Complex.I ∨ w = -Complex.I := by
  have hfac : (w - Complex.I) * (w + Complex.I) = 0 := by
    calc
      (w - Complex.I) * (w + Complex.I) = w ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - Complex.I * Complex.I := by rw [hw2, pow_two]
      _ = 0 := by
        rw [Complex.I_mul_I]
        norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left
    exact sub_eq_zero.mp h1
  · right
    exact eq_neg_of_add_eq_zero_left h2

/-- σ₂(I) = 1. -/
private lemma sn2_sigma_I : sn2_sigma Complex.I = 1 := by
  unfold sn2_sigma
  calc
    -Complex.I * Complex.I = -(Complex.I * Complex.I) := by rw [neg_mul]
    _ = -(-1) := by rw [Complex.I_mul_I]
    _ = 1 := by norm_num

/-- σ₂(−I) = −1. -/
private lemma sn2_sigma_negI : sn2_sigma (-Complex.I) = -1 := by
  unfold sn2_sigma
  calc
    -(-Complex.I) * Complex.I = Complex.I * Complex.I := by rw [neg_neg]
    _ = -1 := Complex.I_mul_I

/-- σ₂(w) = ±1 для w с w² = −1 (σ₂ — честная двузначная сигма). -/
lemma sn2_sigma_eq_one_or_neg_one {w : ℂ} (hw2 : w ^ 2 = -1) :
    sn2_sigma w = 1 ∨ sn2_sigma w = -1 := by
  rcases sn2_w_cases hw2 with hI | hnegI
  · left
    rw [hI]
    exact sn2_sigma_I
  · right
    rw [hnegI]
    exact sn2_sigma_negI

-- ============================================================
-- 2. Re-ФАКТЫ (ℝ): re(z·I) = −im z, re(z·(−I)) = im z
-- ============================================================

/-- re(z·I) = −im z (mul_re; re I = 0, im I = 1 — rfl-факты). -/
private lemma sn2_re_mul_I (z : ℂ) : Complex.re (z * Complex.I) = -Complex.im z := by
  rw [Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- re(z·(−I)) = im z. -/
private lemma sn2_re_mul_negI (z : ℂ) : Complex.re (z * -Complex.I) = Complex.im z := by
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

-- ============================================================
-- 3. **(а) sn2_reduce: Re(w⁻¹·B) = σ₂(w)·Im B при w² = −1**
-- ============================================================

/-- **(sn2_reduce; (а)-редукция Re-формы закона (★) в Im-форму для n = 2)**:
w² = −1 (для порядка-4 ψ на невычете 2: w = ψ(2) = ±I) ⟹

    Re(w⁻¹·B) = σ₂(w)·Im B   (в ℂ),   σ₂(w) = −w·I = w/I = ±1.

Случаи: w = I: w⁻¹ = −I ⟹ re(−I·B) = im B = σ₂(I)·im B (σ₂ = 1);
w = −I: w⁻¹ = I ⟹ re(I·B) = −im B = σ₂(−I)·im B (σ₂ = −1). -/
lemma sn2_reduce {w B : ℂ} (hw2 : w ^ 2 = -1) :
    (Complex.re (w⁻¹ * B) : ℂ) = sn2_sigma w * (Complex.im B : ℂ) := by
  rcases sn2_w_cases hw2 with hI | hnegI
  · have hsig : sn2_sigma w = 1 := by
      rw [hI]
      exact sn2_sigma_I
    rw [hsig, hI, sn2_inv_I, one_mul]
    exact congrArg (fun r : ℝ => (r : ℂ))
      (by rw [mul_comm]; exact sn2_re_mul_negI B)
  · have hsig : sn2_sigma w = -1 := by
      rw [hnegI]
      exact sn2_sigma_negI
    have hnegI2 : (-Complex.I) ^ 2 = -1 := by
      rw [pow_two]
      calc
        (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by rw [neg_mul_neg]
        _ = -1 := Complex.I_mul_I
    have hwinv : w⁻¹ = Complex.I := by
      rw [hnegI]
      exact (sn2_inv_eq_neg hnegI2).trans (by rw [neg_neg])
    rw [hsig, hwinv]
    calc
      (Complex.re (Complex.I * B) : ℂ) = -(Complex.im B : ℂ) := by
        rw [← Complex.ofReal_neg]
        exact congrArg (fun r : ℝ => (r : ℂ))
          (by rw [mul_comm]; exact sn2_re_mul_I B)
      _ = (-1 : ℂ) * (Complex.im B : ℂ) := by rw [neg_one_mul]

-- ============================================================
-- 4. ЗАКОН (★) ПРИ n = 2 (Re-форма; сигнатура xah_n_main)
-- ============================================================

/-- **(закон (★) при n = 2, Re-форма)**: прямое применение XAltHalfN.xah_n_main:
при ψ(b) = −1 и ψ² = χ₂ (p ≡ 1 (mod 4), half-reptend, 2 < p):

    X(2/P) = (b+1)·Re(ψ(2)⁻¹·B₁,ψ). -/
theorem sn2_law (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (h2lt : 2 < p)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (XAltHalfN.xah_n_X p b 2 : ℂ) = ((b + 1 : ℕ) : ℂ) *
      (Complex.re ((ψ (2 : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ) := by
  exact XAltHalfN.xah_n_main p b 2 hp1 hord (by norm_num : 1 ≤ 2) h2lt ψ hψb hψsq

-- ============================================================
-- 5. СБОРКА: σ₂-ФОРМА X(2/P) = (b+1)·σ₂(ψ(2))·Im B₁,ψ (p ≡ 5 (mod 8))
-- ============================================================

/-- **(σ₂-форма закона (★) при n = 2; безусловная)**: half-reptend
p ≡ 5 (mod 8) ⟹ существует ψ порядка 4 (XAltHalf.xah11_exists_order4;
ψ(b) = −1, ψ² = χ₂) с

    X(2/P) = (b+1)·σ₂(ψ(2))·Im B₁,ψ ,   σ₂(ψ(2)) = ψ(2)/I = ±1.

Цепочка: 2 — невычет (ZMod.exists_sq_eq_two_iff — доп. закон QR: IsSquare 2
⟺ p % 8 ∈ {1, 7}) ⟹ χ₂(2) = −1 (quadraticChar_neg_one_iff_not_isSquare)
⟹ w := ψ(2): w² = (ψ²)(2) = χ₂(2) = −1 ⟹ sn2_reduce поверх закона (★). -/
theorem sn2_sigma_main (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      (XAltHalfN.xah_n_X p b 2 : ℂ) = ((b + 1 : ℕ) : ℂ) * sn2_sigma (ψ (2 : ZMod p)) *
        (Complex.im (XAltHalf.xah_B1 p ψ) : ℂ) := by
  have hp1 : p % 4 = 1 := XAltHalf.xah11_p_mod4 p hp8
  have h2lt : 2 < p := by
    have h5 : 5 ≤ p := XAltHalf.xah11_p_five_le p hp8
    omega
  have hpne2 : p ≠ 2 := XAltHalf.xah11_p_ne_two p hp8
  have h2ns : ¬ IsSquare (2 : ZMod p) := by
    intro hsq
    have hmod := (ZMod.exists_sq_eq_two_iff (p := p) hpne2).mp hsq
    rcases hmod with h1 | h7 <;> omega
  have hq : quadraticChar (ZMod p) (2 : ZMod p) = -1 := by
    exact (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p) (a := (2 : ZMod p))).mpr h2ns
  rcases XAltHalf.xah11_exists_order4 p hp8 with ⟨ψ, hord4⟩
  refine ⟨ψ, ?_⟩
  have hψb : ψ (b : ZMod p) = -1 := XAltHalf.xah11_psi_b_neg_one p b hp8 hord hord4
  have hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
    exact XAltHalf.xah11_psi_sq_quadratic p hp8 hord4
  have hw2 : (ψ (2 : ZMod p)) ^ 2 = -1 := by
    calc
      (ψ (2 : ZMod p)) ^ 2 = (ψ ^ 2) (2 : ZMod p) := by
        exact (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (2 : ZMod p)).symm
      _ = ((quadraticChar (ZMod p) (2 : ZMod p) : ℤ) : ℂ) := hψsq (2 : ZMod p)
      _ = -1 := by rw [hq]; norm_num
  calc
    (XAltHalfN.xah_n_X p b 2 : ℂ)
        = ((b + 1 : ℕ) : ℂ) *
            (Complex.re ((ψ (2 : ZMod p))⁻¹ * XAltHalf.xah_B1 p ψ) : ℂ) := by
          exact XAltHalfN.xah_n_main p b 2 hp1 hord (by norm_num : 1 ≤ 2) h2lt ψ hψb hψsq
    _ = ((b + 1 : ℕ) : ℂ) *
          (sn2_sigma (ψ (2 : ZMod p)) * (Complex.im (XAltHalf.xah_B1 p ψ) : ℂ)) := by
          rw [sn2_reduce hw2]
    _ = ((b + 1 : ℕ) : ℂ) * sn2_sigma (ψ (2 : ZMod p)) *
          (Complex.im (XAltHalf.xah_B1 p ψ) : ℂ) := by
          ring

-- ============================================================
-- 6. ЧИСЛЕННАЯ СВЕРКА p = 13, b = 10 (S8: X(2/13) = 11·(−1) = −11)
-- ============================================================

/-- **(S8-сверка, ℤ)**: X(2/13) = Σ_{i<6} sgn(i)·d'_i = −11 (то же значение,
что в WitnessXh2.wx2_X2 witness_xh2_13.lean: 1−5+3−8+4−6 = −11). -/
theorem sn2_X2_13 : XAltHalfN.xah_n_X 13 10 2 = -11 := by
  decide

/-- **(S8-сверка, σ₂-запись)**: X(2/13) = 11·(−1) = −11 (в ℂ); сомножитель
−1 = σ₂·ImB₁,ψ₄: для ψ₄-конвенции наименьшего g = 2 (x_alt_half_full.lean:
ψ₄(2) = I) σ₂ = ψ₄(2)/I = 1, ImB₁,ψ₄ = −1 (расчёт, как ReB₁,ψ₄ = −1 в
XAltHalfFull.xf_ReB13; Re = Im = −1 при p = 13: Re²+Im² = 2 = 2·h⁻(K₄)). -/
theorem sn2_num13 : (XAltHalfN.xah_n_X 13 10 2 : ℂ) = ((10 + 1 : ℕ) : ℂ) * -1 := by
  have hz : XAltHalfN.xah_n_X 13 10 2 = -11 := by decide
  rw [hz]
  norm_num

/-- **(σ₂-инстанс p = 13, b = 10)**: ∃ ψ порядка 4:
X(2/13) = 11·σ₂(ψ(2))·Im B₁,ψ (применение sn2_sigma_main; гипотезы:
13 простое, orderOf (10 : ZMod 13) = 6 — как в witness_xh2_13). -/
example (h13 : Fact (Nat.Prime 13)) (hord : orderOf (10 : ZMod 13) = 6) :
    ∃ ψ : MulChar (ZMod 13) ℂ,
      (XAltHalfN.xah_n_X 13 10 2 : ℂ) = ((10 + 1 : ℕ) : ℂ) * sn2_sigma (ψ (2 : ZMod 13)) *
        (Complex.im (XAltHalf.xah_B1 13 ψ) : ℂ) := by
  exact sn2_sigma_main 13 10 (by norm_num : 13 % 8 = 5) hord

end XAltHalfN2
