import Mathlib
import conv_s3_real

/-!
# orbit_quartic.lean — k=4-ОРБИТАЛЬНАЯ СТРУКТУРА: H = 4-степени, Re-пара (ψ, ψ³)
#   (задача M3: вывод hψR из ψ⁴ = χ₂ + квартичной структуры)

МАТЕМАТИКА. p ≡ 1 (mod 8) простое, T := (p−1)/4, orderOf (b : ZMod p) = T
(четверть-период 1/p в базе b). G = (ZMod p)ˣ циклическая. Квартичные вычеты
Q4 := {x⁴ : x ∈ G}: подгруппа H = ⟨b⟩ имеет индекс 4 в G (|G| = p−1 = 4T,
|⟨b⟩| = T), следовательно x⁴ ∈ ⟨b⟩ для всех x (Subgroup.pow_index_mem:
g ^ index H ∈ H при H нормальна — G абелева). Т.е. H ⊇ Q4 (все 4-степени
единиц лежат в H; членство переносится на Finset-образ oq_Himg = {r_i}).

ЦЕЛЬ: снятие гипотезы hψR из x4_main_clean (x_alt_k4.lean, секция 11):
    hψR : ∀ a ∉ H, Re((ψ³) a) = −Re(ψ a)
для характера ψ с ψ⁴ = χ₂ (квадратичный характер):
  (1) (ℂ-ядро)  oq_re_add_cube_of_fourth_neg_one:  z⁴ = −1 ⟹ Re z + Re z³ = 0
      (доказательство: (z²−I)(z²+I) = 0 ⟹ z² = ±I; покомпонентная вещественная
      алгебра Re/Im даёт Re z = ∓... ; НИКАКИХ сопряжений/|z| не нужно);
  (2) (структура) a ∉ H, a ≠ 0: (ψa)⁴ = χ₂(a) = ±1;
      * χ₂(a) = −1 ⟹ (ψa)⁴ = −1 ⟹ (1) с z := ψa: Re(ψa) + Re((ψa)³) = 0;
      * χ₂(a) = +1 ⟹ (ψa)⁴ = 1 ⟹ (ψa)² = ±1:
          (ψa)² = −1 ⟹ (ψa)³ = −(ψa) ⟹ Re((ψa)³) = −Re(ψa);
          (ψa)² = +1 невозможно вне H: (ψa)² = ζ^{2i} = 1 (ζ := ψ(g),
          g — генератор, a = g^i) ⟹ orderOf ζ = 8 ∣ 2i ⟹ 4 ∣ i ⟹ a = (g^j)⁴
          — 4-степень ⟹ a ∈ H (противоречие).
      (3) a = 0: ψ(0) = (ψ³)(0) = 0 ⟹ Re = 0.
Итог: oq_hpsiR — вывод hψR (по oq_Himg; x4_Himg = oq_Himg по определению:
обе — (range (p−1)/4).image r_i).

0 sorry/axiom/admit. Только полные имена. Finset-копия H из x_alt_k4.lean
(x4_Himg), чтобы итог был применим к x4_main_clean напрямую.
-/

noncomputable section

open scoped BigOperators

namespace OrbitQuartic

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ И АРИФМЕТИКА (p ≡ 1 mod 8, T = (p−1)/4)
-- ============================================================

/-- T := (p−1)/4 — длина периода k=4-рептенда (совпадает с XAltK4.x4_T). -/
def oq_T (p : ℕ) : ℕ := (p - 1) / 4

/-- H := {r_i : i < T} ⊆ ZMod p — множество остатков (представители ⟨b⟩;
определение-копия XAltK4.x4_Himg, так что x4_Himg = oq_Himg по rfl). -/
def oq_Himg (p b : ℕ) : Finset (ZMod p) :=
  (Finset.range (oq_T p)).image (fun i : ℕ => ((ConvS3Real.r3_r p b i : ℕ) : ZMod p))

/-- p % 8 = 1 ⟹ p = 8·(p/8) + 1. -/
lemma oq_mod8 (p : ℕ) (hp8 : p % 8 = 1) : p = 8 * (p / 8) + 1 := by
  simpa [hp8] using (Nat.div_add_mod p 8).symm

/-- p ≠ 2 при p ≡ 1 (mod 8). -/
lemma oq_p_ne_two (p : ℕ) (hp8 : p % 8 = 1) : p ≠ 2 := by
  intro h
  rw [h] at hp8
  norm_num at hp8

/-- (p−1)/4 = 2·(p/8): T чётно. -/
lemma oq_T_double (p : ℕ) (hp8 : p % 8 = 1) : (p - 1) / 4 = 2 * (p / 8) := by
  have hp := oq_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  calc
    (p - 1) / 4 = (8 * (p / 8)) / 4 := by rw [hp1eq]
    _ = (2 * (p / 8)) * 4 / 4 := by
      congr 1
      ring
    _ = 2 * (p / 8) := by
      rw [mul_comm (2 * (p / 8)) 4]
      exact Nat.mul_div_right (2 * (p / 8)) (by norm_num : (0 : ℕ) < 4)

/-- p−1 = 4·T (4 ∣ p−1 при p ≡ 1 mod 8). -/
lemma oq_pred_eq_four_T (p : ℕ) (hp8 : p % 8 = 1) : p - 1 = 4 * ((p - 1) / 4) := by
  have hp := oq_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  calc
    p - 1 = 8 * (p / 8) := hp1eq
    _ = 4 * (2 * (p / 8)) := by ring
    _ = 4 * ((p - 1) / 4) := by rw [oq_T_double p hp8]

/-- 1 ≤ p/8 при p ≡ 1 (mod 8) и p ≥ 2 (простое). -/
lemma oq_div8_pos (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 1 ≤ p / 8 := by
  have hp := oq_mod8 p hp8
  by_contra h
  have hq0 : p / 8 = 0 := by omega
  have hp1 : p = 1 := by
    rw [hp]
    rw [hq0]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- 0 < T. -/
lemma oq_T_pos (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 0 < (p - 1) / 4 := by
  rw [oq_T_double p hp8]
  have hq : 1 ≤ p / 8 := oq_div8_pos p hp8
  omega

/-- (p−1)/2 = 4·(p/8): «половина» p−1 — учетверённый p/8. -/
lemma oq_half_eq_four_q (p : ℕ) (hp8 : p % 8 = 1) : (p - 1) / 2 = 4 * (p / 8) := by
  have hp := oq_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  calc
    (p - 1) / 2 = (8 * (p / 8)) / 2 := by rw [hp1eq]
    _ = (4 * (p / 8)) * 2 / 2 := by
      congr 1
      ring
    _ = 4 * (p / 8) := by
      rw [mul_comm (4 * (p / 8)) 2]
      exact Nat.mul_div_right (4 * (p / 8)) (by norm_num : (0 : ℕ) < 2)

/-- ((p−1)/2)·2 = p−1. -/
lemma oq_half_two_pred (p : ℕ) (hp8 : p % 8 = 1) : (p - 1) / 2 * 2 = p - 1 := by
  rw [oq_half_eq_four_q p hp8]
  have hp := oq_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  calc
    (4 * (p / 8)) * 2 = 8 * (p / 8) := by ring
    _ = p - 1 := hp1eq.symm

/-- 0 < (p−1)/2. -/
lemma oq_half_pos (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 0 < (p - 1) / 2 := by
  rw [oq_half_eq_four_q p hp8]
  have hq : 1 ≤ p / 8 := oq_div8_pos p hp8
  omega

/-- (p−1)/2 < p−1. -/
lemma oq_half_lt_pred (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : (p - 1) / 2 < p - 1 := by
  rw [oq_half_eq_four_q p hp8]
  have hq : 1 ≤ p / 8 := oq_div8_pos p hp8
  have hp := oq_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  omega

/-- p/2 = (p−1)/2 (p нечётно). -/
lemma oq_p_div_two (p : ℕ) (hp8 : p % 8 = 1) : p / 2 = (p - 1) / 2 := by
  have hp := oq_mod8 p hp8
  omega

-- ============================================================
-- 2. ОСТАТКИ: (r_i : ZMod p) = b^i; членство в H = {r_i} ↔ степень b
-- ============================================================

/-- Класс остатка: (r_i : ZMod p) = (b : ZMod p)^i. -/
lemma oq_r_class (p b i : ℕ) :
    ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  unfold ConvS3Real.r3_r
  rw [ConvS3Real.r3_zmod_mod_natCast]
  exact Nat.cast_pow b i

/-- b^T = 1 из orderOf (b : ZMod p) = T. -/
lemma oq_pow_order (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (b : ZMod p) ^ ((p - 1) / 4) = 1 := by
  simpa [hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- (b : ZMod p) ≠ 0: b^T = 1 и T ≥ 1. -/
lemma oq_b_ne_zero (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hT := oq_pow_order p b hord
  have hTpos : 0 < (p - 1) / 4 := oq_T_pos p hp8
  rw [hz] at hT
  rw [zero_pow (ne_of_gt hTpos)] at hT
  have hone : (1 : ZMod p) ≠ 0 := by
    haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
    exact one_ne_zero
  exact hone hT.symm

/-- Членство в H-образе = ∃ i < T: a = (b : ZMod p)^i
(обе картинки — r_i-образ и степенной образ — совпадают поэлементно). -/
lemma oq_mem_Himg_iff (p b : ℕ) (a : ZMod p) :
    a ∈ oq_Himg p b ↔ ∃ i : ℕ, i < (p - 1) / 4 ∧ a = (b : ZMod p) ^ i := by
  unfold oq_Himg
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, hi, hri⟩
    refine ⟨i, ?_, ?_⟩
    · simpa [oq_T] using hi
    · calc
        a = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := hri.symm
        _ = (b : ZMod p) ^ i := oq_r_class p b i
  · rintro ⟨i, hi, hri⟩
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, ?_⟩
    · simpa [oq_T] using hi
    · calc
        ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := oq_r_class p b i
        _ = a := hri.symm

-- ============================================================
-- 3. ЕДИНИЧНАЯ ПОДГРУППА: порядок u_b = T, индекс ⟨u_b⟩ = 4
-- ============================================================

/-- Порядок единицы u = mk0 b равен порядку (b : ZMod p). -/
lemma oq_unit_order (p b : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    orderOf (Units.mk0 (b : ZMod p) hb0) = (p - 1) / 4 := by
  have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective
    (Units.mk0 (b : ZMod p) hb0)).symm
  simpa using h1.trans hord

/-- Индекс подгруппы ⟨u_b⟩ в (ZMod p)ˣ равен 4: |G| = p−1 = 4T, |⟨u_b⟩| = T. -/
lemma oq_zpowers_index (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (Subgroup.zpowers (Units.mk0 (b : ZMod p) (oq_b_ne_zero p b hp8 hord))).index = 4 := by
  let ub : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (oq_b_ne_zero p b hp8 hord)
  have hu : orderOf ub = (p - 1) / 4 := oq_unit_order p b (oq_b_ne_zero p b hp8 hord) hord
  have hcH : Nat.card (Subgroup.zpowers ub) = (p - 1) / 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hu]
  have hcm := Subgroup.card_mul_index (Subgroup.zpowers ub)
  have hcG : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card_units p
  have hcm' : ((p - 1) / 4) * (Subgroup.zpowers ub).index = p - 1 := by
    calc
      ((p - 1) / 4) * (Subgroup.zpowers ub).index
          = Nat.card (Subgroup.zpowers ub) * (Subgroup.zpowers ub).index := by rw [← hcH]
      _ = Nat.card (ZMod p)ˣ := hcm
      _ = p - 1 := hcG
  have hpred : p - 1 = ((p - 1) / 4) * 4 := by
    have hf := oq_pred_eq_four_T p hp8
    calc
      p - 1 = 4 * ((p - 1) / 4) := hf
      _ = ((p - 1) / 4) * 4 := by ring
  have hmain : ((p - 1) / 4) * (Subgroup.zpowers ub).index = ((p - 1) / 4) * 4 := by
    rw [hcm']
    exact hpred
  have hTpos : 0 < (p - 1) / 4 := oq_T_pos p hp8
  have hidx : (Subgroup.zpowers ub).index = 4 := Nat.mul_left_cancel hTpos hmain
  simpa [ub] using hidx

/-- Всякая 4-степень единицы лежит в подгруппе ⟨u_b⟩: x⁴ ∈ ⟨u_b⟩
(x^index ∈ H для нормальной H индекса 4 — Subgroup.pow_index_mem;
нормальность — G абелева). -/
lemma oq_pow4_mem_zpowers (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (x : (ZMod p)ˣ) :
    x ^ 4 ∈ Subgroup.zpowers (Units.mk0 (b : ZMod p) (oq_b_ne_zero p b hp8 hord)) := by
  let ub : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (oq_b_ne_zero p b hp8 hord)
  haveI : Std.Commutative (fun x y : (ZMod p)ˣ => x * y) := ⟨fun x y => mul_comm x y⟩
  have hN : (Subgroup.zpowers ub).Normal := Subgroup.normal_of_isMulCommutative (Subgroup.zpowers ub)
  haveI : (Subgroup.zpowers ub).Normal := hN
  have hpow := Subgroup.pow_index_mem (Subgroup.zpowers ub) x
  have hidx : (Subgroup.zpowers ub).index = 4 := oq_zpowers_index p b hp8 hord
  simpa [ub] using (by rwa [hidx] at hpow)

/-- **(Q4 ⊆ H)** 4-степень единицы лежит в H-образе: ((u : ZMod p)^4) ∈ oq_Himg. -/
lemma oq_pow4_mem_Himg (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (u : (ZMod p)ˣ) :
    ((u : ZMod p) ^ 4) ∈ oq_Himg p b := by
  let ub : (ZMod p)ˣ := Units.mk0 (b : ZMod p) (oq_b_ne_zero p b hp8 hord)
  have hz : u ^ 4 ∈ Subgroup.zpowers ub := oq_pow4_mem_zpowers p b hp8 hord u
  have hordU : orderOf ub = (p - 1) / 4 :=
    oq_unit_order p b (oq_b_ne_zero p b hp8 hord) hord
  have hmem : u ^ 4 ∈ (Finset.range (orderOf ub)).image (fun e : ℕ => ub ^ e) :=
    (mem_zpowers_iff_mem_range_orderOf (x := ub) (y := u ^ 4)).mp hz
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hku⟩
  have hku' : (b : ZMod p) ^ k = (u : ZMod p) ^ 4 := by
    calc
      (b : ZMod p) ^ k = ((ub : (ZMod p)ˣ) : ZMod p) ^ k := by simp [ub]
      _ = ((ub ^ k : (ZMod p)ˣ) : ZMod p) := by rw [← Units.val_pow_eq_pow_val]
      _ = ((u ^ 4 : (ZMod p)ˣ) : ZMod p) := congrArg Units.val hku
      _ = (u : ZMod p) ^ 4 := by rw [Units.val_pow_eq_pow_val]
  rw [oq_mem_Himg_iff]
  refine ⟨k, ?_, hku'.symm⟩
  simpa [oq_T, hordU] using hk

/-- **(Q4 ⊆ H, степенная форма)**: 4 ∣ i ⟹ (g : ZMod p)^i ∈ H-образ
(g — произвольная единица, не обязательно генератор). -/
lemma oq_gen_pow4_mem_Himg (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (g : (ZMod p)ˣ) {i : ℕ}
    (h4 : 4 ∣ i) : (g : ZMod p) ^ i ∈ oq_Himg p b := by
  rcases h4 with ⟨j, hj⟩
  have hm : ((g ^ j : (ZMod p)ˣ) : ZMod p) ^ 4 ∈ oq_Himg p b :=
    oq_pow4_mem_Himg p b hp8 hord (g ^ j)
  have hu : ((g ^ j : (ZMod p)ˣ) : ZMod p) ^ 4 = (g : ZMod p) ^ i := by
    calc
      ((g ^ j : (ZMod p)ˣ) : ZMod p) ^ 4 = ((g : ZMod p) ^ j) ^ 4 := by
        rw [Units.val_pow_eq_pow_val]
      _ = (g : ZMod p) ^ (j * 4) := by rw [pow_mul]
      _ = (g : ZMod p) ^ (4 * j) := by congr 1; rw [mul_comm]
      _ = (g : ZMod p) ^ i := by congr 1; rw [hj]
  rwa [hu] at hm

-- ============================================================
-- 4. ℂ-ЛЕММЫ: Re z + Re z³ = 0 при z⁴ = −1 (чистая вещественная алгебра)
-- ============================================================

/-- (z·I).re = −z.im. -/
lemma oq_mul_I_re (z : ℂ) : Complex.re (z * Complex.I) = -Complex.im z := by
  rw [Complex.mul_re]
  norm_num

/-- (z·(−I)).re = z.im. -/
lemma oq_mul_negI_re (z : ℂ) : Complex.re (z * -Complex.I) = Complex.im z := by
  rw [Complex.mul_re]
  norm_num

/-- z² = I ⟹ Re z − Im z = 0: Re(z²) = 0 и Im(z²) = 1 дают x² = y² и 2xy = 1,
x+y ≠ 0 (иначе 2xy = −2y² ≤ 0), а (x+y)(x−y) = x²−y² = 0 ⟹ x = y. -/
lemma oq_re_eq_im_of_sq_I {z : ℂ} (hz2 : z ^ 2 = Complex.I) :
    Complex.re z - Complex.im z = 0 := by
  have hre : Complex.re z ^ 2 - Complex.im z ^ 2 = 0 := by
    calc
      Complex.re z ^ 2 - Complex.im z ^ 2 = Complex.re (z * z) := by
        rw [Complex.mul_re]
        ring
      _ = Complex.re (z ^ 2) := by rw [pow_two]
      _ = 0 := by
        rw [hz2]
        norm_num
  have him : 2 * Complex.re z * Complex.im z = 1 := by
    calc
      2 * Complex.re z * Complex.im z = Complex.im (z * z) := by
        rw [Complex.mul_im]
        ring
      _ = Complex.im (z ^ 2) := by rw [pow_two]
      _ = 1 := by
        rw [hz2]
        norm_num
  have hne : Complex.re z + Complex.im z ≠ 0 := by
    intro h
    nlinarith [him, h, sq_nonneg (Complex.im z)]
  have hprod : (Complex.re z + Complex.im z) * (Complex.re z - Complex.im z) = 0 := by
    nlinarith [hre]
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-- z² = −I ⟹ Re z + Im z = 0 (аналогично: 2xy = −1, x−y ≠ 0). -/
lemma oq_re_neg_im_of_sq_negI {z : ℂ} (hz2 : z ^ 2 = -Complex.I) :
    Complex.re z + Complex.im z = 0 := by
  have hre : Complex.re z ^ 2 - Complex.im z ^ 2 = 0 := by
    calc
      Complex.re z ^ 2 - Complex.im z ^ 2 = Complex.re (z * z) := by
        rw [Complex.mul_re]
        ring
      _ = Complex.re (z ^ 2) := by rw [pow_two]
      _ = 0 := by
        rw [hz2]
        norm_num
  have him : 2 * Complex.re z * Complex.im z = -1 := by
    calc
      2 * Complex.re z * Complex.im z = Complex.im (z * z) := by
        rw [Complex.mul_im]
        ring
      _ = Complex.im (z ^ 2) := by rw [pow_two]
      _ = -1 := by
        rw [hz2]
        norm_num
  have hne : Complex.re z - Complex.im z ≠ 0 := by
    intro h
    nlinarith [him, h, sq_nonneg (Complex.re z)]
  have hprod : (Complex.re z + Complex.im z) * (Complex.re z - Complex.im z) = 0 := by
    nlinarith [hre]
  exact (mul_eq_zero.mp hprod).resolve_right hne

/-- **(ℂ-ядро hψR)** z⁴ = −1 ⟹ Re z + Re z³ = 0:
(z²−I)(z²+I) = 0 ⟹ z² = ±I; при z² = I: Re z³ = Re(z·I) = −Im z = −Re z;
при z² = −I: Re z³ = Im z = −Re z. -/
lemma oq_re_add_cube_of_fourth_neg_one (z : ℂ) (hz : z ^ 4 = -1) :
    Complex.re z + Complex.re (z ^ 3) = 0 := by
  have hsq : (z ^ 2) ^ 2 = -1 := by
    calc
      (z ^ 2) ^ 2 = z ^ 4 := by rw [← pow_mul]
      _ = -1 := hz
  have hfac : (z ^ 2 - Complex.I) * (z ^ 2 + Complex.I) = 0 := by
    calc
      (z ^ 2 - Complex.I) * (z ^ 2 + Complex.I) = (z ^ 2) ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - Complex.I * Complex.I := by
        rw [hsq]
        rw [pow_two]
      _ = 0 := by
        rw [Complex.I_mul_I]
        norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz2 : z ^ 2 = Complex.I := sub_eq_zero.mp h1
    have hmain : Complex.re z - Complex.im z = 0 := oq_re_eq_im_of_sq_I hz2
    have hz3re : Complex.re (z ^ 3) = -Complex.im z := by
      calc
        Complex.re (z ^ 3) = Complex.re (z * z ^ 2) := by
          congr 1
          ring
        _ = Complex.re (z * Complex.I) := by rw [hz2]
        _ = -Complex.im z := oq_mul_I_re z
    calc
      Complex.re z + Complex.re (z ^ 3) = Complex.re z + -Complex.im z := by rw [hz3re]
      _ = 0 := by linarith [hmain]
  · have hz2 : z ^ 2 = -Complex.I := eq_neg_of_add_eq_zero_left h2
    have hmain : Complex.re z + Complex.im z = 0 := oq_re_neg_im_of_sq_negI hz2
    have hz3re : Complex.re (z ^ 3) = Complex.im z := by
      calc
        Complex.re (z ^ 3) = Complex.re (z * z ^ 2) := by
          congr 1
          ring
        _ = Complex.re (z * -Complex.I) := by rw [hz2]
        _ = Complex.im z := oq_mul_negI_re z
    calc
      Complex.re z + Complex.re (z ^ 3) = Complex.re z + Complex.im z := by rw [hz3re]
      _ = 0 := by linarith [hmain]

/-- w⁴ = −1 ⟹ порядок w равен 8 (w⁸ = 1, w⁴ ≠ 1; делители 8, не делящие 4:
только 8). -/
lemma oq_order_eight {w : ℂ} (hw4 : w ^ 4 = -1) : orderOf w = 8 := by
  have hw8 : w ^ 8 = 1 := by
    calc
      w ^ 8 = (w ^ 4) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [hw4]; norm_num
  have hd8 : orderOf w ∣ 8 := (orderOf_dvd_iff_pow_eq_one (x := w)).mpr hw8
  have hnd4 : ¬ orderOf w ∣ 4 := by
    intro hd4
    have h4 : w ^ 4 = 1 := (orderOf_dvd_iff_pow_eq_one (x := w)).mp hd4
    rw [hw4] at h4
    norm_num at h4
  have hle : orderOf w ≤ 8 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 8) hd8
  interval_cases orderOf w
  · exfalso
    exact (by norm_num : ¬ (0 : ℕ) ∣ 8) hd8
  · exfalso
    exact hnd4 (by norm_num : (1 : ℕ) ∣ 4)
  · exfalso
    exact hnd4 (by norm_num : (2 : ℕ) ∣ 4)
  · exfalso
    exact (by norm_num : ¬ (3 : ℕ) ∣ 8) hd8
  · exfalso
    exact hnd4 (by norm_num : (4 : ℕ) ∣ 4)
  · exfalso
    exact (by norm_num : ¬ (5 : ℕ) ∣ 8) hd8
  · exfalso
    exact (by norm_num : ¬ (6 : ℕ) ∣ 8) hd8
  · exfalso
    exact (by norm_num : ¬ (7 : ℕ) ∣ 8) hd8
  · rfl

-- ============================================================
-- 5. ГЕНЕРАТОР g ГРУППЫ ЕДИНИЦ: порядок, g^{(p−1)/2} = −1, χ₂(g) = −1
-- ============================================================

/-- Порядок генератора g (в группе единиц) равен p−1. -/
lemma oq_gen_order (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units p

/-- Порядок (g : ZMod p) в моноиде поля равен p−1. -/
lemma oq_gen_order_monoid (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf (g : ZMod p) = p - 1 := by
  rw [orderOf_units]
  exact oq_gen_order p hg

/-- (g : ZMod p)^{(p−1)/2} = −1: единственный элемент порядка 2 в поле — −1. -/
lemma oq_gen_pow_half (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
  let y : ZMod p := (g : ZMod p) ^ ((p - 1) / 2)
  have hy2 : y ^ 2 = 1 := by
    calc
      y ^ 2 = (g : ZMod p) ^ (((p - 1) / 2) * 2) := by
        simp [y, pow_mul]
      _ = (g : ZMod p) ^ (p - 1) := by rw [oq_half_two_pred p hp8]
      _ = 1 := by
        simpa [oq_gen_order_monoid p hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  have hyne : y ≠ 1 := by
    intro h1
    have hd : orderOf (g : ZMod p) ∣ (p - 1) / 2 := by
      exact (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr (by simpa [y] using h1)
    rw [oq_gen_order_monoid p hg] at hd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (oq_half_pos p hp8) hd
    have hlt : (p - 1) / 2 < p - 1 := oq_half_lt_pred p hp8
    omega
  rcases sq_eq_one_iff.mp hy2 with h1 | hneg1
  · exact False.elim (hyne h1)
  · exact hneg1

/-- χ₂(g) = −1: генератор — квадратичный невычет (Эйлер: χ₂(g) ≡ g^{(p−1)/2} = −1,
значение ±1). -/
lemma oq_quadc_gen (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) = -1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact oq_p_ne_two p hp8
  have heul := quadraticChar_eq_pow_of_char_ne_two' (F := ZMod p) hrc (g : ZMod p)
  have hghalf := oq_gen_pow_half p hp8 hg
  have hcast : (((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ZMod p)) = -1 := by
    calc
      (((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ZMod p))
          = (g : ZMod p) ^ (Fintype.card (ZMod p) / 2) := heul
      _ = (g : ZMod p) ^ ((p - 1) / 2) := by
        congr 1
        rw [ZMod.card, oq_p_div_two p hp8]
      _ = -1 := hghalf
  have hgne : (g : ZMod p) ≠ 0 := by
    have hiu : IsUnit ((g : ZMod p) : ZMod p) := by exact ⟨g, rfl⟩
    exact (isUnit_iff_ne_zero.mp hiu)
  have hq1 : (quadraticChar (ZMod p) (g : ZMod p)) ^ 2 = 1 := by
    calc
      (quadraticChar (ZMod p) (g : ZMod p)) ^ 2 = quadraticChar (ZMod p) ((g : ZMod p) ^ 2) := by
        rw [map_pow]
      _ = 1 := quadraticChar_sq_one' hgne
  rcases sq_eq_one_iff.mp hq1 with h1 | hneg1
  · exfalso
    have hc : (1 : ZMod p) = (-1 : ZMod p) := by
      simpa [h1] using hcast
    have htwo : (2 : ZMod p) = 0 := by
      have hsum : (1 : ZMod p) + (1 : ZMod p) = 0 := by
        calc
          (1 : ZMod p) + (1 : ZMod p) = (-1 : ZMod p) + (1 : ZMod p) :=
            congrArg (fun x : ZMod p => x + 1) hc
          _ = 0 := by ring
      calc
        (2 : ZMod p) = (1 : ZMod p) + (1 : ZMod p) := by ring
        _ = 0 := hsum
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) hdvd
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact oq_p_ne_two p hp8 (by omega)
  · change (((quadraticChar (ZMod p) (g : ZMod p) : ℤ)) : ℂ) = (-1 : ℂ)
    rw [hneg1]
    norm_num

-- ============================================================
-- 6. ВЫВОД hψR: ψ⁴ = χ₂ + H ⊇ Q4 ⟹ Re((ψ³) a) = −Re(ψ a) вне H
-- ============================================================

/-- **(W1-вспомогательная)** (ψ a)² = 1, a ≠ 0 ⟹ a ∈ H (для ψ⁴ = χ₂):
a = g^i, ζ := ψ(g), ζ⁴ = −1 ⟹ порядок ζ = 8; (ψa)² = ζ^{2i} = 1 ⟹ 8 | 2i
⟹ 4 | i ⟹ a = (g^{i/4})⁴ — 4-степень ⟹ a ∈ H (H ⊇ Q4). -/
lemma oq_sq_one_mem_H (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (ψ : MulChar (ZMod p) ℂ)
    (hψ4 : ∀ a : ZMod p, (ψ ^ 4) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ))
    (a : ZMod p) (ha0 : a ≠ 0) (hsq : (ψ a) ^ 2 = 1) :
    a ∈ oq_Himg p b := by
  classical
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  let ua : (ZMod p)ˣ := Units.mk0 a ha0
  have hmem : ua ∈ (Finset.range (orderOf g)).image (fun e : ℕ => g ^ e) :=
    (mem_zpowers_iff_mem_range_orderOf (x := g) (y := ua)).mp (hg ua)
  rcases Finset.mem_image.mp hmem with ⟨i, _hi, hgi⟩
  have hapow : a = (g : ZMod p) ^ i := by
    calc
      a = (ua : ZMod p) := rfl
      _ = ((g ^ i : (ZMod p)ˣ) : ZMod p) := by exact (congrArg Units.val hgi).symm
      _ = (g : ZMod p) ^ i := by rw [Units.val_pow_eq_pow_val]
  have hζ4 : (ψ (g : ZMod p)) ^ 4 = -1 := by
    calc
      (ψ (g : ZMod p)) ^ 4 = (ψ ^ 4) (g : ZMod p) :=
        (MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0) (g : ZMod p)).symm
      _ = ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) := hψ4 (g : ZMod p)
      _ = -1 := oq_quadc_gen p hp8 hg
  have hζord : orderOf (ψ (g : ZMod p)) = 8 := oq_order_eight hζ4
  have hψi : ψ a = (ψ (g : ZMod p)) ^ i := by
    calc
      ψ a = ψ ((g : ZMod p) ^ i) := by rw [hapow]
      _ = (ψ (g : ZMod p)) ^ i := map_pow ψ (g : ZMod p) i
  have hζ2i : (ψ (g : ZMod p)) ^ (2 * i) = 1 := by
    calc
      (ψ (g : ZMod p)) ^ (2 * i) = (ψ (g : ZMod p)) ^ (i * 2) := by congr 1; rw [mul_comm]
      _ = ((ψ (g : ZMod p)) ^ i) ^ 2 := by rw [pow_mul]
      _ = (ψ a) ^ 2 := by rw [← hψi]
      _ = 1 := hsq
  have h8d : 8 ∣ 2 * i := by
    have hd : orderOf (ψ (g : ZMod p)) ∣ 2 * i :=
      (orderOf_dvd_iff_pow_eq_one (x := ψ (g : ZMod p))).mpr hζ2i
    simpa [hζord] using hd
  have h4i : 4 ∣ i := by
    rcases h8d with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    omega
  have hmemH : (g : ZMod p) ^ i ∈ oq_Himg p b :=
    oq_gen_pow4_mem_Himg p b hp8 hord g h4i
  rwa [← hapow] at hmemH

/-- **(ВЫВОД hψR)** Для четверть-периода 1/p (p ≡ 1 (mod 8), ord_p(b) = (p−1)/4)
и характера ψ с ψ⁴ = χ₂ (квадратичный характер, hψ4 — как в xah_main_clean):

    ∀ a ∉ H = {r_i}:  Re(ψ³(a)) = −Re(ψ(a))   (гипотеза hψR из x4_main_clean).

Разбор: a = 0 — обе части 0; a ≠ 0: (ψa)⁴ = χ₂(a) = ±1 (χ₂(a)² = 1 для
a ≠ 0). χ₂(a) = −1: (ψa)⁴ = −1 ⟹ Re(ψa) + Re((ψa)³) = 0
(oq_re_add_cube_of_fourth_neg_one). χ₂(a) = 1: (ψa)² = ±1: −1 даёт
(ψa)³ = −(ψa); +1 исключено: (ψa)² = 1 ⟹ a ∈ H (oq_sq_one_mem_H) —
противоречие с a ∉ H.

H здесь — oq_Himg (rfl-копия XAltK4.x4_Himg), так что теорема применима к
x4_main_clean (x_alt_k4.lean) подстановкой hψR := oq_hpsiR. -/
theorem oq_hpsiR (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (ψ : MulChar (ZMod p) ℂ)
    (hψ4 : ∀ a : ZMod p, (ψ ^ 4) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    ∀ a : ZMod p, a ∉ oq_Himg p b → Complex.re ((ψ ^ 3) a) = -Complex.re (ψ a) := by
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    rw [MulChar.map_nonunit ψ (by simp : ¬ IsUnit (0 : ZMod p)),
      MulChar.map_nonunit (ψ ^ 3) (by simp : ¬ IsUnit (0 : ZMod p))]
    simp
  · have hq2 : ((quadraticChar (ZMod p) a : ℤ) ^ 2) = 1 := by
      calc
        ((quadraticChar (ZMod p) a : ℤ) ^ 2)
            = (quadraticChar (ZMod p) a) * (quadraticChar (ZMod p) a) := by rw [pow_two]
        _ = quadraticChar (ZMod p) (a * a) :=
              (map_mul (quadraticChar (ZMod p)) a a).symm
        _ = quadraticChar (ZMod p) (a ^ 2) := by rw [← sq]
        _ = 1 := quadraticChar_sq_one' ha0
    rcases sq_eq_one_iff.mp hq2 with hq1 | hqneg1
    · -- χ₂(a) = 1: (ψa)² = ±1
      have hw4 : (ψ a) ^ 4 = 1 := by
        calc
          (ψ a) ^ 4 = (ψ ^ 4) a := (MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0) a).symm
          _ = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := hψ4 a
          _ = 1 := by rw [hq1]; norm_num
      have hw4sq : ((ψ a) ^ 2) ^ 2 = 1 := by
        calc
          ((ψ a) ^ 2) ^ 2 = (ψ a) ^ 4 := by rw [← pow_mul]
          _ = 1 := hw4
      have hfac : ((ψ a) ^ 2 - 1) * ((ψ a) ^ 2 + 1) = 0 := by
        calc
          ((ψ a) ^ 2 - 1) * ((ψ a) ^ 2 + 1) = ((ψ a) ^ 2) ^ 2 - 1 := by ring
          _ = 0 := by rw [hw4sq]; norm_num
      rcases mul_eq_zero.mp hfac with h1 | h2
      · -- (ψa)² = 1 ⟹ a ∈ H — противоречие с a ∉ H
        have hmem := oq_sq_one_mem_H p b hp8 hord ψ hψ4 a ha0 (sub_eq_zero.mp h1)
        exact False.elim (ha hmem)
      · -- (ψa)² = −1 ⟹ (ψa)³ = −(ψa)
        have hw2 : (ψ a) ^ 2 = -1 := eq_neg_of_add_eq_zero_left h2
        have hw3 : (ψ a) ^ 3 = -(ψ a) := by
          calc
            (ψ a) ^ 3 = (ψ a) * (ψ a) ^ 2 := by ring
            _ = (ψ a) * -1 := by rw [hw2]
            _ = -(ψ a) := by ring
        rw [show (ψ ^ 3) a = (ψ a) ^ 3 by
          exact MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0) a]
        rw [hw3]
        simp
    · -- χ₂(a) = −1: (ψa)⁴ = −1 ⟹ Re-пара
      have hw4 : (ψ a) ^ 4 = -1 := by
        calc
          (ψ a) ^ 4 = (ψ ^ 4) a := (MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0) a).symm
          _ = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := hψ4 a
          _ = -1 := by rw [hqneg1]; norm_num
      have hsum := oq_re_add_cube_of_fourth_neg_one (ψ a) hw4
      rw [show (ψ ^ 3) a = (ψ a) ^ 3 by
        exact MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0) a]
      linarith

end OrbitQuartic
