import Mathlib
import x_alt_half_pre
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Complex.Basic
import conv_s3_real
import x_alt_hminus
import orbit_legendre

/-!
# x_alt_hhalf.lean — k=2 ОБЩАЯ ТЕОРЕМА: X = (b+1)·Re B₁,ψ₄  (задача B2)

Полупериод (half-reptend): p ≡ 1 (mod 4), T = (p−1)/2 = ord_p(b) (чётно),
период 1/p в базе b имеет длину T: r_i = b^i mod p (i = 0..T−1), d_i = ⌊b·r_i/p⌋.
X := Σ_{i<T} (−1)^i·d_i. ψ : MulChar (ZMod p) ℂ — характер порядка 4 (гипотезы:
ψ(b) = −1; вне подгруппы ⟨b⟩ значения ψ чисто мнимые: conj(ψ a) = −ψ a).

ДОКАЗЫВАЕМ (k=2, аналог DFT-3, theorems.md; x_alt_theorem_proof.md (b)):
(б) (целочисленная свёртка)   p·X = (b+1)·S_H,  S_H := Σ_{i<T}(−1)^i·r_i;
(в) (Re-часть)                S_H = Re(Σ_{a}ψ(a)·a)  — комплексный мост;
(г) (ФИНАЛ)                   X = (b+1)·Re B₁,ψ,  B₁,ψ := (1/p)·Σ_a ψ(a)·a.

Ключ (б): биекция-сдвиг i ↦ (i+1) mod T на Finset.range T (T чётно, r_T = r_0 = 1,
sgn T = 1): Σ_i (−1)^i·r_{i+1} = −S_H. Знак (−1)^i = ψ(r_i) (ψ(b) = −1).

0 sorry/axiom/admit. Только полные имена.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalf

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- T := (p−1)/2 — длина полупериода (k = 2: ord_p(b) = T). -/
def xah_T (p : ℕ) : ℕ := (p - 1) / 2

/-- X := Σ_{i<T} (−1)^i·d_i — знакопеременная сумма цифр полупериода 1/p
(d_i = r3_d p b i = (b·r_i)/p — цифры «деления в столбик», ConvS3Real). -/
def xah_X (p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (xah_T p), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)

/-- S_H := Σ_{i<T} (−1)^i·r_i — знакопеременная сумма остатков подгруппы ⟨b⟩. -/
def xah_SH (p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (xah_T p), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)

/-- H := {r_i : i < T} ⊆ ZMod p — множество остатков (представители ⟨b⟩). -/
def xah_Himg (p b : ℕ) : Finset (ZMod p) :=
  (Finset.range (xah_T p)).image (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))

/-- B₁,ψ := (1/p)·Σ_{a ∈ ZMod p} ψ(a)·(a.val) — первое обобщённое число Бернулли
(ψ(0) = 0 автоматически, слагаемое a = 0 равно нулю). -/
def xah_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ψ a * (a.val : ℂ)

/-- S_all := Σ_{a ∈ ZMod p} ψ(a)·(a.val) — полная ψ-сумма (p·B₁,ψ). -/
def xah_Sall (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, ψ a * (a.val : ℂ)

/-- S_H,ψ := Σ_{a ∈ H} ψ(a)·(a.val) — ψ-сумма по подгруппе ⟨b⟩. -/
def xah_SHimg (p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a ∈ xah_Himg p b, ψ a * (a.val : ℂ)

-- ============================================================
-- 2. АРИФМЕТИКА: p ≡ 1 (mod 4) ⟹ 5 ≤ p, T чётно, T ≥ 1
-- ============================================================

/-- p % 4 = 1 ⟹ p = 4·(p/4) + 1 (остаток). -/
lemma xah_mod4 (p : ℕ) (hp1 : p % 4 = 1) : p = 4 * (p / 4) + 1 := by
  simpa [hp1] using (Nat.div_add_mod p 4).symm

/-- p % 4 = 1 (p простое) ⟹ 5 ≤ p. -/
lemma xah_five_le (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) : 5 ≤ p := by
  have hpm := xah_mod4 p hp1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpne : p ≠ 1 := by
    intro hp
    omega
  have hqpos : 0 < p / 4 := by
    by_contra hq
    have hq0 : p / 4 = 0 := Nat.eq_zero_of_not_pos hq
    have hp1' : p = 1 := by rw [hpm, hq0]
    exact hpne hp1'
  have hq1 : 1 ≤ p / 4 := hqpos
  omega

/-- T = 2·(p/4) при p ≡ 1 (mod 4) (T чётно). -/
lemma xah_T_double (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) :
    xah_T p = 2 * (p / 4) := by
  have hpm := xah_mod4 p hp1
  have hp1eq : p - 1 = 4 * (p / 4) := by omega
  calc
    xah_T p = (4 * (p / 4)) / 2 := by
      unfold xah_T
      rw [hp1eq]
    _ = (2 * (p / 4)) * 2 / 2 := by
      congr 1
      ring
    _ = 2 * (p / 4) := by
      rw [mul_comm (2 * (p / 4)) 2]
      exact Nat.mul_div_right (2 * (p / 4)) (by norm_num : (0 : ℕ) < 2)

/-- 0 < T при p ≡ 1 (mod 4) (p простое). -/
lemma xah_T_pos (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) : 0 < xah_T p := by
  have hp5 := xah_five_le p hp1
  have hq : 1 ≤ (p - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : ℕ) < 2)]
    omega
  exact lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hq

/-- sgn(2q) = 1: (−1)^{2q} = 1. -/
lemma xah_sgn_two_mul (q : ℕ) : ConvS3Real.s3_sgn (2 * q) = 1 := by
  unfold ConvS3Real.s3_sgn
  rw [pow_mul]
  norm_num

/-- sgn T = 1 при p ≡ 1 (mod 4). -/
lemma xah_sgn_T (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) :
    ConvS3Real.s3_sgn (xah_T p) = 1 := by
  rw [xah_T_double p hp1]
  exact xah_sgn_two_mul (p / 4)

/-- T < p−1 при p ≡ 1 (mod 4). -/
lemma xah_T_lt_pred (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) : xah_T p < p - 1 := by
  unfold xah_T
  apply Nat.div_lt_self
  · have hp5 := xah_five_le p hp1
    omega
  · norm_num

/-- sgn succ: (−1)^{i+1} = −(−1)^i. -/
lemma xah_sgn_succ (i : ℕ) : ConvS3Real.s3_sgn (i + 1) = -ConvS3Real.s3_sgn i := by
  unfold ConvS3Real.s3_sgn
  rw [pow_succ]
  ring

-- ============================================================
-- 3. ОСТАТКИ И КЛАССЫ В ZMod p
-- ============================================================

/-- Класс остатка: (r_i : ZMod p) = (b : ZMod p)^i. -/
lemma xah_r_class (p b i : ℕ) :
    ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  unfold ConvS3Real.r3_r
  rw [ConvS3Real.r3_zmod_mod_natCast]
  exact Nat.cast_pow b i

/-- b^T = 1 из orderOf (b : ZMod p) = T. -/
lemma xah_pow_order (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (b : ZMod p) ^ xah_T p = 1 := by
  simpa [xah_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- r_0 = 1 (p > 1). -/
lemma xah_r_zero (p b : ℕ) (hp : 1 < p) : ConvS3Real.r3_r p b 0 = 1 := by
  unfold ConvS3Real.r3_r
  simp
  exact Nat.mod_eq_of_lt hp

/-- r_T = 1: остаток периода возвращается в начало (b^T ≡ 1 (mod p)). -/
lemma xah_r_T (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ConvS3Real.r3_r p b (xah_T p) = 1 := by
  have hcl : ((ConvS3Real.r3_r p b (xah_T p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    calc
      ((ConvS3Real.r3_r p b (xah_T p) : ℕ) : ZMod p) = (b : ZMod p) ^ xah_T p :=
        xah_r_class p b (xah_T p)
      _ = ((1 : ℕ) : ZMod p) := by simpa using (xah_pow_order p b hord)
  have hmod : ConvS3Real.r3_r p b (xah_T p) ≡ 1 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (ConvS3Real.r3_r p b (xah_T p)) 1 p).mp hcl
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (ConvS3Real.r3_r_lt p b (xah_T p) (Fact.out : p.Prime).pos)
    (Nat.Prime.one_lt (Fact.out : p.Prime))

/-- r_{i+1} = r_{(i+1) mod T} при i < T (обёртка индекса: только i+1 = T нетривиально). -/
lemma xah_r_wrap (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (hi : i < xah_T p) :
    ConvS3Real.r3_r p b ((i + 1) % xah_T p) = ConvS3Real.r3_r p b (i + 1) := by
  by_cases hlt : i + 1 < xah_T p
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = xah_T p := by
      have hle : i + 1 ≤ xah_T p := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hrT : ConvS3Real.r3_r p b (xah_T p) = 1 := xah_r_T p b hord
    have hr0 : ConvS3Real.r3_r p b 0 = 1 := xah_r_zero p b (Nat.Prime.one_lt (Fact.out : p.Prime))
    rw [hrT, hr0]

/-- sgn((i+1) mod T) = sgn(i+1) при i < T (T чётно). -/
lemma xah_sgn_wrap (p : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) {i : ℕ}
    (hi : i < xah_T p) :
    ConvS3Real.s3_sgn ((i + 1) % xah_T p) = ConvS3Real.s3_sgn (i + 1) := by
  by_cases hlt : i + 1 < xah_T p
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = xah_T p := by
      have hle : i + 1 ≤ xah_T p := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hT : ConvS3Real.s3_sgn (xah_T p) = 1 := xah_sgn_T p hp1
    have h0 : ConvS3Real.s3_sgn 0 = 1 := by rfl
    rw [hT, h0]

/-- (b : ZMod p) ≠ 0: b^T = 1 и T ≥ 1. -/
lemma xah_g_ne_zero (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hT := xah_pow_order p b hord
  have hTpos : 0 < xah_T p := xah_T_pos p hp1
  rw [hz] at hT
  rw [zero_pow (ne_of_gt hTpos)] at hT
  have hone : (1 : ZMod p) ≠ 0 := by
    haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
    exact one_ne_zero
  exact hone hT.symm

/-- g^i ≠ 0 для i < T (g := (b : ZMod p)). -/
lemma xah_g_pow_ne_zero (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} :
    (b : ZMod p) ^ i ≠ 0 := by
  have hg : (b : ZMod p) ≠ 0 := xah_g_ne_zero p b hp1 hord
  exact pow_ne_zero i hg

/-- r_i ≠ 0 для i < T. -/
lemma xah_r_ne_zero (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (_hi : i < xah_T p) :
    ConvS3Real.r3_r p b i ≠ 0 := by
  intro hz
  have hg : (b : ZMod p) ^ i ≠ 0 := xah_g_pow_ne_zero p b hp1 hord (i := i)
  apply hg
  calc
    (b : ZMod p) ^ i = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := (xah_r_class p b i).symm
    _ = 0 := by rw [hz]; norm_num

/-- (r_i : ZMod p).val = r_i (канонический представитель, r_i < p). -/
lemma xah_r_val (p b i : ℕ) (hp : 0 < p) :
    ZMod.val ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ConvS3Real.r3_r p b i := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (ConvS3Real.r3_r_lt p b i hp)

/-- 1 ≤ r_i при i < T (r_i ≠ 0). -/
lemma xah_r_pos (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (hi : i < xah_T p) :
    1 ≤ ConvS3Real.r3_r p b i := by
  have hz : ConvS3Real.r3_r p b i ≠ 0 := xah_r_ne_zero p b hp1 hord hi
  have hp : 0 < ConvS3Real.r3_r p b i := Nat.pos_of_ne_zero hz
  omega

/-- Инъективность степеней: g^i = g^j, i,j < T ⟹ i = j (порядок g равен T). -/
lemma xah_pow_inj (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i j : ℕ}
    (hi : i < xah_T p) (hj : j < xah_T p) (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) :
    i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    exact xah_T_pos p hp1
  have hcong : i ≡ j [MOD xah_T p] := by
    simpa [xah_T, hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков: r_i = r_j, i,j < T ⟹ i = j. -/
lemma xah_r_inj (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i j : ℕ}
    (hi : i < xah_T p) (hj : j < xah_T p) (h : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j) :
    i = j := by
  have hz0 : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) :=
    congrArg (fun t : ℕ => (t : ZMod p)) h
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa [xah_r_class] using hz0
  exact xah_pow_inj p b hp1 hord hi hj hpow

/-- Set.InjOn-форма инъективности i ↦ (r_i : ZMod p) на range T. -/
lemma xah_cast_injOn (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    Set.InjOn (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p)) (Finset.range (xah_T p) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < xah_T p := by simpa using hi
  have hj' : j < xah_T p := by simpa using hj
  have hr : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j := by
    have hv := congrArg ZMod.val h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    simpa [xah_r_val p b i hp, xah_r_val p b j hp] using hv
  exact xah_r_inj p b hp1 hord hi' hj' hr

-- ============================================================
-- 4. ЦИКЛИЧЕСКИЙ СДВИГ: сумма по i < T инвариантна при i ↦ (i+1) mod T
-- ============================================================

/-- (i+1) mod T < T при 0 < T. -/
lemma xah_mod_lt (T i : ℕ) (hT : 0 < T) : (i + 1) % T < T :=
  Nat.mod_lt (i + 1) hT

/-- σ(i) := (i+1) mod T — биекция-сдвиг на range T: сумма не меняется. -/
lemma xah_shift_sum (T : ℕ) (hT : 0 < T) {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    (∑ i ∈ Finset.range T, F ((i + 1) % T)) = ∑ i ∈ Finset.range T, F i := by
  classical
  refine Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => F ((i + 1) % T)) (g := F) (fun a ha => (a + 1) % T) ?_ ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_range.mpr (xah_mod_lt T a hT)
  · intro a₁ ha₁ a₂ ha₂ h
    have h₁ : a₁ < T := Finset.mem_range.mp ha₁
    have h₂ : a₂ < T := Finset.mem_range.mp ha₂
    have hle₁ : a₁ + 1 ≤ T := Nat.succ_le_of_lt h₁
    have hle₂ : a₂ + 1 ≤ T := Nat.succ_le_of_lt h₂
    rcases Nat.lt_or_eq_of_le hle₁ with h1 | e1 <;> rcases Nat.lt_or_eq_of_le hle₂ with h2 | e2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
      omega
    · rw [Nat.mod_eq_of_lt h1, e2, Nat.mod_self] at h
      omega
    · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt h2] at h
      omega
    · omega
  · intro b hb
    have hb' : b < T := Finset.mem_range.mp hb
    by_cases hb0 : b = 0
    · refine ⟨T - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hT1 : T - 1 < T := by omega
        exact hT1
      · have hsub : (T - 1) + 1 = T := by omega
        rw [hsub, hb0, Nat.mod_self]
    · refine ⟨b - 1, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · have hsub : (b - 1) + 1 = b := Nat.sub_add_cancel (by omega : 1 ≤ b)
        rw [hsub]
        exact Nat.mod_eq_of_lt hb'
  · intro a ha
    rfl

-- ============================================================
-- 5. (б) ЦЕЛОЧИСЛЕННАЯ СВЁРТКА: p·X = (b+1)·S_H
-- ============================================================

/-- Цифра-идентичность (в ℤ): p·d_i = b·r_i − r_{i+1} при i < T
(из длинного деления r3_longdiv: b·r_i = d_i·p + r_{i+1}). -/
lemma xah_digit_int (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1) {i : ℕ}
    (hi : i < xah_T p) :
    (p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ) =
      ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
  have hil : i < p - 1 := lt_trans hi (xah_T_lt_pred p hp1)
  have hld := (ConvS3Real.r3_longdiv p b (by exact (Fact.out : p.Prime).pos) i hil).1
  -- hld : b·r_i = d_i·p + r_{i+1}
  have hz : ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) =
      ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) + ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast hld
  have h1 : ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) =
      (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ) := by rw [Nat.cast_mul]
  have h2 : ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) =
      (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ) := by rw [Nat.cast_mul]
  calc
    (p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)
        = (ConvS3Real.r3_d p b i : ℤ) * (p : ℤ) := by ring
    _ = ((ConvS3Real.r3_d p b i * p : ℕ) : ℤ) := by rw [h1]
    _ = ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
          rw [hz]
          ring
    _ = (b : ℤ) * (ConvS3Real.r3_r p b i : ℤ)
          - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by rw [h2]

/-- Терм-обёртка: sgn(i)·r_{i+1} = −(sgn((i+1) mod T)·r_{((i+1) mod T)}) при i < T. -/
lemma xah_term_wrap (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i : ℕ} (hi : i < xah_T p) :
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) =
      -(ConvS3Real.s3_sgn ((i + 1) % xah_T p) *
        ((ConvS3Real.r3_r p b ((i + 1) % xah_T p) : ℕ) : ℤ)) := by
  calc
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)
        = -(ConvS3Real.s3_sgn (i + 1) * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          rw [xah_sgn_succ]
          ring
    _ = -(ConvS3Real.s3_sgn ((i + 1) % xah_T p) *
          ((ConvS3Real.r3_r p b ((i + 1) % xah_T p) : ℕ) : ℤ)) := by
          rw [← xah_sgn_wrap p hp1 hi, ← xah_r_wrap p b hord hi]

/-- Σ_{i<T} sgn(i)·r_{i+1} = −S_H (циклический сдвиг + чётность T). -/
lemma xah_shift_neg (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (∑ i ∈ Finset.range (xah_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) = -xah_SH p b := by
  calc
    (∑ i ∈ Finset.range (xah_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (xah_T p),
            -(ConvS3Real.s3_sgn ((i + 1) % xah_T p) *
              ((ConvS3Real.r3_r p b ((i + 1) % xah_T p) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact xah_term_wrap p b hp1 hord (Finset.mem_range.mp hi)
    _ = -(∑ i ∈ Finset.range (xah_T p),
            ConvS3Real.s3_sgn ((i + 1) % xah_T p) *
              ((ConvS3Real.r3_r p b ((i + 1) % xah_T p) : ℕ) : ℤ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ Finset.range (xah_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)) := by
          congr 1
          exact xah_shift_sum (xah_T p) (xah_T_pos p hp1)
            (fun i : ℕ => ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
    _ = -xah_SH p b := rfl

/-- **(б) Целочисленная свёртка**: (p:ℤ)·X = ((b+1:ℕ):ℤ)·S_H.
Доказательство: p·X = Σ sgn(i)·(b·r_i − r_{i+1}) [цифра-идентичность] =
b·S_H − Σ sgn(i)·r_{i+1} = b·S_H + S_H [xah_shift_neg] = (b+1)·S_H. -/
theorem xah_convolve_int (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (p : ℤ) * xah_X p b = ((b + 1 : ℕ) : ℤ) * xah_SH p b := by
  unfold xah_X
  calc
    (p : ℤ) * (∑ i ∈ Finset.range (xah_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (xah_T p),
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (xah_T p),
            ConvS3Real.s3_sgn i *
              (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < xah_T p := Finset.mem_range.mp hi
          have hd := xah_digit_int p b hp1 hi'
          calc
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
                = ConvS3Real.s3_sgn i * ((p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
                  ring
            _ = ConvS3Real.s3_sgn i *
                  (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                    - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
                  rw [hd]
    _ = ∑ i ∈ Finset.range (xah_T p),
            ((b : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
              - ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.cast_mul]
          ring
    _ = (b : ℤ) * (∑ i ∈ Finset.range (xah_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
        - ∑ i ∈ Finset.range (xah_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
    _ = (b : ℤ) * xah_SH p b - (-xah_SH p b) := by
          rw [xah_shift_neg p b hp1 hord]
          rfl
    _ = ((b + 1 : ℕ) : ℤ) * xah_SH p b := by
          have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          rw [hb1]
          ring

-- ============================================================
-- 6. ХАРАКТЕР ψ: значение на остатках и мост S_H ↔ S_H,ψ
-- ============================================================

/-- ψ(r_i) = (−1)^i: значение характера на остатке периода (ψ(b) = −1). -/
lemma xah_psi_class (p b i : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (-1 : ℂ) ^ i := by
  calc
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ψ ((b : ZMod p) ^ i) := by rw [xah_r_class p b i]
    _ = ψ (b : ZMod p) ^ i := by rw [map_pow]
    _ = (-1 : ℂ) ^ i := by rw [hψb]

/-- Каст знака: ((sgn i : ℤ) : ℂ) = (−1 : ℂ)^i. -/
lemma xah_sgn_c_cast (i : ℕ) : ((ConvS3Real.s3_sgn i : ℤ) : ℂ) = (-1 : ℂ) ^ i := by
  unfold ConvS3Real.s3_sgn
  rw [Int.cast_pow]
  norm_num

/-- ψ веществен на H = {r_i}: conj(ψ a) = ψ a для a ∈ H (значения ±1). -/
lemma xah_psi_real (p b : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ∀ a : ZMod p, a ∈ xah_Himg p b → starRingEnd ℂ (ψ a) = ψ a := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
  calc
    starRingEnd ℂ (ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p))
        = starRingEnd ℂ ((-1 : ℂ) ^ i) := by rw [xah_psi_class p b i ψ hψb]
    _ = (-1 : ℂ) ^ i := by
          rw [map_pow (starRingEnd ℂ)]
          norm_num
    _ = ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := by rw [xah_psi_class p b i ψ hψb]

/-- **(мост)** S_H,ψ = S_H (в ℂ): ψ-сумма по подгруппе равна знакопеременной
сумме остатков: переиндексация i ↦ r_i (биекция) + ψ(r_i) = (−1)^i. -/
theorem xah_SHimg_eq_SH (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    xah_SHimg p b ψ = (xah_SH p b : ℂ) := by
  unfold xah_SHimg xah_SH
  calc
    (∑ a ∈ xah_Himg p b, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (xah_T p),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * (((ConvS3Real.r3_r p b i : ℕ) : ZMod p).val : ℂ) := by
          rw [xah_Himg]
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
            (s := Finset.range (xah_T p))
            (xah_cast_injOn p b hp1 hord))
    _ = ∑ i ∈ Finset.range (xah_T p),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hp : 0 < p := (Fact.out : p.Prime).pos
          rw [xah_r_val p b i hp]
    _ = ∑ i ∈ Finset.range (xah_T p),
            ((ConvS3Real.s3_sgn i : ℤ) : ℂ) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [xah_psi_class p b i ψ hψb, ← xah_sgn_c_cast i]
    _ = (xah_SH p b : ℂ) := by
          unfold xah_SH
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          norm_num

-- ============================================================
-- 7. (в) S_H = Re(S_all): ψ-разложение по H и дополнению
-- ============================================================

/-- Сопряжение полной суммы: conj(Σ ψ(a)·a) = Σ conj(ψ(a))·a. -/
lemma xah_star_sall (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    starRingEnd ℂ (xah_Sall p ψ) = ∑ a : ZMod p, starRingEnd ℂ (ψ a) * (a.val : ℂ) := by
  unfold xah_Sall
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [map_mul (starRingEnd ℂ), Complex.conj_natCast]

/-- Разложение суммы по ZMod p на H-часть и дополнение. -/
lemma xah_sum_split (p : ℕ) [Fact p.Prime] (H : Finset (ZMod p)) (f : ZMod p → ℂ) :
    (∑ a : ZMod p, f a) =
      (∑ a ∈ H, f a) + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ H)), f a := by
  classical
  calc
    (∑ a : ZMod p, f a) = ∑ a ∈ (Finset.univ : Finset (ZMod p)), f a := by simp
    _ = (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∈ H)), f a)
        + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ H)), f a := by
          exact (Finset.sum_filter_add_sum_filter_not
            (s := (Finset.univ : Finset (ZMod p))) (p := fun a : ZMod p => a ∈ H)
            (f := f)).symm
    _ = (∑ a ∈ H, f a) + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ H)), f a := by
          congr 1
          have heq : (Finset.univ.filter (fun a : ZMod p => a ∈ H)) = H := by
            ext a
            simp
          rw [heq]

/-- **(в)** S_H = (S_all + conj S_all)/2: на H значения ψ вещественны (±1),
вне H (гипотеза hψC) — чисто мнимы, поэтому вещественная часть полной суммы
собирается ровно по подгруппе H = {r_i}. -/
theorem xah_sall_half (p b : ℕ) [Fact p.Prime]
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψC : ∀ a : ZMod p, a ∉ xah_Himg p b → starRingEnd ℂ (ψ a) = -ψ a) :
    xah_SHimg p b ψ = (xah_Sall p ψ + starRingEnd ℂ (xah_Sall p ψ)) / 2 := by
  classical
  have hsplit (f : ZMod p → ℂ) :
      (∑ a : ZMod p, f a) =
        (∑ a ∈ xah_Himg p b, f a)
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)), f a := by
    exact xah_sum_split p (xah_Himg p b) f
  have hS1 : xah_Sall p ψ =
      (∑ a ∈ xah_Himg p b, ψ a * (a.val : ℂ))
        + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
            ψ a * (a.val : ℂ) := by
    unfold xah_Sall
    exact hsplit (fun a : ZMod p => ψ a * (a.val : ℂ))
  have hS2 : starRingEnd ℂ (xah_Sall p ψ) =
      (∑ a ∈ xah_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ))
        + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
            starRingEnd ℂ (ψ a) * (a.val : ℂ) := by
    calc
      starRingEnd ℂ (xah_Sall p ψ) = ∑ a : ZMod p, starRingEnd ℂ (ψ a) * (a.val : ℂ) :=
        xah_star_sall p ψ
      _ = (∑ a ∈ xah_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
              starRingEnd ℂ (ψ a) * (a.val : ℂ) :=
            hsplit (fun a : ZMod p => starRingEnd ℂ (ψ a) * (a.val : ℂ))
  have hH : (∑ a ∈ xah_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ)) =
      ∑ a ∈ xah_Himg p b, ψ a * (a.val : ℂ) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [xah_psi_real p b ψ hψb a ha]
  have hC : (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
        starRingEnd ℂ (ψ a) * (a.val : ℂ)) =
      -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
          ψ a * (a.val : ℂ)) := by
    calc
      (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
          starRingEnd ℂ (ψ a) * (a.val : ℂ))
          = ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
              -(ψ a * (a.val : ℂ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            have haC : a ∉ xah_Himg p b := (Finset.mem_filter.mp ha).2
            rw [hψC a haC]
            ring
      _ = -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ xah_Himg p b)),
            ψ a * (a.val : ℂ)) := by
            rw [Finset.sum_neg_distrib]
  have hsum : xah_Sall p ψ + starRingEnd ℂ (xah_Sall p ψ) = 2 * xah_SHimg p b ψ := by
    rw [hS2, hS1, hH, hC]
    rw [show (∑ a ∈ xah_Himg p b, ψ a * (a.val : ℂ)) = xah_SHimg p b ψ by rfl]
    ring
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  calc
    xah_SHimg p b ψ = (2 * xah_SHimg p b ψ) / 2 := by
      field_simp [h2]
    _ = (xah_Sall p ψ + starRingEnd ℂ (xah_Sall p ψ)) / 2 := by rw [hsum]

-- ============================================================
-- 8. (г) ФИНАЛ: X = (b+1)·Re B₁,ψ
-- ============================================================

/-- S_all = p·B₁,ψ. -/
lemma xah_sall_eq_p_mul_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    xah_Sall p ψ = (p : ℂ) * xah_B1 p ψ := by
  unfold xah_Sall xah_B1
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]

/-- conj(B₁,ψ) = (1/p)·conj(S_all). -/
lemma xah_conj_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    starRingEnd ℂ (xah_B1 p ψ) = (p : ℂ)⁻¹ * starRingEnd ℂ (xah_Sall p ψ) := by
  unfold xah_B1 xah_Sall
  rw [map_mul (starRingEnd ℂ), Complex.conj_inv, Complex.conj_natCast]

/-- **(г) ФИНАЛ (k=2, DFT-3)**: для полупериода 1/p (ord_p(b) = (p−1)/2, p ≡ 1 (mod 4))
и характера ψ порядка 4 с ψ(b) = −1 (вне ⟨b⟩ значения чисто мнимые — hψC):

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·Re B₁,ψ,   B₁,ψ = (1/p)·Σ_a ψ(a)·a.

Цепочка: p·X = (b+1)·S_H (xah_convolve_int); S_H = S_H,ψ (xah_SHimg_eq_SH);
S_H,ψ = (S_all + conj S_all)/2 (xah_sall_half); S_all = p·B₁,ψ;
(z + conj z)/2 = Re z (Complex.re_eq_add_conj). -/
theorem xah_main (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψC : ∀ a : ZMod p, a ∉ xah_Himg p b → starRingEnd ℂ (ψ a) = -ψ a) :
    (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (Complex.re (xah_B1 p ψ) : ℂ) := by
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have h1 : (p : ℂ) * (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (xah_SH p b : ℂ) := by
    exact_mod_cast (xah_convolve_int p b hp1 hord)
  have hSH : xah_SHimg p b ψ = (xah_SH p b : ℂ) := xah_SHimg_eq_SH p b hp1 hord ψ hψb
  have hhalf : xah_SHimg p b ψ = (xah_Sall p ψ + starRingEnd ℂ (xah_Sall p ψ)) / 2 :=
    xah_sall_half p b ψ hψb hψC
  have hB : xah_Sall p ψ = (p : ℂ) * xah_B1 p ψ := xah_sall_eq_p_mul_B1 p ψ
  have hcs : starRingEnd ℂ (xah_Sall p ψ) = (p : ℂ) * starRingEnd ℂ (xah_B1 p ψ) := by
    calc
      starRingEnd ℂ (xah_Sall p ψ)
          = (p : ℂ) * ((p : ℂ)⁻¹ * starRingEnd ℂ (xah_Sall p ψ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]
      _ = (p : ℂ) * starRingEnd ℂ (xah_B1 p ψ) := by rw [xah_conj_B1 p ψ]
  have hA : (p : ℂ) * (xah_X p b : ℂ) =
      (p : ℂ) * (((b + 1 : ℕ) : ℂ) *
        ((xah_B1 p ψ + starRingEnd ℂ (xah_B1 p ψ)) / 2)) := by
    calc
      (p : ℂ) * (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (xah_SH p b : ℂ) := h1
      _ = ((b + 1 : ℕ) : ℂ) * xah_SHimg p b ψ := by rw [← hSH]
      _ = ((b + 1 : ℕ) : ℂ) * ((xah_Sall p ψ + starRingEnd ℂ (xah_Sall p ψ)) / 2) := by
            rw [hhalf]
      _ = ((b + 1 : ℕ) : ℂ)
            * (((p : ℂ) * xah_B1 p ψ + (p : ℂ) * starRingEnd ℂ (xah_B1 p ψ)) / 2) := by
            rw [hcs, hB]
      _ = ((b + 1 : ℕ) : ℂ) * ((p : ℂ) *
            ((xah_B1 p ψ + starRingEnd ℂ (xah_B1 p ψ)) / 2)) := by ring
      _ = (p : ℂ) * (((b + 1 : ℕ) : ℂ) *
            ((xah_B1 p ψ + starRingEnd ℂ (xah_B1 p ψ)) / 2)) := by ring
  have hX : (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) *
      ((xah_B1 p ψ + starRingEnd ℂ (xah_B1 p ψ)) / 2) := by
    exact mul_left_cancel₀ hpz hA
  calc
    (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) *
        ((xah_B1 p ψ + starRingEnd ℂ (xah_B1 p ψ)) / 2) := hX
    _ = ((b + 1 : ℕ) : ℂ) * (Complex.re (xah_B1 p ψ) : ℂ) := by
          rw [← Complex.re_eq_add_conj (xah_B1 p ψ)]

-- ============================================================
-- 9. ЧИСЛЕННЫЕ СВИДЕТЕЛИ (норм-проверка определений)
-- ============================================================

/-- Свидетель (p = 13, b = 10): остатки полупериода r_i = 10^i mod 13
(i < T = 6): 1, 10, 9, 12, 3, 4. -/
example : (List.range 6).map (ConvS3Real.r3_r 13 10) = [1, 10, 9, 12, 3, 4] := by
  native_decide

/-- Свидетель: цифры полупериода 1/13 (base 10): d_i = ⌊10·r_i/13⌋: 0, 7, 6, 9, 2, 3. -/
example : (List.range 6).map (ConvS3Real.r3_d 13 10) = [0, 7, 6, 9, 2, 3] := by
  native_decide

/-- Свидетель X(1/13) = Σ_{i<6} (−1)^i·d_i = −11 (B1-расчёт; знак-структура
чередования даёт X = (10+1)·Re B₁,ψ = 11·(−1) = −11). -/
example : xah_X 13 10 = -11 := by
  native_decide

/-- Свидетель S_H(13, 10) = Σ_{i<6} (−1)^i·r_i = −13 (в формуле (б):
p·X = (b+1)·S_H: 13·(−11) = 11·(−13)). -/
example : xah_SH 13 10 = -13 := by
  native_decide

-- ============================================================
-- 10. ЧИСТЫЙ ФИНАЛ: снятие гипотезы hψC (ψ² = χ₂ + ⟨b⟩ = QR)
-- ============================================================
-- (Добавлено 08.09.2026, задача M3 «чистый финал DFT-3 k=2».)
--
-- МАТЕМАТИКА. Пусть p ≡ 1 (mod 4), ord_p(b) = T = (p−1)/2 (half-reptend),
-- H = ⟨b⟩ = {r_i} (подгруппа остатков). Квадратичный характер χ₂ = (·/p):
--   1) b ∈ QR (критерий Эйлера: b^T = b^{(p−1)/2} = 1 — порядок T;
--      формализовано в orbit_legendre: ol_b_isSquare);
--   2) H = QR (ненулевые): H ⊆ QR (степени квадрата — квадраты:
--      ol_subgroup_sq) и QR ⊆ H (подгруппа ⟨b⟩ индекса 2 в (ZMod p)ˣ:
--      ol_powers_of_isSquare); |H| = T = (p−1)/2 (xah_card_Himg).
-- Итог: a ∉ H ⟹ a ≠ 0 и ¬ IsSquare a ⟹ (a/p) = −1 (значение ±1).
--   3) Для ψ с ψ² = χ₂ (гипотеза hψsq, вложение χ₂ в ℂ через
--      quadraticChar (ZMod p) : MulChar (ZMod p) ℤ): вне H
--      (ψ a)² = −1 ∈ ℂ ⟹ ψ a = ±I ⟹ conj(ψ a) = −ψ a  =  hψC.
-- Сборка с xah_main даёт ЧИСТЫЙ финал xah_main_clean (без hψC).
-- Все леммы без sorry (rc=0). Использует готовое из orbit_legendre.lean
-- (ol_b_isSquare, ol_subgroup_sq, ol_powers_of_isSquare, ol_quad_res_iff)
-- и mathlib (legendreSym.eq_one_or_neg_one, MulChar.pow_apply',
-- MulChar.map_nonunit, quadraticChar).
-- ============================================================

set_option linter.unnecessarySimpa false

/-- p % 4 = 1 ⟹ p ≠ 2 (для условий orbit_legendre). -/
lemma xah_p_ne_two {p : ℕ} (hp1 : p % 4 = 1) : p ≠ 2 := by
  intro hp2
  rw [hp2] at hp1
  norm_num at hp1

/-- **(1) b ∈ QR** (критерий Эйлера: ol_b_isSquare из orbit_legendre). -/
lemma xah_b_isSquare (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : IsSquare (b : ZMod p) :=
  OrbitLegendre.ol_b_isSquare p b (xah_p_ne_two hp1) hord

/-- (b/p) = 1: Лежандр-форма квадратичности b (ol_quad_res_iff + xah_b_isSquare). -/
lemma xah_legendre_b_eq_one (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : legendreSym p (b : ℤ) = 1 := by
  have hb0 : (b : ZMod p) ≠ 0 := xah_g_ne_zero p b hp1 hord
  have hb0z : (((b : ℤ) : ZMod p)) ≠ 0 := by simpa using hb0
  exact (OrbitLegendre.ol_quad_res_iff p hb0z).mpr
    (by simpa [Int.cast_natCast] using (xah_b_isSquare p b hp1 hord))

/-- **(2) H ⊆ QR**: a ∈ H = {r_i} ⟹ IsSquare a (a = r_i = b^i — степень квадрата b:
ol_subgroup_sq). -/
lemma xah_mem_Himg_isSquare (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {a : ZMod p} :
    a ∈ xah_Himg p b → IsSquare a := by
  intro ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, hfi⟩
  have hsq : IsSquare ((b : ZMod p) ^ i) :=
    OrbitLegendre.ol_subgroup_sq p b (xah_p_ne_two hp1) hord i
  rw [← hfi, xah_r_class p b i]
  exact hsq

/-- **(2) QR ⊆ H**: IsSquare a, a ≠ 0 ⟹ a ∈ H = {r_i} (индекс ⟨b⟩ = 2 в (ZMod p)ˣ:
ol_powers_of_isSquare). -/
lemma xah_mem_Himg_of_isSquare (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {a : ZMod p} (ha0 : a ≠ 0) :
    IsSquare a → a ∈ xah_Himg p b := by
  classical
  intro hsq
  rcases OrbitLegendre.ol_powers_of_isSquare p b (xah_p_ne_two hp1) hord hsq ha0
    with ⟨t, ht, hbt⟩
  unfold xah_Himg
  refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ?_, ?_⟩
  · simpa [xah_T] using ht
  · calc
      ((ConvS3Real.r3_r p b t : ℕ) : ZMod p) = (b : ZMod p) ^ t := xah_r_class p b t
      _ = a := hbt

/-- **(3) H = QR** (для ненулевых a): a ∈ H = {r_i} ⟺ a ≠ 0 ∧ IsSquare a. -/
lemma xah_mem_Himg_iff_isSquare (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) (a : ZMod p) :
    a ∈ xah_Himg p b ↔ (a ≠ 0 ∧ IsSquare a) := by
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, hfi⟩
    have hrne : ConvS3Real.r3_r p b i ≠ 0 := xah_r_ne_zero p b hp1 hord (Finset.mem_range.mp hi)
    constructor
    · intro ha0
      apply hrne
      have hcl : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (0 : ZMod p) := by
        rw [hfi]
        simpa [ha0]
      have hmod : ConvS3Real.r3_r p b i ≡ 0 [MOD p] := by
        exact (ZMod.natCast_eq_natCast_iff (ConvS3Real.r3_r p b i) 0 p).mp
          (by simpa using hcl)
      exact Nat.ModEq.eq_of_lt_of_lt hmod
        (ConvS3Real.r3_r_lt p b i (Fact.out : p.Prime).pos)
        (Fact.out : p.Prime).pos
    · exact xah_mem_Himg_isSquare p b hp1 hord ha
  · rintro ⟨ha0, hsq⟩
    exact xah_mem_Himg_of_isSquare p b hp1 hord ha0 hsq

/-- |H| = T: кардинальность подгруппы остатков равна длине полупериода
(инъективность i ↦ r_i на range T, xah_cast_injOn). -/
lemma xah_card_Himg (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (xah_Himg p b).card = xah_T p := by
  classical
  unfold xah_Himg
  rw [Finset.card_image_of_injOn (xah_cast_injOn p b hp1 hord)]
  exact Finset.card_range (xah_T p)

/-- |H| = (p−1)/2: кардинальность через определение T. -/
lemma xah_card_Himg_half (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (xah_Himg p b).card = (p - 1) / 2 := by
  simpa [xah_T] using xah_card_Himg p b hp1 hord

/-- 0 ∉ H: ноль не лежит в подгруппе остатков (все r_i ≠ 0). -/
lemma xah_zero_not_mem_Himg (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) : (0 : ZMod p) ∉ xah_Himg p b := by
  intro h
  rcases Finset.mem_image.mp h with ⟨i, hi, hfi⟩
  have hrne : ConvS3Real.r3_r p b i ≠ 0 := xah_r_ne_zero p b hp1 hord (Finset.mem_range.mp hi)
  apply hrne
  have hmod : ConvS3Real.r3_r p b i ≡ 0 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (ConvS3Real.r3_r p b i) 0 p).mp (by simpa using hfi)
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (ConvS3Real.r3_r_lt p b i (Fact.out : p.Prime).pos)
    (Fact.out : p.Prime).pos

/-- Связка: (quadraticChar (ZMod p) a : ℤ) = (a.val / p) — символ Лежандра
от натурального подъёма a.val. -/
lemma xah_quadChar_eq_legendre (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    (quadraticChar (ZMod p) a : ℤ) = legendreSym p ((a.val : ℕ) : ℤ) := by
  unfold legendreSym
  rw [show ((((a.val : ℕ) : ℤ) : ZMod p)) = a by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]]

/-- Не-вычет даёт значение −1: ¬IsSquare a, a ≠ 0 ⟹ (a.val / p) = −1
(значение символа ±1: legendreSym.eq_one_or_neg_one; = 1 исключено:
legendreSym.eq_one_iff ⟺ IsSquare). -/
lemma xah_legendre_neg_one_of_not_sq (p : ℕ) [Fact p.Prime] {a : ZMod p}
    (ha0 : a ≠ 0) (hnsq : ¬ IsSquare a) : legendreSym p ((a.val : ℕ) : ℤ) = -1 := by
  have hznz : (((a.val : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using ha0
  rcases legendreSym.eq_one_or_neg_one (p := p) (a := ((a.val : ℕ) : ℤ)) hznz with h1 | hneg1
  · exfalso
    apply hnsq
    have hsqv : IsSquare ((((a.val : ℕ) : ℤ) : ZMod p)) :=
      (legendreSym.eq_one_iff (p := p) (a := ((a.val : ℕ) : ℤ)) hznz).mp h1
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hsqv
  · exact hneg1

/-- **(4) conj-лемма**: z² = −1 в ℂ ⟹ conj z = −z
(z = ±I: (z−I)(z+I) = z² − I² = 0, I² = −1). -/
lemma xah_conj_eq_neg_of_sq_neg_one {z : ℂ} (hz : z ^ 2 = -1) :
    starRingEnd ℂ z = -z := by
  have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
    calc
      (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - Complex.I * Complex.I := by rw [hz, pow_two]
      _ = 0 := by rw [Complex.I_mul_I]; norm_num
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hzI : z = Complex.I := sub_eq_zero.mp h1
    rw [hzI]
    norm_num
  · have hzI : z = -Complex.I := eq_neg_of_add_eq_zero_left h2
    rw [hzI]
    norm_num

/-- **(4) hψC-вывод**: a ∉ H = QR ⟹ conj(ψ a) = −ψ a из ψ² = χ₂.
Цепочка: a ∉ H (и a ≠ 0 автоматически вне H) ⟹ ¬IsSquare a (H = QR,
xah_mem_Himg_of_isSquare) ⟹ (a/p) = −1 (xah_legendre_neg_one_of_not_sq)
⟹ (ψ a)² = χ₂(a) = −1 (hψsq, MulChar.pow_apply', xah_quadChar_eq_legendre)
⟹ conj(ψ a) = −ψ a (xah_conj_eq_neg_of_sq_neg_one); случай a = 0: ψ 0 = 0
(MulChar.map_nonunit). -/
lemma xah_psi_conj_neg_of_sq (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (ψ : MulChar (ZMod p) ℂ)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    ∀ a : ZMod p, a ∉ xah_Himg p b → starRingEnd ℂ (ψ a) = -ψ a := by
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    rw [MulChar.map_nonunit ψ (by simp : ¬ IsUnit (0 : ZMod p))]
    norm_num
  · have hnsq : ¬ IsSquare a := by
      intro hsq
      exact ha (xah_mem_Himg_of_isSquare p b hp1 hord ha0 hsq)
    have hleg : legendreSym p ((a.val : ℕ) : ℤ) = -1 :=
      xah_legendre_neg_one_of_not_sq p ha0 hnsq
    have hz2 : (ψ a) ^ 2 = -1 := by
      calc
        (ψ a) ^ 2 = (ψ ^ 2) a := (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) a).symm
        _ = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := hψsq a
        _ = ((legendreSym p ((a.val : ℕ) : ℤ) : ℤ) : ℂ) := by rw [xah_quadChar_eq_legendre p a]
        _ = (-1 : ℂ) := by rw [hleg]; norm_num
    exact xah_conj_eq_neg_of_sq_neg_one hz2

/-- **(5) ЧИСТЫЙ ФИНАЛ (k=2, DFT-3)**: гипотеза hψC снята — вместо неё
ψ² = χ₂ (квадратичный характер, вложение в ℂ через quadraticChar):

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·Re B₁,ψ.

Сборка: xah_psi_conj_neg_of_sq (hψC-вывод из hψsq и H = QR) + xah_main. -/
theorem xah_main_clean (p b : ℕ) [Fact p.Prime] (hp1 : p % 4 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψsq : ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    (xah_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (Complex.re (xah_B1 p ψ) : ℂ) := by
  exact xah_main p b hp1 hord ψ hψb (xah_psi_conj_neg_of_sq p b hp1 hord ψ hψsq)

end XAltHalf

-- ============================================================
-- 11. БЕЗУСЛОВНЫЙ ФИНАЛ k=2: СУЩЕСТВОВАНИЕ ψ₄  (сняты hψb/hψsq)
-- ============================================================
-- (Добавлено 08.09.2026, задача M3 «существование ψ₄ и безусловный финал k=2».)
--
-- МАТЕМАТИКА. p ≡ 5 (mod 8) (простое), half-reptend: orderOf (b : ZMod p) =
-- T = (p−1)/2, T = 2·((p−1)/4) чётно, (p−1)/4 нечётно. Шаги:
--   (1) Существование характера ψ порядка 4: 4 ∣ p−1 (p ≡ 1 mod 4), и
--       ζ₄ = exp(2πI/4) примитивный: MulChar.exists_mulChar_orderOf
--       (xah11_exists_order4). Для ЛЮБОГО такого ψ (orderOf ψ = 4):
--   (2) (ψg)² = −1 для генератора g группы (ZMod p)ˣ: ψ⁴ = 1 и ψ² ≠ 1
--       (порядок 4), характеры равны, если равны на генераторе
--       (MulChar.eq_iff) ⟹ (ψg)⁴ = 1, (ψg)² ≠ 1 ⟹ (ψg)² = −1.
--       Порядок генератора: orderOf g = p−1 (orderOf_eq_card_of_forall_mem_zpowers),
--       ⟹ g^{(p−1)/2} = −1 (единственный элемент порядка 2) ⟹ по Эйлеру
--       q(g) = (quadraticChar (ZMod p) g) = −1 ⟹ ψ² = q (на генераторе;
--       MulChar.eq_iff):  xah11_psi_sq_quadratic.
--   (3) ψ(−1) = −1: −1 = g^{(p−1)/2} = (g^{(p−1)/2}), (p−1)/2 = 2·((p−1)/4),
--       (p−1)/4 нечётно: (ψg)^{(p−1)/2} = ((ψg)²)^{(p−1)/4} = (−1)^{нечёт} = −1
--       (xah11_psi_neg_one).
--   (4) −1 = b^{T/2} = b^{(p−1)/4} (порядок b = T: y² = b^T = 1, y ≠ 1
--       из orderOf):  xah11_b_pow_quarter.
--   (5) ψ(b) = −1: ψ(b)² = (ψ²)(b) = q(b) = 1 (b — квадрат: xah_b_isSquare,
--       quadraticChar_sq_one'); ψ(b)^{(p−1)/4} = ψ(b^{(p−1)/4}) = ψ(−1) = −1;
--       ψ(b) = ±1 ⟹ ψ(b) = −1  (xah11_psi_b_neg_one).
--   (6) ИТОГ xah_exists_formula: ∃ ψ (порядка 4), X = (b+1)·Re B₁,ψ —
--       подстановка в xah_main_clean (секция 10): все гипотезы о ψ сняты.
-- 0 sorry/axiom/admit. Только полные имена.
-- ============================================================

namespace XAltHalf

set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

-- ---------- 11.1 арифметика: p ≡ 5 (mod 8) ----------

/-- p % 8 = 5 ⟹ p % 4 = 1. -/
lemma xah11_p_mod4 (p : ℕ) (hp8 : p % 8 = 5) : p % 4 = 1 := by omega

/-- p % 8 = 5 ⟹ 5 ≤ p. -/
lemma xah11_p_five_le (p : ℕ) (hp8 : p % 8 = 5) : 5 ≤ p := by omega

/-- (p−1)/2 = 2·(p−1)/4: T чётно (p ≡ 1 mod 4). -/
lemma xah11_half_two_quarter (p : ℕ) (hp8 : p % 8 = 5) :
    (p - 1) / 2 = 2 * ((p - 1) / 4) := by omega

/-- ((p−1)/2)·2 = p−1. -/
lemma xah11_half_two_pred (p : ℕ) (hp8 : p % 8 = 5) : (p - 1) / 2 * 2 = p - 1 := by omega

/-- (p−1)/4 = 2·((p−1)/8)+1: (p−1)/4 нечётно (p ≡ 5 mod 8). -/
lemma xah11_quarter_odd (p : ℕ) (hp8 : p % 8 = 5) :
    (p - 1) / 4 = 2 * ((p - 1) / 8) + 1 := by omega

/-- (p−1)/2 < p−1. -/
lemma xah11_half_lt_pred (p : ℕ) (hp8 : p % 8 = 5) : (p - 1) / 2 < p - 1 := by omega

/-- 0 < (p−1)/4. -/
lemma xah11_quarter_pos (p : ℕ) (hp8 : p % 8 = 5) : 0 < (p - 1) / 4 := by omega

/-- 0 < (p−1)/2. -/
lemma xah11_half_pos (p : ℕ) (hp8 : p % 8 = 5) : 0 < (p - 1) / 2 := by omega

/-- p/2 = (p−1)/2 (p нечётно). -/
lemma xah11_p_div_two (p : ℕ) (hp8 : p % 8 = 5) : p / 2 = (p - 1) / 2 := by omega

/-- p ≠ 2. -/
lemma xah11_p_ne_two (p : ℕ) (hp8 : p % 8 = 5) : p ≠ 2 := by omega

/-- 4 ∣ p−1 (p ≡ 1 mod 4). -/
lemma xah11_four_dvd_pred (p : ℕ) (hp8 : p % 8 = 5) : 4 ∣ p - 1 := by
  refine ⟨p / 4, ?_⟩
  omega

-- ---------- 11.2 генератор группы единиц (ZMod p)ˣ ----------

/-- Порядок генератора g (в группе единиц) равен p−1. -/
lemma xah11_gen_order (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units p

/-- Порядок (g : ZMod p) в моноиде поля равен p−1. -/
lemma xah11_gen_order_monoid (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf (g : ZMod p) = p - 1 := by
  rw [orderOf_units]
  exact xah11_gen_order p hg

/-- g^{p−1} = 1 (порядок p−1). -/
lemma xah11_gen_pow_pred (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : (g : ZMod p) ^ (p - 1) = 1 := by
  simpa [xah11_gen_order_monoid p hg] using (pow_orderOf_eq_one (x := (g : ZMod p)))

/-- y² = 1, y ≠ 1 ⟹ y = −1 в ZMod p (p простое). -/
lemma xah11_zmod_eq_neg_one_of_sq_one_ne_one (p : ℕ) [Fact p.Prime] {y : ZMod p}
    (hy2 : y ^ 2 = 1) (hyne : y ≠ 1) : y = -1 := by
  rcases sq_eq_one_iff.mp hy2 with h1 | hneg1
  · exact False.elim (hyne h1)
  · exact hneg1

/-- (g : ZMod p)^{(p−1)/2} = −1: единственный элемент порядка 2 в поле — −1. -/
lemma xah11_gen_pow_half (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
  let y : ZMod p := (g : ZMod p) ^ ((p - 1) / 2)
  have hy2 : y ^ 2 = 1 := by
    calc
      y ^ 2 = (g : ZMod p) ^ (((p - 1) / 2) * 2) := by
        simp [y, pow_mul]
      _ = (g : ZMod p) ^ (p - 1) := by rw [xah11_half_two_pred p hp8]
      _ = 1 := xah11_gen_pow_pred p hg
  have hyne : y ≠ 1 := by
    intro h1
    have hd : orderOf (g : ZMod p) ∣ (p - 1) / 2 := by
      exact (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr (by simpa [y] using h1)
    rw [xah11_gen_order_monoid p hg] at hd
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd (xah11_half_pos p hp8) hd
    have hlt : (p - 1) / 2 < p - 1 := xah11_half_lt_pred p hp8
    omega
  exact xah11_zmod_eq_neg_one_of_sq_one_ne_one p hy2 hyne

-- ---------- 11.3 half-reptend b: b^{T/2} = −1, q(b) = 1 ----------

/-- b^{(p−1)/4} = −1 (b^{T/2} = −1, T/2 = (p−1)/4). -/
lemma xah11_b_pow_quarter (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    (b : ZMod p) ^ ((p - 1) / 4) = -1 := by
  let y : ZMod p := (b : ZMod p) ^ ((p - 1) / 4)
  have hy2 : y ^ 2 = 1 := by
    calc
      y ^ 2 = (b : ZMod p) ^ (((p - 1) / 4) * 2) := by
        simp [y, pow_mul]
      _ = (b : ZMod p) ^ ((p - 1) / 2) := by
        congr 1
        rw [mul_comm]
        exact (xah11_half_two_quarter p hp8).symm
      _ = 1 := by
        simpa [xah_T] using (xah_pow_order p b hord)
  have hyne : y ≠ 1 := by
    intro h1
    have hd : orderOf (b : ZMod p) ∣ (p - 1) / 4 := by
      exact (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr (by simpa [y] using h1)
    rw [hord] at hd
    have hle : (p - 1) / 2 ≤ (p - 1) / 4 := Nat.le_of_dvd (xah11_quarter_pos p hp8) hd
    omega
  exact xah11_zmod_eq_neg_one_of_sq_one_ne_one p hy2 hyne

/-- q(b) = 1: b — квадратичный вычет (xah_b_isSquare + quadraticChar_sq_one'). -/
lemma xah11_b_qc_one (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    quadraticChar (ZMod p) (b : ZMod p) = 1 := by
  have hp1 : p % 4 = 1 := xah11_p_mod4 p hp8
  rcases (xah_b_isSquare p b hp1 hord) with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz] at hc
    simp at hc
    exact (xah_g_ne_zero p b hp1 hord) hc
  calc
    quadraticChar (ZMod p) (b : ZMod p) = quadraticChar (ZMod p) (c ^ 2) := by
      rw [hc, sq]
    _ = 1 := quadraticChar_sq_one' hc0

-- ---------- 11.4 порядок-4 характер ψ: значения на генераторе ----------

/-- orderOf ψ = 4 ⟹ ψ⁴ = 1. -/
lemma xah11_order4_pow4 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) (hord4 : orderOf ψ = 4) :
    ψ ^ 4 = 1 := by
  simpa [hord4] using (pow_orderOf_eq_one (x := ψ))

/-- orderOf ψ = 4 ⟹ ψ² ≠ 1. -/
lemma xah11_order4_sq_ne_one (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hord4 : orderOf ψ = 4) : ψ ^ 2 ≠ 1 := by
  intro hsq
  have hd : orderOf ψ ∣ 2 := (orderOf_dvd_iff_pow_eq_one (x := ψ)).mpr hsq
  rw [hord4] at hd
  norm_num at hd

/-- (ψg)⁴ = 1 (ψ⁴ = 1 поточечно). -/
lemma xah11_eval_gen_pow4 (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (ψ : MulChar (ZMod p) ℂ)
    (hord4 : orderOf ψ = 4) : (ψ (g : ZMod p)) ^ 4 = 1 := by
  calc
    (ψ (g : ZMod p)) ^ 4 = (ψ ^ 4) (g : ZMod p) :=
      (MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0) (g : ZMod p)).symm
    _ = 1 := by rw [xah11_order4_pow4 p ψ hord4]; simp

/-- (ψg)² ≠ 1 (характеры равны, если равны на генераторе — MulChar.eq_iff). -/
lemma xah11_eval_gen_sq_ne_one (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hord4 : orderOf ψ = 4) : (ψ (g : ZMod p)) ^ 2 ≠ 1 := by
  intro h1
  have hg1 : (ψ ^ 2) (g : ZMod p) = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by
    calc
      (ψ ^ 2) (g : ZMod p) = (ψ (g : ZMod p)) ^ 2 :=
        MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (g : ZMod p)
      _ = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by rw [h1]; simp
  exact (xah11_order4_sq_ne_one p ψ hord4)
    ((MulChar.eq_iff (R := ZMod p) (R' := ℂ) hg (ψ ^ 2) (1 : MulChar (ZMod p) ℂ)).mpr hg1)

/-- (ψg)² = −1: значение порядка-4 характера на генераторе. -/
lemma xah11_eval_gen_sq_neg (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hord4 : orderOf ψ = 4) : (ψ (g : ZMod p)) ^ 2 = -1 := by
  have hz4 : (ψ (g : ZMod p)) ^ 4 = 1 := xah11_eval_gen_pow4 p g ψ hord4
  have hzz : ((ψ (g : ZMod p)) ^ 2) ^ 2 = 1 := by
    calc
      ((ψ (g : ZMod p)) ^ 2) ^ 2 = (ψ (g : ZMod p)) ^ (2 * 2) := by rw [pow_mul]
      _ = (ψ (g : ZMod p)) ^ 4 := by norm_num
      _ = 1 := hz4
  rcases sq_eq_one_iff.mp hzz with h1 | hneg1
  · exfalso
    exact (xah11_eval_gen_sq_ne_one p hg ψ hord4) h1
  · exact hneg1

/-- q(g) = −1: генератор — невычет (Эйлер: q(g) ≡ g^{(p−1)/2} = −1, значение ±1). -/
lemma xah11_gen_qc_neg (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    quadraticChar (ZMod p) (g : ZMod p) = -1 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n p]
    exact xah11_p_ne_two p hp8
  have heul := quadraticChar_eq_pow_of_char_ne_two' (F := ZMod p) hrc (g : ZMod p)
  have hghalf := xah11_gen_pow_half p hp8 hg
  have hcast : (((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ZMod p)) = -1 := by
    calc
      (((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ZMod p))
          = (g : ZMod p) ^ (Fintype.card (ZMod p) / 2) := heul
      _ = (g : ZMod p) ^ ((p - 1) / 2) := by
        congr 1
        rw [ZMod.card, xah11_p_div_two p hp8]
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
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    have hp5 : 5 ≤ p := xah11_p_five_le p hp8
    omega
  · exact hneg1

-- ---------- 11.5 свойства порядка-4 характера: ψ² = χ₂, ψ(−1) = −1, ψ(b) = −1 ----------

/-- ψ² = χ₂ (квадратичный характер, вложенный в ℂ): на генераторе оба значения
равны −1, затем MulChar.eq_iff. -/
lemma xah11_psi_sq_quadratic (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ}
    (hord4 : orderOf ψ = 4) :
    ∀ a : ZMod p, (ψ ^ 2) a = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hgq : quadraticChar (ZMod p) (g : ZMod p) = -1 := xah11_gen_qc_neg p hp8 hg
  have hgsq : (ψ (g : ZMod p)) ^ 2 = -1 := xah11_eval_gen_sq_neg p hg ψ hord4
  have hgmain : (ψ ^ 2) (g : ZMod p) = ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) := by
    calc
      (ψ ^ 2) (g : ZMod p) = (ψ (g : ZMod p)) ^ 2 :=
        MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (g : ZMod p)
      _ = -1 := hgsq
      _ = ((quadraticChar (ZMod p) (g : ZMod p) : ℤ) : ℂ) := by rw [hgq]; norm_num
  have hce : ψ ^ 2 = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := by
    exact (MulChar.eq_iff (R := ZMod p) (R' := ℂ) hg (ψ ^ 2)
      ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))).mpr (by
        simpa using hgmain)
  intro a
  rw [hce]
  rfl

/-- ψ(−1) = −1 (порядок 4: −1 = g^{(p−1)/2}, (p−1)/4 нечётно). -/
lemma xah11_psi_neg_one (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ}
    (hord4 : orderOf ψ = 4) : ψ (-1 : ZMod p) = -1 := by
  letI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hghalf := xah11_gen_pow_half p hp8 hg
  have hgsq := xah11_eval_gen_sq_neg p hg ψ hord4
  calc
    ψ (-1 : ZMod p) = ψ ((g : ZMod p) ^ ((p - 1) / 2)) := by
      rw [← hghalf]
    _ = (ψ (g : ZMod p)) ^ ((p - 1) / 2) := map_pow ψ (g : ZMod p) ((p - 1) / 2)
    _ = -1 := by
      rw [xah11_half_two_quarter p hp8, pow_mul]
      rw [hgsq]
      rw [xah11_quarter_odd p hp8, pow_succ, pow_mul]
      norm_num

/-- ψ(b) = −1 (порядок 4: ψ(b)² = q(b) = 1, ψ(b)^{(p−1)/4} = ψ(−1) = −1). -/
lemma xah11_psi_b_neg_one (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {ψ : MulChar (ZMod p) ℂ}
    (hord4 : orderOf ψ = 4) : ψ (b : ZMod p) = -1 := by
  have hsqb : (ψ (b : ZMod p)) ^ 2 = 1 := by
    calc
      (ψ (b : ZMod p)) ^ 2 = (ψ ^ 2) (b : ZMod p) :=
        (MulChar.pow_apply' ψ (by norm_num : (2 : ℕ) ≠ 0) (b : ZMod p)).symm
      _ = ((quadraticChar (ZMod p) (b : ZMod p) : ℤ) : ℂ) :=
        xah11_psi_sq_quadratic p hp8 hord4 (b : ZMod p)
      _ = 1 := by rw [xah11_b_qc_one p b hp8 hord]; norm_num
  have hT : (ψ (b : ZMod p)) ^ ((p - 1) / 4) = -1 := by
    calc
      (ψ (b : ZMod p)) ^ ((p - 1) / 4) = ψ ((b : ZMod p) ^ ((p - 1) / 4)) := by
        rw [map_pow]
      _ = ψ (-1 : ZMod p) := by rw [xah11_b_pow_quarter p b hp8 hord]
      _ = -1 := xah11_psi_neg_one p hp8 hord4
  rcases sq_eq_one_iff.mp hsqb with h1 | hneg1
  · exfalso
    have : (1 : ℂ) = -1 := by
      simpa [h1] using hT
    norm_num at this
  · exact hneg1

-- ---------- 11.6 существование ψ порядка 4 и БЕЗУСЛОВНЫЙ ФИНАЛ ----------

/-- 4 ∣ Fintype.card (ZMod p) − 1 (для exists_mulChar_orderOf). -/
lemma xah11_four_dvd_pred_card (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    4 ∣ Fintype.card (ZMod p) - 1 := by
  simpa [ZMod.card] using xah11_four_dvd_pred p hp8

/-- **(1) Существование ψ порядка 4**: 4 ∣ p−1 (p ≡ 5 mod 8 ⟹ p ≡ 1 mod 4),
ζ₄ = exp(2πI/4) — примитивный корень: MulChar.exists_mulChar_orderOf. -/
theorem xah11_exists_order4 (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ∃ ψ : MulChar (ZMod p) ℂ, orderOf ψ = 4 := by
  simpa using (MulChar.exists_mulChar_orderOf (F := ZMod p) (R := ℂ) (n := 4)
    (xah11_four_dvd_pred_card p hp8) (Complex.isPrimitiveRoot_exp 4 (by norm_num : (4 : ℕ) ≠ 0)))

/-- **(6) БЕЗУСЛОВНЫЙ ФИНАЛ (k=2, DFT-3)**: для half-reptend p ≡ 5 (mod 8)
(ord_p(b) = (p−1)/2) существует характер ψ (порядка 4; автоматически ψ(b) = −1,
ψ² = χ₂) с

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·Re B₁,ψ,   B₁,ψ = (1/p)·Σ_a ψ(a)·a.

Сборка: xah11_exists_order4 + xah11_psi_b_neg_one (ψ(b) = −1) +
xah11_psi_sq_quadratic (ψ² = χ₂) + xah_main_clean (секция 10).
Все гипотезы о ψ (hψb, hψsq) сняты. -/
theorem xah_exists_formula (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      (xah_X p b : ℂ) =
        ((b + 1 : ℕ) : ℂ) * (Complex.re (xah_B1 p ψ) : ℂ) := by
  have hp1 : p % 4 = 1 := xah11_p_mod4 p hp8
  rcases xah11_exists_order4 p hp8 with ⟨ψ, hord4⟩
  refine ⟨ψ, ?_⟩
  exact xah_main_clean p b hp1 hord ψ (xah11_psi_b_neg_one p b hp8 hord hord4)
    (xah11_psi_sq_quadratic p hp8 hord4)

/-- Числовой свидетель (p = 13, b = 10): X = −11 = (10+1)·Re B₁,ψ для ψ
порядка 4 (13 % 8 = 5; 13.Prime; orderOf (10 : ZMod 13) = 6 — гипотезы свидетеля,
norm_num-проверяемые). -/
example (h13 : Fact (Nat.Prime 13)) (hord : orderOf (10 : ZMod 13) = 6) :
    ∃ ψ : MulChar (ZMod 13) ℂ,
      (xah_X 13 10 : ℂ) =
        ((10 + 1 : ℕ) : ℂ) * (Complex.re (xah_B1 13 ψ) : ℂ) := by
  exact xah_exists_formula 13 10 (by norm_num : 13 % 8 = 5) hord

end XAltHalf

/-! ===== СЕКЦИЯ M1 (xh_, x_alt_half_pre-путь; объединено при merge 08.09) ===== -/
/-!
# x_alt_half.lean — ТЕОРЕМА (k=2, half-reptend): X = (b+1)·Re B₁,ψ₄

Контекст: p ≡ 5 (mod 8) простое, b — основание периода 1/p длины
T = ord_p(b) = (p−1)/2 («half-reptend»), ψ₄ — характер порядка 4 по модулю p
со значением ψ₄(b) = −1. Периодические цифры d_i = ⌊b·r_i/p⌋ (r_i = b^i mod p,
i < T) и знакопеременная сумма
    X = Σ_{i<T} d_i·(−1)^i = Σ_{i<T} d_i·ψ₄(r_i)   (ψ₄(b) = −1)
связаны с обобщённым числом Бернулли B₁,ψ₄ = (1/p)·Σ_{r=1}^{p−1} ψ₄(r)·r:
    X = (b+1)·Re B₁,ψ₄ .
Численная проверка (witness_half.lean): p = 13,157,197,293,373,557, b = 10:
X = −11,−11,11,−33,−33,11; Re B₁,ψ₄ = X/11 = −1,−1,1,−3,−3,1. ✓

Что здесь формализовано (АБСТРАКТНЫЙ ψ : ℕ → ℂ с аксиомами-гипотезами,
как в x_alt_half_pre.lean; конкретный ψ₄ строится отдельно — шаг B2-конкретики):
  • xh_X_eq_orbit_sum (ШАГ 2):  X = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋  — переиндексация
    суммы по орбите ⟨b⟩ = {b^i mod p : i < T} (инъективность i ↦ r_i из
    orderOf b = T; цифра d_i = (b·r_i)/p — по определению r3_d);
  • xh_convolve_split + xh_rehat_convolve_eq_orbit (ШАГ 3): сумма по орбите =
    Re-проекция свёртки C = Σ_{r∈Icc 1 (p−1)} ψ(r)·⌊b·r/p⌋. Для этого нужны
    «QR-аксиомы» (здесь ⟨b⟩ = QR полупериода):
      hOrb : ψ(r) = ±1 на орбите   (значения характера вещественны на QR),
      hNRe : Re ψ(r) = 0 вне орбиты (значения ±i на не-вычетах 4-й степени);
  • xh_main (ФИНАЛ):  X = (b+1)·Re B₁,ψ₄  — комбинация с b2a_half_bern
    (из x_alt_half_pre: C = B₁,ψ·(b+1) при ψ(b) = −1).
САМОДОСТАТОЧНОСТЬ: import Mathlib + x_alt_half_pre (XAltHalfPre.b2a_*) +
conv_s3_real (ConvS3Real.r3_r/r3_d/r3_r_pos/r3_r_lt/r3_zmod_mod_natCast);
namespace XAltHalf, префикс xh_. БЕЗ sorry.
-/

noncomputable section

open scoped BigOperators

namespace XAltHalf

-- ============================================================
-- §0. Re-проекция (аддитивный гомоморфизм ℂ → ℂ)
-- ============================================================

/-- Rê z := ↑(Complex.re z) — Re-проекция как аддитивный гомоморфизм ℂ → ℂ
(нужна, чтобы «спроецировать» сумму свёртки на вещественную ось). -/
noncomputable def xh_rehat : ℂ →+ ℂ where
  toFun := fun z : ℂ => (Complex.re z : ℂ)
  map_zero' := by
    change ((Complex.re (0 : ℂ) : ℝ) : ℂ) = 0
    simp
  map_add' := by
    intro z w
    change ((Complex.re (z + w) : ℝ) : ℂ) = ((Complex.re z : ℝ) : ℂ) + ((Complex.re w : ℝ) : ℂ)
    rw [Complex.add_re]
    rw [← Complex.ofReal_add]

/-- (n : ℕ) кастуется в ℂ как вещественное число. -/
lemma xh_natCast_real (n : ℕ) : ∃ a : ℝ, ((n : ℕ) : ℂ) = (a : ℂ) :=
  ⟨(n : ℝ), (Complex.ofReal_natCast n).symm⟩

/-- Вещественное z: Rê z = z. -/
lemma xh_rehat_eq_self_real {z : ℂ} (hz : ∃ a : ℝ, z = (a : ℂ)) : xh_rehat z = z := by
  rcases hz with ⟨a, rfl⟩
  change ((Complex.re (a : ℂ) : ℝ) : ℂ) = (a : ℂ)
  exact congrArg (fun r : ℝ => (r : ℂ)) (Complex.ofReal_re a)

/-- Вещественное z: Rê(−z) = −z. -/
lemma xh_rehat_neg_real {z : ℂ} (hz : ∃ a : ℝ, z = (a : ℂ)) : xh_rehat (-z) = -z := by
  rcases hz with ⟨a, rfl⟩
  rw [← Complex.ofReal_neg]
  exact xh_rehat_eq_self_real ⟨-a, rfl⟩

/-- Rê(n) = n для натуральных n (вещественные). -/
lemma xh_rehat_natCast (n : ℕ) : xh_rehat ((n : ℕ) : ℂ) = (n : ℂ) := by
  exact xh_rehat_eq_self_real (xh_natCast_real n)

/-- Rê(w·n) = w·n для w ∈ {±1} (значения характера на орбите) и n : ℕ. -/
lemma xh_rehat_two_valued (w : ℂ) (hw : w = 1 ∨ w = -1) (n : ℕ) :
    xh_rehat (w * ((n : ℕ) : ℂ)) = w * ((n : ℕ) : ℂ) := by
  rcases hw with h1 | hneg1
  · rw [h1, one_mul]
    exact xh_rehat_natCast n
  · rw [hneg1]
    calc
      xh_rehat ((-1 : ℂ) * ((n : ℕ) : ℂ)) = xh_rehat (-((n : ℕ) : ℂ)) := by
        congr 1
        ring
      _ = -((n : ℕ) : ℂ) := xh_rehat_neg_real (xh_natCast_real n)
      _ = (-1 : ℂ) * ((n : ℕ) : ℂ) := by ring

/-- Rê(w·n) = 0 если Re w = 0 (термы вне орбиты). -/
lemma xh_rehat_mul_ofNat_zero (w : ℂ) (hwre : Complex.re w = 0) (n : ℕ) :
    xh_rehat (w * ((n : ℕ) : ℂ)) = 0 := by
  have hn : ((n : ℕ) : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
  rw [hn]
  change ((Complex.re (w * ((n : ℝ) : ℂ)) : ℝ) : ℂ) = 0
  rw [Complex.re_mul_ofReal]
  rw [hwre]
  norm_num

/-- Rê(B·t) = ↑(Re B)·t для вещественного скаляра t (закон re(z·s) = re z·s). -/
lemma xh_rehat_mul_real (B : ℂ) (t : ℝ) :
    xh_rehat (B * (t : ℂ)) = (Complex.re B : ℂ) * (t : ℂ) := by
  change ((Complex.re (B * (t : ℂ)) : ℝ) : ℂ) = (Complex.re B : ℂ) * (t : ℂ)
  rw [Complex.re_mul_ofReal]
  rw [Complex.ofReal_mul]

/-- (b:ℂ)+1 — вещественный скаляр: (b:ℂ)+1 = ↑((b:ℝ)+1). -/
lemma xh_b_add_one_ofReal (b : ℕ) : ((b : ℂ) + 1) = (((b : ℝ) + 1 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast]
  rw [← Complex.ofReal_one]
  exact (Complex.ofReal_add (b : ℝ) 1).symm

/-- Rê(B·((b:ℂ)+1)) = ((b:ℂ)+1)·↑(Re B) — вынос вещественного (b+1) из Re. -/
lemma xh_rehat_bern_mul_b_add_one (B : ℂ) (b : ℕ) :
    xh_rehat (B * ((b : ℂ) + 1)) = ((b : ℂ) + 1) * (Complex.re B : ℂ) := by
  have hcast : ((b : ℂ) + 1) = (((b : ℝ) + 1 : ℝ) : ℂ) := xh_b_add_one_ofReal b
  rw [hcast]
  rw [xh_rehat_mul_real B ((b : ℝ) + 1)]
  rw [← hcast]
  rw [mul_comm]

-- ============================================================
-- §1. Орбита полупериода: ⟨b⟩ = {b^i mod p : i < T}, T = (p−1)/2
-- ============================================================

/-- Орбита b по mod p размера (p−1)/2 (в случае half-reptend это в точности
QR-подгруппа): O_b = {r3_r p b i : i < (p−1)/2}. -/
def xh_orbit (p b : ℕ) : Finset ℕ :=
  (Finset.range ((p - 1) / 2)).image (ConvS3Real.r3_r p b)

/-- Из p % 8 = 5 (p простое): 2 ≤ p − 1 (для 0 < (p−1)/2). -/
lemma xh_two_le_sub_one_of_mod_five (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) :
    2 ≤ p - 1 := by
  have hdm : 8 * (p / 8) + p % 8 = p := Nat.div_add_mod p 8
  have hge5 : 5 ≤ p := by
    rw [← hdm, hp5]
    exact Nat.le_add_left 5 (8 * (p / 8))
  omega

/-- 0 < (p−1)/2 из p % 8 = 5. -/
lemma xh_pos_half (p : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5) : 0 < (p - 1) / 2 := by
  have hdm : 8 * (p / 8) + p % 8 = p := Nat.div_add_mod p 8
  have hge5 : 5 ≤ p := by
    rw [← hdm, hp5]
    exact Nat.le_add_left 5 (8 * (p / 8))
  omega

/-- Инъективность степеней примитивного корня полупериода: из
(b : ZMod p)^i = (b : ZMod p)^j и i, j < (p−1)/2 следует i = j
(копия ConvS3Real.r3_zmod_pow_inj с модулем (p−1)/2). -/
theorem xh_pow_inj (p b : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) {i j : ℕ}
    (hi : i < (p - 1) / 2) (hj : j < (p - 1) / 2)
    (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) : i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    exact xh_pos_half p hp5
  have hcong : i ≡ j [MOD (p - 1) / 2] := by
    simpa [hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность отображения i ↦ r_i = b^i mod p на range ((p−1)/2)
(для переиндексации сумм по образу). -/
lemma xh_injOn (p b : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hord : orderOf (b : ZMod p) = (p - 1) / 2) :
    Set.InjOn (fun i : ℕ => ConvS3Real.r3_r p b i) (Finset.range ((p - 1) / 2) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < (p - 1) / 2 := by simpa using hi
  have hj' : j < (p - 1) / 2 := by simpa using hj
  have hz0 : ((b ^ i % p : ℕ) : ZMod p) = ((b ^ j % p : ℕ) : ZMod p) := by
    exact congrArg (fun x : ℕ => (x : ZMod p)) (by simpa [ConvS3Real.r3_r] using h)
  have hz1 : ((b ^ i : ℕ) : ZMod p) = ((b ^ j : ℕ) : ZMod p) := by
    simpa [ConvS3Real.r3_zmod_mod_natCast] using hz0
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa using hz1
  exact xh_pow_inj p b hp5 hord hi' hj' hpow

/-- Остатки орбиты лежат в Icc 1 (p−1). -/
lemma xh_orbit_mem_Icc (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    ∀ r : ℕ, r ∈ xh_orbit p b → r ∈ Finset.Icc 1 (p - 1) := by
  intro r hr
  rw [xh_orbit, Finset.mem_image] at hr
  rcases hr with ⟨i, _hi, rfl⟩
  rw [Finset.mem_Icc]
  constructor
  · exact ConvS3Real.r3_r_pos p b hcop i
  · have h1p : 1 < p := Nat.Prime.one_lt (Fact.out : p.Prime)
    have hlt : ConvS3Real.r3_r p b i < p := ConvS3Real.r3_r_lt p b i (by omega)
    omega

/-- Icc-фильтр по орбите — сама орбита (орбита ⊆ Icc 1 (p−1)). -/
lemma xh_orbit_eq_Icc_filter (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) :
    (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ xh_orbit p b) = xh_orbit p b := by
  ext r
  by_cases hr : r ∈ xh_orbit p b
  · have hIcc := xh_orbit_mem_Icc p b hcop r hr
    simp [Finset.mem_filter, hr, hIcc]
  · simp [Finset.mem_filter, hr]

-- ============================================================
-- ШАГ 2: X = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋  (переиндексация суммы по орбите)
-- ============================================================

/-- X = Σ_{i<T} d_i·ψ(r_i) = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋, где T = (p−1)/2,
r_i = b^i mod p, d_i = (b·r_i)/p (цифры длинного деления 1/p в базе b).
Доказательство: поточечно d_i = (b·r_i)/p (r3_d — определение) и
переиндексация Σ_{i<T} по образу (Finset.sum_image; инъективность xh_injOn
из orderOf (b : ZMod p) = T). Никаких аксиом на ψ не нужно. -/
theorem xh_X_eq_orbit_sum (p b : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (_hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    (ψ : ℕ → ℂ) :
    (∑ i ∈ Finset.range ((p - 1) / 2),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
      = ∑ r ∈ xh_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := by
  calc
    (∑ i ∈ Finset.range ((p - 1) / 2),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
        = ∑ i ∈ Finset.range ((p - 1) / 2),
            ψ (ConvS3Real.r3_r p b i) * (((b * ConvS3Real.r3_r p b i) / p : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [ConvS3Real.r3_d]
          ring
    _ = ∑ r ∈ (Finset.range ((p - 1) / 2)).image (ConvS3Real.r3_r p b),
          ψ r * (((b * r) / p : ℕ) : ℂ) := by
          exact (Finset.sum_image (s := Finset.range ((p - 1) / 2))
            (f := fun r : ℕ => ψ r * (((b * r) / p : ℕ) : ℂ))
            (g := ConvS3Real.r3_r p b) (xh_injOn p b hp5 hord)).symm
    _ = ∑ r ∈ xh_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := rfl

-- ============================================================
-- ШАГ 3: сумма по орбите = Re-проекция свёртки
-- ============================================================

/-- Разложение свёртки C = Σ_{Icc} ψ·⌊⌋ на сумму по орбите и остаток. -/
lemma xh_convolve_split (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p) (ψ : ℕ → ℂ) :
    XAltHalfPre.b2a_convolve p b ψ
      = (∑ r ∈ xh_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ))
        + ∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b,
            ψ r * (((b * r) / p : ℕ) : ℂ) := by
  classical
  unfold XAltHalfPre.b2a_convolve
  have hs := Finset.sum_filter_add_sum_filter_not
    (s := Finset.Icc 1 (p - 1))
    (p := fun r : ℕ => r ∈ xh_orbit p b)
    (f := fun r : ℕ => ψ r * (((b * r) / p : ℕ) : ℂ))
  have hf : (Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∈ xh_orbit p b) = xh_orbit p b :=
    xh_orbit_eq_Icc_filter p b hcop
  rw [hf] at hs
  exact hs.symm

/-- КЛЮЧЕВОЙ ШАГ: Rê(C) = Σ_{r∈⟨b⟩} ψ(r)·⌊b·r/p⌋. Гипотезы («QR-структура
характера»): hOrb — значения ψ на орбите вещественны (±1); hNRe — значения
ψ вне орбиты чисто мнимые (Re ψ = 0). Доказательство: разложение свёртки,
Rê аддитивен (map_sum), члены орбиты остаются (xh_rehat_two_valued),
члены остатка дают 0 (xh_rehat_mul_ofNat_zero). -/
lemma xh_rehat_convolve_eq_orbit (p b : ℕ) [Fact p.Prime] (hcop : Nat.Coprime b p)
    (ψ : ℕ → ℂ)
    (hOrb : ∀ r : ℕ, r ∈ xh_orbit p b → ψ r = 1 ∨ ψ r = -1)
    (hNRe : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ xh_orbit p b →
      Complex.re (ψ r) = 0) :
    xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
      = ∑ r ∈ xh_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) := by
  let G : ℕ → ℂ := fun r => ψ r * (((b * r) / p : ℕ) : ℂ)
  have hC := xh_convolve_split p b hcop ψ
  have hA : xh_rehat (∑ r ∈ xh_orbit p b, G r) = ∑ r ∈ xh_orbit p b, G r := by
    calc
      xh_rehat (∑ r ∈ xh_orbit p b, G r) = ∑ r ∈ xh_orbit p b, xh_rehat (G r) := by
        exact map_sum xh_rehat G (xh_orbit p b)
      _ = ∑ r ∈ xh_orbit p b, G r := by
        apply Finset.sum_congr rfl
        intro r hr
        dsimp [G]
        exact xh_rehat_two_valued (ψ r) (hOrb r hr) (b * r / p)
  have hB : xh_rehat
      (∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b, G r) = 0 := by
    calc
      xh_rehat (∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b, G r)
          = ∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b, xh_rehat (G r) := by
            exact map_sum xh_rehat G
              ((Finset.Icc 1 (p - 1)).filter (fun r : ℕ => r ∉ xh_orbit p b))
      _ = 0 := by
        rw [Finset.sum_eq_zero]
        intro r hr
        have hr1 : r ∈ Finset.Icc 1 (p - 1) := (Finset.mem_filter.mp hr).1
        have hr2 : r ∉ xh_orbit p b := (Finset.mem_filter.mp hr).2
        dsimp [G]
        exact xh_rehat_mul_ofNat_zero (ψ r) (hNRe r hr1 hr2) (b * r / p)
  calc
    xh_rehat (XAltHalfPre.b2a_convolve p b ψ)
        = xh_rehat ((∑ r ∈ xh_orbit p b, G r)
            + ∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b, G r) := by
          dsimp [G]
          exact congrArg xh_rehat hC
    _ = xh_rehat (∑ r ∈ xh_orbit p b, G r)
        + xh_rehat (∑ r ∈ Finset.Icc 1 (p - 1) with r ∉ xh_orbit p b, G r) := by
          rw [map_add]
    _ = (∑ r ∈ xh_orbit p b, G r) + 0 := by
          rw [hA, hB]
    _ = ∑ r ∈ xh_orbit p b, G r := by
          rw [add_zero]

-- ============================================================
-- ШАГ 4: ФИНАЛ X = (b+1)·Re B₁,ψ (при ψ(b) = −1, b2a_half_bern)
-- ============================================================

/-- ФИНАЛ (B2, k=2): X = Σ_{i<T} d_i·ψ(r_i) = (b+1)·Re B₁,ψ для half-reptend:
p ≡ 5 (mod 8), ord_p(b) = (p−1)/2, ψ — характер (b2a_char) с ψ(b) = −1 и
«QR-аксиомами» hOrb/hNRe (ψ = ±1 на орбите, Re ψ = 0 вне).
Цепочка: шаг 2 (сумма по орбите) → шаг 3 (Rê C) → b2a_half_bern
(C = B₁,ψ·(b+1)) → xh_rehat_bern_mul_b_add_one (Rê(B·(b+1)) = (b+1)·Re B).
-/
theorem xh_main (p b : ℕ) [Fact p.Prime] (hp5 : p % 8 = 5)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = (p - 1) / 2)
    {ψ : ℕ → ℂ} (hψ : XAltHalfPre.b2a_char p ψ) (hψb : ψ b = -1)
    (hOrb : ∀ r : ℕ, r ∈ xh_orbit p b → ψ r = 1 ∨ ψ r = -1)
    (hNRe : ∀ r : ℕ, r ∈ Finset.Icc 1 (p - 1) → r ∉ xh_orbit p b →
      Complex.re (ψ r) = 0) :
    (∑ i ∈ Finset.range ((p - 1) / 2),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
      = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ) := by
  calc
    (∑ i ∈ Finset.range ((p - 1) / 2),
        (ConvS3Real.r3_d p b i : ℂ) * ψ (ConvS3Real.r3_r p b i))
        = ∑ r ∈ xh_orbit p b, ψ r * (((b * r) / p : ℕ) : ℂ) :=
          xh_X_eq_orbit_sum p b hp5 hcop hord ψ
    _ = xh_rehat (XAltHalfPre.b2a_convolve p b ψ) := by
          rw [xh_rehat_convolve_eq_orbit p b hcop ψ hOrb hNRe]
    _ = xh_rehat (XAltHalfPre.b2a_bern p ψ * ((b : ℂ) + 1)) := by
          congr 1
          rw [XAltHalfPre.b2a_half_bern p b hcop hψ hψb]
    _ = ((b : ℂ) + 1) * (Complex.re (XAltHalfPre.b2a_bern p ψ) : ℂ) :=
          xh_rehat_bern_mul_b_add_one (XAltHalfPre.b2a_bern p ψ) b

end XAltHalf
