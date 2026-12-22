import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import conv_s3_real
import x_alt_half

/-!
# x_alt_k4.lean — k=4-РЕПТЕНДЫ: ЦЕЛОЧИСЛЕННАЯ СВЁРТКА p·X = (b+1)·S_H
#   И ФОРМУЛИРОВКА ОБЩЕЙ (1/k)-ТЕОРЕМЫ DFT-3  (задача B4, машина M3)

Четверть-период (k = 4-рептенд): простое p ≡ 1 (mod 8), T = (p−1)/4 = ord_p(b)
(T чётно), период 1/p в базе b имеет длину T: r_i = b^i mod p (i = 0..T−1),
d_i = ⌊b·r_i/p⌋ (цифры «деления в столбик», ConvS3Real.r3_r/r3_d);
X := Σ_{i<T} (−1)^i·d_i  (DFT-коэффициент на частоте T/2), S_H := Σ_{i<T} (−1)^i·r_i.

МАТЕМАТИКА (DFT-3, theorems.md; k = 4: ψ₈ — мультипликативный характер порядка 8 на
(ZMod p)ˣ с ψ₈(b) = −1; пары сопряжённых характеров (ψ₈, ψ₈⁷ = conj ψ₈),
(ψ₈³, ψ₈⁵ = conj ψ₈³)):
    X = (1/4)·Σ_{j=0}^{3} B₁,ψ₈^{1+2j}·(b − ψ₈(b)^{1+2j})
      = (b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2,   B₁,ψ := (1/p)·Σ_{a ∈ ZMod p} ψ(a)·a.
Численные свидетели (G2 verify_dft3_k234.md / witness_tables.md §4.3 + python-пересчёт):
  (b=2, p=281): T=70,  X=−3,  S_H=−281,  Re B₁,ψ₈ + Re B₁,ψ₈³ = −2  (281·(−3) = 3·(−281));
  (b=10, p=809): T=202, X=77,  S_H=5663,  Re-сумма = 14              (809·77 = 11·5663);
  (b=4, p=41):   T=10,  X=−5,  S_H=−41    (минимальный k=4-свидетель базы 4).

ДОКАЗЫВАЕМ (порт xah_convolve_int из x_alt_half.lean, B2, k=2 → k=4):
(б) (целочисленная свёртка)  p·X = (b+1)·S_H  — то же рассуждение, что для k = 2:
    нужна только чётность T (p ≡ 1 (mod 8)) и циклический сдвиг i ↦ (i+1) mod T.
    (Комплексный мост S_H = Re(Σψ(a)a) и финал X = (b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2 —
    аналог секций 6–8 файла x_alt_half — вынесены в «B4-финал»; здесь: определения,
    свёртка, свидетели native_decide и ФОРМУЛИРОВКА общей (1/k)-теоремы.)

ОБЩАЯ (1/k)-ТЕОРЕМА DFT-3 (формулировка, k = 2, 3, 4; def x4_general):
для k-го рептенда (T := (p−1)/k = ord_p(b)) и ψ порядка 2k с ψ(b) = −1:
    X_k = Σ_{i<T} (−1)^i·d_i = (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}).
При ψ(b) = −1 правая часть упрощается до ((b+1)/k)·Σ_{j<k} B₁,ψ^{1+2j}
(лемма x4_rhs_simplify; k=4: (b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2 — реестровая форма DFT-3(d)).

0 sorry/axiom/admit. Только полные имена.
-/

noncomputable section

open scoped BigOperators

namespace XAltK4

set_option linter.style.haveILetI false

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ (k = 4: T = (p−1)/4)
-- ============================================================

/-- T := (p−1)/4 — длина периода k=4-рептенда (p ≡ 1 (mod 8), ord_p(b) = T; T чётно). -/
def x4_T (p : ℕ) : ℕ := (p - 1) / 4

/-- X := Σ_{i<T} (−1)^i·d_i — знакопеременная сумма цифр четверть-периода 1/p
(d_i = r3_d p b i = (b·r_i)/p — цифры «деления в столбик», ConvS3Real). -/
def x4_X (p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (x4_T p), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)

/-- S_H := Σ_{i<T} (−1)^i·r_i — знакопеременная сумма остатков подгруппы ⟨b⟩. -/
def x4_SH (p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (x4_T p), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)

/-- X_k := Σ_{i<T_k} (−1)^i·d_i c T_k := (p−1)/k — знакопеременная сумма цифр
k-го рептенда (обобщение на любое k: k = 2 ↔ xah_X из x_alt_half, k = 4 ↔ x4_X). -/
def x4_Xk (k p b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range ((p - 1) / k), ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)

/-- B₁,ψ := (1/p)·Σ_{a ∈ ZMod p} ψ(a)·(a.val) — первое обобщённое число Бернулли
(ψ(0) = 0 автоматически, слагаемое a = 0 равно нулю). -/
def x4_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, ψ a * (a.val : ℂ)

/-- Правая часть общей формулы DFT-3: (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j})
(B₁,ψ^{1+2j} := x4_B1 p (ψ ^ (1 + 2j)) — характер ψ^{1+2j}, ψ порядка 2k). -/
def x4_rhs (k p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  (k : ℂ)⁻¹ * ∑ j ∈ Finset.range k,
    x4_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j))

-- ============================================================
-- 2. АРИФМЕТИКА: p ≡ 1 (mod 8) ⟹ T чётно, T ≥ 1, T < p−1
-- ============================================================

/-- p % 8 = 1 ⟹ p = 8·(p/8) + 1 (остаток). -/
lemma x4_mod8 (p : ℕ) (hp8 : p % 8 = 1) : p = 8 * (p / 8) + 1 := by
  simpa [hp8] using (Nat.div_add_mod p 8).symm

/-- T = 2·(p/8) при p ≡ 1 (mod 8) (T чётно). -/
lemma x4_T_double (p : ℕ) (hp8 : p % 8 = 1) : x4_T p = 2 * (p / 8) := by
  have hp := x4_mod8 p hp8
  have hp1eq : p - 1 = 8 * (p / 8) := by omega
  calc
    x4_T p = (8 * (p / 8)) / 4 := by
      unfold x4_T
      rw [hp1eq]
    _ = (2 * (p / 8)) * 4 / 4 := by
      congr 1
      ring
    _ = 2 * (p / 8) := by
      rw [mul_comm (2 * (p / 8)) 4]
      exact Nat.mul_div_right (2 * (p / 8)) (by norm_num : (0 : ℕ) < 4)

/-- 0 < T при p ≡ 1 (mod 8) (p простое ⟹ p ≠ 1, p/8 ≥ 1). -/
lemma x4_T_pos (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 0 < x4_T p := by
  have hp := x4_mod8 p hp8
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 1 ≤ p / 8 := by
    by_contra h
    have hq0 : p / 8 = 0 := by omega
    have hp1 : p = 1 := by
      rw [hp]
      rw [hq0]
    omega
  rw [x4_T_double p hp8]
  omega

/-- T < p−1 (нужно для i < T < p−1 в цифра-идентичности длинного деления). -/
lemma x4_T_lt_pred (p : ℕ) [Fact p.Prime] : x4_T p < p - 1 := by
  unfold x4_T
  apply Nat.div_lt_self
  · have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · norm_num

/-- sgn(2q) = 1: (−1)^{2q} = 1. -/
lemma x4_sgn_two_mul (q : ℕ) : ConvS3Real.s3_sgn (2 * q) = 1 := by
  unfold ConvS3Real.s3_sgn
  rw [pow_mul]
  norm_num

/-- sgn T = 1 при p ≡ 1 (mod 8) (T чётно). -/
lemma x4_sgn_T (p : ℕ) (hp8 : p % 8 = 1) :
    ConvS3Real.s3_sgn (x4_T p) = 1 := by
  rw [x4_T_double p hp8]
  exact x4_sgn_two_mul (p / 8)

/-- sgn succ: (−1)^{i+1} = −(−1)^i. -/
lemma x4_sgn_succ (i : ℕ) : ConvS3Real.s3_sgn (i + 1) = -ConvS3Real.s3_sgn i := by
  unfold ConvS3Real.s3_sgn
  rw [pow_succ]
  ring

-- ============================================================
-- 3. ОСТАТКИ И КЛАССЫ В ZMod p (T = (p−1)/4)
-- ============================================================

/-- Класс остатка: (r_i : ZMod p) = (b : ZMod p)^i. -/
lemma x4_r_class (p b i : ℕ) :
    ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := by
  unfold ConvS3Real.r3_r
  rw [ConvS3Real.r3_zmod_mod_natCast]
  exact Nat.cast_pow b i

/-- b^T = 1 из orderOf (b : ZMod p) = T. -/
lemma x4_pow_order (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (b : ZMod p) ^ x4_T p = 1 := by
  simpa [x4_T, hord] using (pow_orderOf_eq_one (x := (b : ZMod p)))

/-- r_0 = 1 (p > 1). -/
lemma x4_r_zero (p b : ℕ) (hp : 1 < p) : ConvS3Real.r3_r p b 0 = 1 := by
  unfold ConvS3Real.r3_r
  simp
  exact Nat.mod_eq_of_lt hp

/-- r_T = 1: остаток периода возвращается в начало (b^T ≡ 1 (mod p)). -/
lemma x4_r_T (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    ConvS3Real.r3_r p b (x4_T p) = 1 := by
  have hcl : ((ConvS3Real.r3_r p b (x4_T p) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    calc
      ((ConvS3Real.r3_r p b (x4_T p) : ℕ) : ZMod p) = (b : ZMod p) ^ x4_T p :=
        x4_r_class p b (x4_T p)
      _ = ((1 : ℕ) : ZMod p) := by simpa using (x4_pow_order p b hord)
  have hmod : ConvS3Real.r3_r p b (x4_T p) ≡ 1 [MOD p] := by
    exact (ZMod.natCast_eq_natCast_iff (ConvS3Real.r3_r p b (x4_T p)) 1 p).mp hcl
  exact Nat.ModEq.eq_of_lt_of_lt hmod
    (ConvS3Real.r3_r_lt p b (x4_T p) (Fact.out : p.Prime).pos)
    (Nat.Prime.one_lt (Fact.out : p.Prime))

/-- r_{i+1} = r_{(i+1) mod T} при i < T (обёртка индекса: только i+1 = T нетривиально). -/
lemma x4_r_wrap (p b : ℕ) [Fact p.Prime]
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i : ℕ} (hi : i < x4_T p) :
    ConvS3Real.r3_r p b ((i + 1) % x4_T p) = ConvS3Real.r3_r p b (i + 1) := by
  by_cases hlt : i + 1 < x4_T p
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = x4_T p := by
      have hle : i + 1 ≤ x4_T p := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hrT : ConvS3Real.r3_r p b (x4_T p) = 1 := x4_r_T p b hord
    have hr0 : ConvS3Real.r3_r p b 0 = 1 := x4_r_zero p b (Nat.Prime.one_lt (Fact.out : p.Prime))
    rw [hrT, hr0]

/-- sgn((i+1) mod T) = sgn(i+1) при i < T (T чётно). -/
lemma x4_sgn_wrap (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) {i : ℕ}
    (hi : i < x4_T p) :
    ConvS3Real.s3_sgn ((i + 1) % x4_T p) = ConvS3Real.s3_sgn (i + 1) := by
  by_cases hlt : i + 1 < x4_T p
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : i + 1 = x4_T p := by
      have hle : i + 1 ≤ x4_T p := Nat.succ_le_of_lt hi
      omega
    rw [heq, Nat.mod_self]
    have hT : ConvS3Real.s3_sgn (x4_T p) = 1 := x4_sgn_T p hp8
    have h0 : ConvS3Real.s3_sgn 0 = 1 := by rfl
    rw [hT, h0]

/-- (b : ZMod p) ≠ 0: b^T = 1 и T ≥ 1. -/
lemma x4_g_ne_zero (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) : (b : ZMod p) ≠ 0 := by
  intro hz
  have hT := x4_pow_order p b hord
  have hTpos : 0 < x4_T p := x4_T_pos p hp8
  rw [hz] at hT
  rw [zero_pow (ne_of_gt hTpos)] at hT
  have hone : (1 : ZMod p) ≠ 0 := by
    haveI : Fact (1 < p) := ⟨Nat.Prime.one_lt (Fact.out : p.Prime)⟩
    exact one_ne_zero
  exact hone hT.symm

/-- g^i ≠ 0 для i < T (g := (b : ZMod p)). -/
lemma x4_g_pow_ne_zero (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i : ℕ} :
    (b : ZMod p) ^ i ≠ 0 := by
  have hg : (b : ZMod p) ≠ 0 := x4_g_ne_zero p b hp8 hord
  exact pow_ne_zero i hg

/-- r_i ≠ 0 для i < T. -/
lemma x4_r_ne_zero (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i : ℕ} (_hi : i < x4_T p) :
    ConvS3Real.r3_r p b i ≠ 0 := by
  intro hz
  have hg : (b : ZMod p) ^ i ≠ 0 := x4_g_pow_ne_zero p b hp8 hord (i := i)
  apply hg
  calc
    (b : ZMod p) ^ i = ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := (x4_r_class p b i).symm
    _ = 0 := by rw [hz]; norm_num

/-- (r_i : ZMod p).val = r_i (канонический представитель, r_i < p). -/
lemma x4_r_val (p b i : ℕ) (hp : 0 < p) :
    ZMod.val ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ConvS3Real.r3_r p b i := by
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (ConvS3Real.r3_r_lt p b i hp)

/-- 1 ≤ r_i при i < T (r_i ≠ 0). -/
lemma x4_r_pos (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i : ℕ} (hi : i < x4_T p) :
    1 ≤ ConvS3Real.r3_r p b i := by
  have hz : ConvS3Real.r3_r p b i ≠ 0 := x4_r_ne_zero p b hp8 hord hi
  have hp : 0 < ConvS3Real.r3_r p b i := Nat.pos_of_ne_zero hz
  omega

/-- Инъективность степеней: g^i = g^j, i,j < T ⟹ i = j (порядок g равен T). -/
lemma x4_pow_inj (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i j : ℕ}
    (hi : i < x4_T p) (hj : j < x4_T p) (h : (b : ZMod p) ^ i = (b : ZMod p) ^ j) :
    i = j := by
  have hfin : IsOfFinOrder (b : ZMod p) := by
    rw [← orderOf_pos_iff, hord]
    exact x4_T_pos p hp8
  have hcong : i ≡ j [MOD x4_T p] := by
    simpa [x4_T, hord] using (hfin.pow_eq_pow_iff_modEq).mp h
  exact Nat.ModEq.eq_of_lt_of_lt hcong hi hj

/-- Инъективность остатков: r_i = r_j, i,j < T ⟹ i = j. -/
lemma x4_r_inj (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i j : ℕ}
    (hi : i < x4_T p) (hj : j < x4_T p) (h : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j) :
    i = j := by
  have hz0 : ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ((ConvS3Real.r3_r p b j : ℕ) : ZMod p) :=
    congrArg (fun t : ℕ => (t : ZMod p)) h
  have hpow : (b : ZMod p) ^ i = (b : ZMod p) ^ j := by
    simpa [x4_r_class] using hz0
  exact x4_pow_inj p b hp8 hord hi hj hpow

/-- Set.InjOn-форма инъективности i ↦ (r_i : ZMod p) на range T. -/
lemma x4_cast_injOn (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    Set.InjOn (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p)) (Finset.range (x4_T p) : Set ℕ) := by
  intro i hi j hj h
  have hi' : i < x4_T p := by simpa using hi
  have hj' : j < x4_T p := by simpa using hj
  have hr : ConvS3Real.r3_r p b i = ConvS3Real.r3_r p b j := by
    have hv := congrArg ZMod.val h
    have hp : 0 < p := (Fact.out : p.Prime).pos
    simpa [x4_r_val p b i hp, x4_r_val p b j hp] using hv
  exact x4_r_inj p b hp8 hord hi' hj' hr

-- ============================================================
-- 4. (б) ЦЕЛОЧИСЛЕННАЯ СВЁРТКА: p·X = (b+1)·S_H
-- (Циклический сдвиг i ↦ (i+1) mod T на Finset.range T: сумма инвариантна —
-- используем общую лемму XAltHalf.xah_shift_sum из B2 (x_alt_half.lean).)
-- ============================================================

/-- Цифра-идентичность (в ℤ): p·d_i = b·r_i − r_{i+1} при i < T
(из длинного деления r3_longdiv: b·r_i = d_i·p + r_{i+1}). -/
lemma x4_digit_int (p b : ℕ) [Fact p.Prime] {i : ℕ}
    (hi : i < x4_T p) :
    (p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ) =
      ((b * ConvS3Real.r3_r p b i : ℕ) : ℤ) - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
  have hil : i < p - 1 := lt_trans hi (x4_T_lt_pred p)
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
lemma x4_term_wrap (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {i : ℕ} (hi : i < x4_T p) :
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) =
      -(ConvS3Real.s3_sgn ((i + 1) % x4_T p) *
        ((ConvS3Real.r3_r p b ((i + 1) % x4_T p) : ℕ) : ℤ)) := by
  calc
    ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)
        = -(ConvS3Real.s3_sgn (i + 1) * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          rw [x4_sgn_succ]
          ring
    _ = -(ConvS3Real.s3_sgn ((i + 1) % x4_T p) *
          ((ConvS3Real.r3_r p b ((i + 1) % x4_T p) : ℕ) : ℤ)) := by
          rw [← x4_sgn_wrap p hp8 hi, ← x4_r_wrap p b hord hi]

/-- Σ_{i<T} sgn(i)·r_{i+1} = −S_H (циклический сдвиг + чётность T). -/
lemma x4_shift_neg (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (∑ i ∈ Finset.range (x4_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) = -x4_SH p b := by
  calc
    (∑ i ∈ Finset.range (x4_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (x4_T p),
            -(ConvS3Real.s3_sgn ((i + 1) % x4_T p) *
              ((ConvS3Real.r3_r p b ((i + 1) % x4_T p) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact x4_term_wrap p b hp8 hord (Finset.mem_range.mp hi)
    _ = -(∑ i ∈ Finset.range (x4_T p),
            ConvS3Real.s3_sgn ((i + 1) % x4_T p) *
              ((ConvS3Real.r3_r p b ((i + 1) % x4_T p) : ℕ) : ℤ)) := by
          rw [Finset.sum_neg_distrib]
    _ = -(∑ i ∈ Finset.range (x4_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ)) := by
          congr 1
          exact XAltHalf.xah_shift_sum (x4_T p) (x4_T_pos p hp8)
            (fun i : ℕ => ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
    _ = -x4_SH p b := rfl

/-- **(б) Целочисленная свёртка (k = 4, порт xah_convolve_int)**: (p:ℤ)·X = ((b+1:ℕ):ℤ)·S_H.
Доказательство — то же, что в B2 (x_alt_half.lean, k=2): p·X = Σ sgn(i)·(b·r_i − r_{i+1})
[цифра-идентичность] = b·S_H − Σ sgn(i)·r_{i+1} = b·S_H + S_H [x4_shift_neg] = (b+1)·S_H.
Гипотезы: p простое, p ≡ 1 (mod 8) (T чётно), ord_p(b) = (p−1)/4 = T. -/
theorem x4_convolve_int (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (p : ℤ) * x4_X p b = ((b + 1 : ℕ) : ℤ) * x4_SH p b := by
  unfold x4_X
  calc
    (p : ℤ) * (∑ i ∈ Finset.range (x4_T p),
        ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
        = ∑ i ∈ Finset.range (x4_T p),
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (x4_T p),
            ConvS3Real.s3_sgn i *
              (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' : i < x4_T p := Finset.mem_range.mp hi
          have hd := x4_digit_int p b hi'
          calc
            (p : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_d p b i : ℕ) : ℤ))
                = ConvS3Real.s3_sgn i * ((p : ℤ) * ((ConvS3Real.r3_d p b i : ℕ) : ℤ)) := by
                  ring
            _ = ConvS3Real.s3_sgn i *
                  (((b * ConvS3Real.r3_r p b i : ℕ) : ℤ)
                    - ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
                  rw [hd]
    _ = ∑ i ∈ Finset.range (x4_T p),
            ((b : ℤ) * (ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
              - ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.cast_mul]
          ring
    _ = (b : ℤ) * (∑ i ∈ Finset.range (x4_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b i : ℕ) : ℤ))
        - ∑ i ∈ Finset.range (x4_T p),
            ConvS3Real.s3_sgn i * ((ConvS3Real.r3_r p b (i + 1) : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
    _ = (b : ℤ) * x4_SH p b - (-x4_SH p b) := by
          rw [x4_shift_neg p b hp8 hord]
          rfl
    _ = ((b + 1 : ℕ) : ℤ) * x4_SH p b := by
          have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          rw [hb1]
          ring

-- ============================================================
-- 5. (1/k)-СБОРКА DFT-3: УПРОЩЕНИЕ ПРИ ψ(b) = −1
-- ============================================================

/-- При ψ(b) = −1 слагаемые формулы DFT-3 упрощаются: b − ψ(b)^{1+2j} = b + 1,
т.е. RHS = (b+1)·((1/k)·Σ_{j<k} B₁,ψ^{1+2j}) — общий множитель (b+1)/k выносится
(для k = 4 это и есть (b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2: пары сопряжённых характеров
(ψ, ψ⁷), (ψ³, ψ⁵) вносят вещественные части; само равенство B₁,ψ⁵ = conj B₁,ψ³
как характеров — за пределами этого файла). -/
lemma x4_rhs_simplify (k : ℕ) {p b : ℕ} [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    x4_rhs k p b ψ =
      ((b + 1 : ℕ) : ℂ) *
        ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k, x4_B1 p (ψ ^ (1 + 2 * j))) := by
  have hpow (j : ℕ) : (ψ (b : ZMod p)) ^ (1 + 2 * j) = (-1 : ℂ) := by
    rw [hψb]
    have h2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
    calc
      (-1 : ℂ) ^ (1 + 2 * j) = (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ (2 * j) := by rw [pow_add]
      _ = (-1 : ℂ) * ((-1 : ℂ) ^ 2) ^ j := by rw [pow_one, ← pow_mul]
      _ = (-1 : ℂ) * 1 ^ j := by rw [h2]
      _ = -1 := by rw [one_pow]; norm_num
  calc
    x4_rhs k p b ψ
        = (k : ℂ)⁻¹ * (∑ j ∈ Finset.range k,
            x4_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j))) := by
          rfl
    _ = (k : ℂ)⁻¹ * (∑ j ∈ Finset.range k,
            x4_B1 p (ψ ^ (1 + 2 * j)) * ((b + 1 : ℕ) : ℂ)) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _hj
          have hc : ((b + 1 : ℕ) : ℂ) = (b : ℂ) + 1 := by
            rw [Nat.cast_add]
            norm_num
          calc
            x4_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (ψ (b : ZMod p)) ^ (1 + 2 * j))
                = x4_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) - (-1 : ℂ)) := by rw [hpow j]
            _ = x4_B1 p (ψ ^ (1 + 2 * j)) * ((b : ℂ) + 1) := by ring
            _ = x4_B1 p (ψ ^ (1 + 2 * j)) * ((b + 1 : ℕ) : ℂ) := by rw [hc]
    _ = (k : ℂ)⁻¹ * (((b + 1 : ℕ) : ℂ) * ∑ j ∈ Finset.range k,
          x4_B1 p (ψ ^ (1 + 2 * j))) := by
          congr 1
          rw [← Finset.sum_mul]
          ring
    _ = ((b + 1 : ℕ) : ℂ) * ((k : ℂ)⁻¹ * ∑ j ∈ Finset.range k,
          x4_B1 p (ψ ^ (1 + 2 * j))) := by
          ring

-- ============================================================
-- 6. ФОРМУЛИРОВКА ОБЩЕЙ (1/k)-ТЕОРЕМЫ DFT-3 (теорема-цель B4)
-- ============================================================

/-- **Общая (1/k)-теорема DFT-3 — ФОРМУЛИРОВКА** (доказательство — B4-финал;
k = 2 доказан в x_alt_half.lean (xah_main); k = 3, 4 и общая сборка — открыты):
для k-го рептенда (T := (p−1)/k = ord_p(b), p простое, T чётно) и характера
ψ : MulChar (ZMod p) ℂ порядка 2k с ψ(b) = −1 (существует всегда при чётном T, G2):

    X_k = Σ_{i<T} (−1)^i·d_i = (1/k)·Σ_{j=0}^{k−1} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}). -/
def x4_general (k p b : ℕ) [Fact p.Prime] : Prop :=
  orderOf (b : ZMod p) = (p - 1) / k →
    ∀ ψ : MulChar (ZMod p) ℂ, orderOf ψ = 2 * k → ψ (b : ZMod p) = -1 →
      (x4_Xk k p b : ℂ) = x4_rhs k p b ψ

/-- k = 2: X₂ = (1/2)·Σ_{j<2} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}) — частная форма
X = (b+1)·Re B₁,ψ₄ доказана в x_alt_half.lean (теорема xah_main). -/
def x4_general2 (p b : ℕ) [Fact p.Prime] : Prop := x4_general 2 p b

/-- k = 3: X₃ = (1/3)·Σ_{j<3} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}), ψ порядка 6 (p ≡ 7 (mod 12)). -/
def x4_general3 (p b : ℕ) [Fact p.Prime] : Prop := x4_general 3 p b

/-- k = 4: X₄ = (1/4)·Σ_{j<4} B₁,ψ^{1+2j}·(b − ψ(b)^{1+2j}), ψ порядка 8 (p ≡ 1 (mod 8));
при ψ(b) = −1 правая часть = ((b+1)/4)·Σ_{j<4} B₁,ψ^{1+2j} = (b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2
(сопряжённые пары (ψ, ψ⁷), (ψ³, ψ⁵); упрощение — лемма x4_rhs_simplify) — DFT-3(d). -/
def x4_general4 (p b : ℕ) [Fact p.Prime] : Prop := x4_general 4 p b

-- ============================================================
-- 7. ЧИСЛЕННЫЕ СВИДЕТЕЛИ k = 4 (native_decide; как в B1/B2-стиле)
-- ============================================================

/-- Свидетель (p = 41, b = 4): остатки четверть-периода r_i = 4^i mod 41 (T = 10). -/
example : (List.range 10).map (ConvS3Real.r3_r 41 4) = [1, 4, 16, 23, 10, 40, 37, 25, 18, 31] := by
  native_decide

/-- Свидетель: цифры периода 1/41 (base 4): d_i = ⌊4·r_i/41⌋: [0,0,1,2,0,3,3,2,1,3]. -/
example : (List.range 10).map (ConvS3Real.r3_d 41 4) = [0, 0, 1, 2, 0, 3, 3, 2, 1, 3] := by
  native_decide

/-- Свидетель X(1/41, base 4) = Σ_{i<10} (−1)^i·d_i = −5 (DFT-3 k=4:
(b+1)·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2 = 5·(−2)/2 = −5; python: Re-сумма = −2). -/
example : x4_X 41 4 = -5 := by
  native_decide

/-- Свидетель S_H(41, 4) = Σ_{i<10} (−1)^i·r_i = −41 (свёртка: 41·(−5) = 5·(−41)). -/
example : x4_SH 41 4 = -41 := by
  native_decide

/-- Свидетель свёртки (б) для (p, b) = (41, 4): p·X = (b+1)·S_H. -/
example : (41 : ℤ) * x4_X 41 4 = (5 : ℤ) * x4_SH 41 4 := by
  native_decide

/-- Свидетель (p = 41, b = 23): X = −24, S_H = −41 (свёртка: 41·(−24) = 24·(−41)). -/
example : x4_X 41 23 = -24 := by
  native_decide

/-- Период замыкается: 4^10 ≡ 1 (mod 41) и 4^5 ≡ −1 (mod 41) (T = 10 чётно). -/
example : (4 : ZMod 41) ^ 10 = 1 := by
  native_decide

example : (4 : ZMod 41) ^ 5 = -1 := by
  native_decide

/-- Свидетель (p = 281, b = 2): T = (281−1)/4 = 70 (максимальный k=4-рептенд базы 2
из G2; ord_281(2) = 70: 2^70 ≡ 1, 2^35 ≡ −1 (mod 281)). -/
example : x4_T 281 = 70 := by
  native_decide

example : (2 : ZMod 281) ^ 70 = 1 := by
  native_decide

example : (2 : ZMod 281) ^ 35 = -1 := by
  native_decide

/-- Свидетель X(1/281, base 2) = −3; цифры бинарного периода (T = 70). -/
example : x4_X 281 2 = -3 := by
  native_decide

/-- Свидетель S_H(281, 2) = −281 (свёртка: 281·(−3) = 3·(−281)). -/
example : x4_SH 281 2 = -281 := by
  native_decide

/-- Свидетель свёртки (б) для (p, b) = (281, 2): p·X = (b+1)·S_H. -/
example : (281 : ℤ) * x4_X 281 2 = (3 : ℤ) * x4_SH 281 2 := by
  native_decide

/-- Свидетель (p = 281, b = 8): X = −9 (та же подгруппа ⟨2⟩ = ⟨8⟩, S_H = −281). -/
example : x4_X 281 8 = -9 := by
  native_decide

/-- Свидетель (p = 809, b = 10): T = 202; период замыкается: 10^202 ≡ 1 (mod 809). -/
example : x4_T 809 = 202 := by
  native_decide

example : (10 : ZMod 809) ^ 202 = 1 := by
  native_decide

/-- Свидетель X(1/809, base 10) = 77 (DFT-3 k=4: 11·(Re B₁,ψ₈ + Re B₁,ψ₈³)/2 = 11·14/2;
python: Re B₁,ψ₈ = 7, Re B₁,ψ₈³ = 7). -/
example : x4_X 809 10 = 77 := by
  native_decide

/-- Свидетель S_H(809, 10) = 5663 (свёртка: 809·77 = 11·5663). -/
example : x4_SH 809 10 = 5663 := by
  native_decide

/-- Свидетель свёртки (б) для (p, b) = (809, 10): p·X = (b+1)·S_H. -/
example : (809 : ℤ) * x4_X 809 10 = (11 : ℤ) * x4_SH 809 10 := by
  native_decide

/-- Согласование с B2 (x_alt_half.lean): X_k=2 — та же знакопеременная сумма
XAltHalf.xah_X (тот же период (p−1)/2, те же r3_d/r3_r/s3_sgn). -/
example : x4_Xk 2 13 10 = XAltHalf.xah_X 13 10 := by
  native_decide

/-- Согласование: X_k=4 — в точности x4_X (T = (p−1)/4). -/
example : x4_Xk 4 281 2 = x4_X 281 2 := by
  native_decide

end XAltK4


-- ============================================================
-- 8. (СЕКЦИИ 6-8 x_alt_half.lean, порт k=2 → k=4) КОМПЛЕКСНЫЙ ФИНАЛ
-- ============================================================

namespace XAltK4

set_option linter.style.haveILetI false

-- ============================================================
-- 8. k=4 КОМПЛЕКСНЫЙ ФИНАЛ: X = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2
-- (аналог секций 6-8 файла x_alt_half.lean, k=2 → k=4:
--  ψ : MulChar (ZMod p) ℂ, ψ(b) = −1 (ψ|H = (−1)^i), ψ³ тоже: (ψ³)(b) = −1;
--  обе пары «на H вещественны ±1 / вне H чисто мнимы (hψC, hψC3)».)
-- ============================================================

/-- H := {r_i : i < T} ⊆ ZMod p — множество остатков (представители ⟨b⟩; k=4: T = (p−1)/4). -/
def x4_Himg (p b : ℕ) : Finset (ZMod p) :=
  (Finset.range (x4_T p)).image (fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))

/-- S_all := Σ_{a ∈ ZMod p} ψ(a)·(a.val) — полная ψ-сумма (p·B₁,ψ). -/
def x4_Sall (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a : ZMod p, ψ a * (a.val : ℂ)

/-- S_H,ψ := Σ_{a ∈ H} ψ(a)·(a.val) — ψ-сумма по подгруппе ⟨b⟩. -/
def x4_SHimg (p b : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ a ∈ x4_Himg p b, ψ a * (a.val : ℂ)

/-- ψ(r_i) = (−1)^i: значение характера на остатке периода (ψ(b) = −1). -/
lemma x4_psi_class (p b i : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (-1 : ℂ) ^ i :=
  XAltHalf.xah_psi_class p b i ψ hψb

/-- Каст знака: ((sgn i : ℤ) : ℂ) = (−1 : ℂ)^i. -/
lemma x4_sgn_c_cast (i : ℕ) : ((ConvS3Real.s3_sgn i : ℤ) : ℂ) = (-1 : ℂ) ^ i :=
  XAltHalf.xah_sgn_c_cast i

/-- ψ веществен на H = {r_i}: conj(ψ a) = ψ a для a ∈ H (значения ±1). -/
lemma x4_psi_real (p b : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ∀ a : ZMod p, a ∈ x4_Himg p b → starRingEnd ℂ (ψ a) = ψ a := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
  calc
    starRingEnd ℂ (ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p))
        = starRingEnd ℂ ((-1 : ℂ) ^ i) := by rw [x4_psi_class p b i ψ hψb]
    _ = (-1 : ℂ) ^ i := by
          rw [map_pow (starRingEnd ℂ)]
          norm_num
    _ = ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := by rw [x4_psi_class p b i ψ hψb]

/-- **(мост)** S_H,ψ = S_H (в ℂ): ψ-сумма по подгруппе равна знакопеременной
сумме остатков: переиндексация i ↦ r_i (биекция) + ψ(r_i) = (−1)^i. -/
theorem x4_SHimg_eq_SH (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    x4_SHimg p b ψ = (x4_SH p b : ℂ) := by
  unfold x4_SHimg x4_SH
  calc
    (∑ a ∈ x4_Himg p b, ψ a * (a.val : ℂ))
        = ∑ i ∈ Finset.range (x4_T p),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p)
              * (((ConvS3Real.r3_r p b i : ℕ) : ZMod p).val : ℂ) := by
          rw [x4_Himg]
          exact (Finset.sum_image
            (f := fun a : ZMod p => ψ a * (a.val : ℂ))
            (g := fun i : ℕ => (ConvS3Real.r3_r p b i : ZMod p))
            (s := Finset.range (x4_T p))
            (x4_cast_injOn p b hp8 hord))
    _ = ∑ i ∈ Finset.range (x4_T p),
            ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          have hp : 0 < p := (Fact.out : p.Prime).pos
          rw [x4_r_val p b i hp]
    _ = ∑ i ∈ Finset.range (x4_T p),
            ((ConvS3Real.s3_sgn i : ℤ) : ℂ) * ((ConvS3Real.r3_r p b i : ℕ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [x4_psi_class p b i ψ hψb, ← x4_sgn_c_cast i]
    _ = (x4_SH p b : ℂ) := by
          unfold x4_SH
          rw [Int.cast_sum]
          apply Finset.sum_congr rfl
          intro i _hi
          norm_num

/-- Сопряжение полной суммы: conj(Σ ψ(a)·a) = Σ conj(ψ(a))·a. -/
lemma x4_star_sall (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    starRingEnd ℂ (x4_Sall p ψ) = ∑ a : ZMod p, starRingEnd ℂ (ψ a) * (a.val : ℂ) := by
  unfold x4_Sall
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [map_mul (starRingEnd ℂ), Complex.conj_natCast]

/-- **(в)** S_H,ψ = (S_all + conj S_all)/2: на H значения ψ вещественны (±1),
вне H (гипотеза hψC) — чисто мнимы; вещественная часть полной суммы собирается
ровно по подгруппе H = {r_i} (k=4-версия xah_sall_half; T = (p−1)/4). -/
theorem x4_sall_half (p b : ℕ) [Fact p.Prime]
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψC : ∀ a : ZMod p, a ∉ x4_Himg p b → starRingEnd ℂ (ψ a) = -ψ a) :
    x4_SHimg p b ψ = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 := by
  classical
  have hsplit (f : ZMod p → ℂ) :
      (∑ a : ZMod p, f a) =
        (∑ a ∈ x4_Himg p b, f a)
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)), f a := by
    exact XAltHalf.xah_sum_split p (x4_Himg p b) f
  have hS1 : x4_Sall p ψ =
      (∑ a ∈ x4_Himg p b, ψ a * (a.val : ℂ))
        + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
            ψ a * (a.val : ℂ) := by
    unfold x4_Sall
    exact hsplit (fun a : ZMod p => ψ a * (a.val : ℂ))
  have hS2 : starRingEnd ℂ (x4_Sall p ψ) =
      (∑ a ∈ x4_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ))
        + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
            starRingEnd ℂ (ψ a) * (a.val : ℂ) := by
    calc
      starRingEnd ℂ (x4_Sall p ψ) = ∑ a : ZMod p, starRingEnd ℂ (ψ a) * (a.val : ℂ) :=
        x4_star_sall p ψ
      _ = (∑ a ∈ x4_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ))
          + ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
              starRingEnd ℂ (ψ a) * (a.val : ℂ) :=
            hsplit (fun a : ZMod p => starRingEnd ℂ (ψ a) * (a.val : ℂ))
  have hH : (∑ a ∈ x4_Himg p b, starRingEnd ℂ (ψ a) * (a.val : ℂ)) =
      ∑ a ∈ x4_Himg p b, ψ a * (a.val : ℂ) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [x4_psi_real p b ψ hψb a ha]
  have hC : (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
        starRingEnd ℂ (ψ a) * (a.val : ℂ)) =
      -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
          ψ a * (a.val : ℂ)) := by
    calc
      (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
          starRingEnd ℂ (ψ a) * (a.val : ℂ))
          = ∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
              -(ψ a * (a.val : ℂ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            have haC : a ∉ x4_Himg p b := (Finset.mem_filter.mp ha).2
            rw [hψC a haC]
            ring
      _ = -(∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)),
            ψ a * (a.val : ℂ)) := by
            rw [Finset.sum_neg_distrib]
  have hsum : x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ) = 2 * x4_SHimg p b ψ := by
    rw [hS2, hS1, hH, hC]
    rw [show (∑ a ∈ x4_Himg p b, ψ a * (a.val : ℂ)) = x4_SHimg p b ψ by rfl]
    ring
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  calc
    x4_SHimg p b ψ = (2 * x4_SHimg p b ψ) / 2 := by
      field_simp [h2]
    _ = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 := by rw [hsum]

/-- S_all = p·B₁,ψ. -/
lemma x4_sall_eq_p_mul_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    x4_Sall p ψ = (p : ℂ) * x4_B1 p ψ := by
  unfold x4_Sall x4_B1
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]

/-- conj(B₁,ψ) = (1/p)·conj(S_all). -/
lemma x4_conj_B1 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) :
    starRingEnd ℂ (x4_B1 p ψ) = (p : ℂ)⁻¹ * starRingEnd ℂ (x4_Sall p ψ) := by
  unfold x4_B1 x4_Sall
  rw [map_mul (starRingEnd ℂ), Complex.conj_inv, Complex.conj_natCast]

/-- **(а)** Re(S_all ψ) = S_H: вещественная часть полной ψ-суммы равна
знакопеременной сумме остатков S_H (на H значения ψ = ±1 — вещественны, вне H
по hψC чисто мнимы; разбиение суммы по H и дополнению + мост S_H,ψ = S_H).
В ℝ: Complex.re (x4_Sall p ψ) = ((x4_SH p b : ℤ) : ℝ). -/
lemma x4_Re_sall_H (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1)
    (hψC : ∀ a : ZMod p, a ∉ x4_Himg p b → starRingEnd ℂ (ψ a) = -ψ a) :
    Complex.re (x4_Sall p ψ) = ((x4_SH p b : ℤ) : ℝ) := by
  have hhalf : x4_SHimg p b ψ = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 :=
    x4_sall_half p b ψ hψb hψC
  have hSH : x4_SHimg p b ψ = (x4_SH p b : ℂ) := x4_SHimg_eq_SH p b hp8 hord ψ hψb
  have hc : (Complex.re (x4_Sall p ψ) : ℂ) = (x4_SH p b : ℂ) := by
    calc
      (Complex.re (x4_Sall p ψ) : ℂ) = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 := by
        rw [Complex.re_eq_add_conj (x4_Sall p ψ)]
      _ = x4_SHimg p b ψ := by
            rw [hhalf]
      _ = (x4_SH p b : ℂ) := hSH
  have hc2 : (Complex.re (x4_Sall p ψ) : ℂ) = (((x4_SH p b : ℤ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_intCast] at hc
    exact hc
  exact Complex.ofReal_injective hc2

/-- **(г) ФИНАЛ (k=4, DFT-3)**: для четверть-периода 1/p (p ≡ 1 (mod 8),
ord_p(b) = (p−1)/4 = T) и характера ψ порядка 8 с ψ(b) = −1 (значения ψ и ψ³
на H равны ±1, вне H — чисто мнимы: hψC, hψC3):

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2,
    B₁,ψ = (1/p)·Σ_a ψ(a)·a.

Цепочка: p·X = (b+1)·S_H (x4_convolve_int); S_H = S_H,ψ = S_H,ψ³ (x4_SHimg_eq_SH,
ψ³(b) = (−1)³ = −1: ψ³|H = ψ|H = (−1)^i); S_H,ψ = (S_all + conj S_all)/2
(x4_sall_half — то же для ψ³); S_all = p·B₁,ψ; (z + conj z)/2 = Re z
(Complex.re_eq_add_conj). -/
theorem x4_main (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψC : ∀ a : ZMod p, a ∉ x4_Himg p b → starRingEnd ℂ (ψ a) = -ψ a)
    (hψC3 : ∀ a : ZMod p, a ∉ x4_Himg p b → starRingEnd ℂ ((ψ ^ 3) a) = -((ψ ^ 3) a)) :
    (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) *
      (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
  classical
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have h1 : (p : ℂ) * (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) := by
    exact_mod_cast (x4_convolve_int p b hp8 hord)
  have hψb3 : (ψ ^ 3) (b : ZMod p) = -1 := by
    calc
      (ψ ^ 3) (b : ZMod p) = (ψ (b : ZMod p)) ^ 3 := by
        rw [MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0)]
      _ = (-1 : ℂ) ^ 3 := by rw [hψb]
      _ = -1 := by norm_num
  have hSH : x4_SHimg p b ψ = (x4_SH p b : ℂ) := x4_SHimg_eq_SH p b hp8 hord ψ hψb
  have hSH3 : x4_SHimg p b (ψ ^ 3) = (x4_SH p b : ℂ) :=
    x4_SHimg_eq_SH p b hp8 hord (ψ ^ 3) hψb3
  have hhalf : x4_SHimg p b ψ = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 :=
    x4_sall_half p b ψ hψb hψC
  have hhalf3 : x4_SHimg p b (ψ ^ 3) =
      (x4_Sall p (ψ ^ 3) + starRingEnd ℂ (x4_Sall p (ψ ^ 3))) / 2 :=
    x4_sall_half p b (ψ ^ 3) hψb3 hψC3
  have hB (χ : MulChar (ZMod p) ℂ) : x4_Sall p χ = (p : ℂ) * x4_B1 p χ :=
    x4_sall_eq_p_mul_B1 p χ
  have hcs (χ : MulChar (ZMod p) ℂ) :
      starRingEnd ℂ (x4_Sall p χ) = (p : ℂ) * starRingEnd ℂ (x4_B1 p χ) := by
    calc
      starRingEnd ℂ (x4_Sall p χ)
          = (p : ℂ) * ((p : ℂ)⁻¹ * starRingEnd ℂ (x4_Sall p χ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpz, one_mul]
      _ = (p : ℂ) * starRingEnd ℂ (x4_B1 p χ) := by rw [x4_conj_B1 p χ]
  have heq1 : (x4_SH p b : ℂ) =
      (p : ℂ) * ((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2) := by
    calc
      (x4_SH p b : ℂ) = x4_SHimg p b ψ := by rw [← hSH]
      _ = (x4_Sall p ψ + starRingEnd ℂ (x4_Sall p ψ)) / 2 := hhalf
      _ = ((p : ℂ) * x4_B1 p ψ + (p : ℂ) * starRingEnd ℂ (x4_B1 p ψ)) / 2 := by
            rw [hcs ψ, hB ψ]
      _ = (p : ℂ) * ((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2) := by ring
  have heq3 : (x4_SH p b : ℂ) =
      (p : ℂ) * ((x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) := by
    calc
      (x4_SH p b : ℂ) = x4_SHimg p b (ψ ^ 3) := by rw [← hSH3]
      _ = (x4_Sall p (ψ ^ 3) + starRingEnd ℂ (x4_Sall p (ψ ^ 3))) / 2 := hhalf3
      _ = ((p : ℂ) * x4_B1 p (ψ ^ 3) + (p : ℂ) * starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2 := by
            rw [hcs (ψ ^ 3), hB (ψ ^ 3)]
      _ = (p : ℂ) * ((x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) := by ring
  have hpair1 : (x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2 =
      (x4_SH p b : ℂ) / (p : ℂ) := by
    rw [heq1]
    field_simp [hpz]
  have hpair3 : (x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2 =
      (x4_SH p b : ℂ) / (p : ℂ) := by
    rw [heq3]
    field_simp [hpz]
  have hsum2 : (x4_SH p b : ℂ) / (p : ℂ) =
      (((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2
        + (x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) / 2) := by
    rw [hpair1, hpair3]
    field_simp [hpz]
    ring
  have hX1 : (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := by
    calc
      (x4_X p b : ℂ) = (p : ℂ)⁻¹ * ((p : ℂ) * (x4_X p b : ℂ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpz, one_mul]
      _ = (p : ℂ)⁻¹ * (((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ)) := by rw [h1]
      _ = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := by ring
  have hmid : ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) =
      ((b + 1 : ℕ) : ℂ) *
        (((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2
          + (x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) / 2) := by
    calc
      ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ)
          = ((b + 1 : ℕ) : ℂ) * ((x4_SH p b : ℂ) / (p : ℂ)) := by ring
      _ = ((b + 1 : ℕ) : ℂ) *
            (((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2
              + (x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) / 2) := by
            rw [hsum2]
  calc
    (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := hX1
    _ = ((b + 1 : ℕ) : ℂ) *
          (((x4_B1 p ψ + starRingEnd ℂ (x4_B1 p ψ)) / 2
            + (x4_B1 p (ψ ^ 3) + starRingEnd ℂ (x4_B1 p (ψ ^ 3))) / 2) / 2) := hmid
    _ = ((b + 1 : ℕ) : ℂ) *
          (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
          rw [Complex.re_eq_add_conj (x4_B1 p ψ), Complex.re_eq_add_conj (x4_B1 p (ψ ^ 3))]
end XAltK4


-- ============================================================
-- 11. ЧИСТЫЙ ФИНАЛ (k=4, DFT-3): снятие hψC/hψC3 — ПАРА (ψ, ψ³) и Re-структура
-- ============================================================
-- (Добавлено 08.09.2026, задача M3 «чистый финал DFT-3 k=4».)
--
-- МАТЕМАТИКА (сначала python-разбор вкладов, p=281, b=2, g=3, T=70; s нечётно:
-- ψ_s(g) = ζ^s, ζ = e^{2πi/8}; ψ_s(b) = −1 при s·204 ≡ 4 (mod 8) — все s нечётные):
--   C_j := Σ_{k<T} (−1)^k·val(g^{j+4k}),  coset j (j = 0: H = ⟨b⟩):
--     C_0 = −281 = S_H, C_1 = 843, C_2 = 281, C_3 = 281.
--   Re S_all(ψ_s) = C_0 + cos(πs/4)·C_1 + cos(3πs/4)·C_3   (coset c²H: ψ = ±i·(−1)^k
--     — ЧИСТО МНИМ, Re = 0: ψ(c) = ζ^s — корень 8-й степени, НЕ ±i!);
--   Re S_all(ψ_s³) = C_0 + cos(3πs/4)·C_1 + cos(πs/4)·C_3;
--   cos(3πs/4) = −cos(πs/4) ⟹ (ReS(ψ) + ReS(ψ³))/2 = C_0 = S_H = −281   (все s).
--   ПЕР-ЭЛЕМЕНТНАЯ форма (R1, R2):
--     R1 (на H): ψ³(a) = ψ(a) (обе вещественны, ±1: ψ³(b^i) = (−1)^{3i} = (−1)^i);
--     R2 (вне H): Re(ψ³(a)) = −Re(ψ(a))  (на cH ⊔ c³H: Re ζ^{3s} = −Re ζ^s;
--        на c²H: обе части = 0 — значения ±i·(−1)^k чисто мнимы; a = 0: 0 = −0).
--   Старые гипотезы x4_main hψC/hψC3 («conj(ψ a) = −ψ a вне H») НЕВЕРНЫ для
--   настоящих k=4-характеров (нарушения на cH ⊔ c³H: 140/210; выполняются только
--   на c²H) — поэтому x4_sall_half (S_H = Re S_all) для k=4 математически ложен и
--   ЧИСТЫЙ финал должен собираться через ПАРУ: S_H = (Re S_all(ψ) + Re S_all(ψ³))/2.
--   Аналогия hψsq (ψ² = χ₂) для k=4 НЕВОЗМОЖНА: ψ(b) = −1 требует порядка 8
--   (b = g^e, e ≡ 4 (mod 8); характер порядка 4 даёт ψ(b) = 1), а ψ² = χ₂ имел бы
--   порядок 2 — противоречие (численно: ψ² ≠ χ₂ на всех coset'ах вне H).
--   Истинная структурная связка: ψ⁴ = χ₂ (0 нарушений), но вывод R2 на c²H
--   требует теории «QR∖H = c²H и корни» (квартичные вычеты) — вне рамок файла;
--   поэтому ЧЕСТНАЯ минимальная поэлементная гипотеза — R2 (hψR) (аналог hψC:
--   для k=2 hψC был «вне H: Re(ψ a) = 0», для k=4 пара: «вне H:
--   Re(ψ a) + Re(ψ³ a) = 0»). На H обе гипотезы выводятся из hψb (R1, вещественность).
--
-- Сборка (k=4-версия цепочки x4_main):
--   p·X = (b+1)·S_H (x4_convolve_int);
--   (Re S_all(ψ) + Re S_all(ψ³))/2 = S_H (x4_re_pair: R1 на H + R2 вне H + мост
--     x4_SHimg_eq_SH; 0 ∉ H — вне H, ψ(0) = ψ³(0) = 0);
--   Re S_all(χ) = p·Re B₁,χ (x4_sall_re_B1: S_all = p·B₁ + Re-линейность).
-- Итог: x4_main_clean — без hψC/hψC3, с (hψb, hψR). 0 sorry/axiom/admit.
-- ============================================================

namespace XAltK4

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

/-- ψ³(b) = −1 из ψ(b) = −1 ((−1)³ = −1). -/
lemma x4_psi3_neg_one (p b : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    (ψ ^ 3) (b : ZMod p) = -1 := by
  calc
    (ψ ^ 3) (b : ZMod p) = (ψ (b : ZMod p)) ^ 3 := by
      rw [MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0)]
    _ = (-1 : ℂ) ^ 3 := by rw [hψb]
    _ = -1 := by norm_num

/-- ψ³ = ψ на остатках: (ψ³)(r_i) = ψ(r_i) (обе = (−1:ℂ)^i; ψ³(b) = −1). -/
lemma x4_psi3_eq_psi_class (p b i : ℕ) (ψ : MulChar (ZMod p) ℂ)
    (hψb : ψ (b : ZMod p) = -1) :
    (ψ ^ 3) ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = ψ ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) := by
  rw [x4_psi_class p b i (ψ ^ 3) (x4_psi3_neg_one p b ψ hψb)]
  rw [x4_psi_class p b i ψ hψb]

/-- **(R1)** ψ³ = ψ на всём H = {r_i}: ∀ a ∈ H: (ψ³)(a) = ψ(a). -/
lemma x4_psi3_eq_psi_on_H (p b : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1) :
    ∀ a : ZMod p, a ∈ x4_Himg p b → (ψ ^ 3) a = ψ a := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _hi, rfl⟩
  exact x4_psi3_eq_psi_class p b i ψ hψb

/-- z веществен (conj z = z) ⟹ ofReal(Re z) = z. -/
lemma x4_re_eq_self_of_conj {z : ℂ} (hz : starRingEnd ℂ z = z) : (Complex.re z : ℂ) = z := by
  calc
    (Complex.re z : ℂ) = (z + starRingEnd ℂ z) / 2 := by rw [Complex.re_eq_add_conj]
    _ = (z + z) / 2 := by rw [hz]
    _ = z := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      field_simp [h2]
      ring

/-- Re-линейность по натуральному скаляру (в ℂ-кастах):
ofReal(Re(z·r)) = ofReal(Re z)·r. -/
lemma x4_re_mul_nat (z : ℂ) (r : ℕ) :
    (Complex.re (z * (r : ℂ)) : ℂ) = (Complex.re z : ℂ) * (r : ℂ) := by
  have hc : (r : ℂ) = ((r : ℝ) : ℂ) := by rfl
  have hR : (z * (r : ℂ)).re = z.re * (r : ℝ) := by
    rw [Complex.mul_re]
    have hre : ((r : ℂ).re : ℝ) = (r : ℝ) := by rfl
    have him : ((r : ℂ).im : ℝ) = 0 := by rfl
    rw [hre, him]
    ring
  rw [hR, hc, ← Complex.ofReal_mul]

/-- Re-линейность по вещественному скаляру:
ofReal(Re(x·z)) = x·ofReal(Re z). -/
lemma x4_re_mul_real (x : ℝ) (z : ℂ) :
    (Complex.re ((x : ℂ) * z) : ℂ) = (x : ℂ) * (Complex.re z : ℂ) := by
  rw [Complex.mul_re]
  rw [Complex.ofReal_re, Complex.ofReal_im]
  have hz : (0 : ℝ) * z.im = 0 := by ring
  rw [hz]
  rw [sub_zero]
  rw [Complex.ofReal_mul]

/-- Re от конечной суммы = сумма Re (finset-версия, индукция). -/
lemma x4_re_sum_finset {α : Type*} (s : Finset α) (f : α → ℂ) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s' has' ih
    rw [Finset.sum_insert has', Complex.add_re, Finset.sum_insert has', ih]

/-- Re от конечной суммы = сумма Re (Fintype-версия). -/
lemma x4_re_sum_fintype {α : Type*} [Fintype α] (f : α → ℂ) :
    (∑ a : α, f a).re = ∑ a : α, (f a).re := by
  classical
  simpa using x4_re_sum_finset (Finset.univ : Finset α) f

/-- Каст ℝ-суммы в ℂ = сумма кастов (Fintype-версия; через algebraMap —
запись ((∑ a, f a) : ℂ) парсер разворачивает внутрь суммы, поэтому форма с
algebraMap ℝ ℂ обязательна). -/
lemma x4_cast_re_fintype {α : Type*} [Fintype α] (f : α → ℝ) :
    algebraMap ℝ ℂ (∑ a : α, f a) = ∑ a : α, algebraMap ℝ ℂ (f a) := by
  classical
  simpa using map_sum (algebraMap ℝ ℂ) f (Finset.univ : Finset α)

/-- Разложение ofReal(Re S_all(χ)) в поэлементную сумму:
ofReal(Re S_all(χ)) = Σ_a ofReal(Re(χ a))·(a.val). -/
lemma x4_sall_re_expand (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    (Complex.re (x4_Sall p χ) : ℂ) =
      ∑ a : ZMod p, (Complex.re (χ a) : ℂ) * (a.val : ℂ) := by
  classical
  have hre : (x4_Sall p χ).re = ∑ a : ZMod p, (χ a * (a.val : ℂ)).re := by
    unfold x4_Sall
    exact x4_re_sum_fintype (fun a : ZMod p => χ a * (a.val : ℂ))
  calc
    (Complex.re (x4_Sall p χ) : ℂ) = ∑ a : ZMod p, (Complex.re (χ a * (a.val : ℂ)) : ℂ) := by
      exact (congrArg (fun t : ℝ => (t : ℂ)) hre).trans
        (x4_cast_re_fintype (fun a : ZMod p => (χ a * (a.val : ℂ)).re))
    _ = ∑ a : ZMod p, (Complex.re (χ a) : ℂ) * (a.val : ℂ) := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact x4_re_mul_nat (χ a) (a.val)

/-- Пара на H (поэлементно): (ofReal(Re ψ a) + ofReal(Re ψ³ a))·val = 2·(ψ a)·val
(ψ и ψ³ вещественны на H и равны: x4_psi_real + R1). -/
lemma x4_pair_elem_H (p b : ℕ) (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    {a : ZMod p} (ha : a ∈ x4_Himg p b) :
    (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ) =
      (2 : ℂ) * (ψ a * (a.val : ℂ)) := by
  have t1 : (Complex.re ((ψ ^ 3) a) : ℂ) = (ψ ^ 3) a :=
    x4_re_eq_self_of_conj (x4_psi_real p b (ψ ^ 3) (x4_psi3_neg_one p b ψ hψb) a ha)
  have t2 : (Complex.re (ψ a) : ℂ) = ψ a :=
    x4_re_eq_self_of_conj (x4_psi_real p b ψ hψb a ha)
  have t3 : (ψ ^ 3) a = ψ a := x4_psi3_eq_psi_on_H p b ψ hψb a ha
  calc
    (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ)
        = (ψ a) * (a.val : ℂ) + ((ψ ^ 3) a) * (a.val : ℂ) := by rw [t2, t1]
    _ = (ψ a) * (a.val : ℂ) + (ψ a) * (a.val : ℂ) := by rw [t3]
    _ = (2 : ℂ) * (ψ a * (a.val : ℂ)) := by ring

/-- Пара вне H (поэлементно): (ofReal(Re ψ a) + ofReal(Re ψ³ a))·val = 0
(гипотеза hψR: Re(ψ³ a) = −Re(ψ a)). -/
lemma x4_pair_elem_off (p b : ℕ) (ψ : MulChar (ZMod p) ℂ)
    (hψR : ∀ a : ZMod p, a ∉ x4_Himg p b → Complex.re ((ψ ^ 3) a) = -Complex.re (ψ a))
    {a : ZMod p} (ha : a ∉ x4_Himg p b) :
    (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ) = 0 := by
  have h1 : (Complex.re ((ψ ^ 3) a) : ℂ) = -(Complex.re (ψ a) : ℂ) := by
    have hc := congrArg (fun t : ℝ => (t : ℂ)) (hψR a ha)
    simpa using hc
  calc
    (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ)
        = (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (-(Complex.re (ψ a) : ℂ)) * (a.val : ℂ) := by
          rw [h1]
    _ = 0 := by ring

/-- **(ПАРА-тождество, k=4)** (Re S_all(ψ) + Re S_all(ψ³))/2 = S_H:
на H вклады ψ и ψ³ совпадают и вещественны (2·S_H), вне H — Re-части
противоположны (сумма 0). Это k=4-замена утверждения x4_sall_half (которое для
k=4 ложно: Re S_all(ψ) = S_H + V, V ≠ 0; но V(ψ) + V(ψ³) = 0). -/
theorem x4_re_pair (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψR : ∀ a : ZMod p, a ∉ x4_Himg p b → Complex.re ((ψ ^ 3) a) = -Complex.re (ψ a)) :
    (Complex.re (x4_Sall p ψ) : ℂ) + (Complex.re (x4_Sall p (ψ ^ 3)) : ℂ) =
      (2 : ℂ) * (x4_SH p b : ℂ) := by
  classical
  have h1ψ := x4_sall_re_expand p ψ
  have h1ψ3 := x4_sall_re_expand p (ψ ^ 3)
  let S : ZMod p → ℂ := fun a =>
    (Complex.re (ψ a) : ℂ) * (a.val : ℂ) + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ)
  have hzero : ((Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)).sum S) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    have ha' : a ∉ x4_Himg p b := (Finset.mem_filter.mp ha).2
    exact x4_pair_elem_off p b ψ hψR ha'
  have hHsum : (x4_Himg p b).sum S = (2 : ℂ) * x4_SHimg p b ψ := by
    calc
      (x4_Himg p b).sum S = (x4_Himg p b).sum (fun a => (2 : ℂ) * (ψ a * (a.val : ℂ))) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact x4_pair_elem_H p b ψ hψb ha
      _ = (2 : ℂ) * ((x4_Himg p b).sum fun a => ψ a * (a.val : ℂ)) := by
            exact (Finset.mul_sum (x4_Himg p b) (fun a : ZMod p => ψ a * (a.val : ℂ))
              (2 : ℂ)).symm
      _ = (2 : ℂ) * x4_SHimg p b ψ := by rfl
  calc
    (Complex.re (x4_Sall p ψ) : ℂ) + (Complex.re (x4_Sall p (ψ ^ 3)) : ℂ)
        = (∑ a : ZMod p, (Complex.re (ψ a) : ℂ) * (a.val : ℂ))
            + (∑ a : ZMod p, (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ)) := by
            rw [h1ψ, h1ψ3]
    _ = ∑ a : ZMod p, ((Complex.re (ψ a) : ℂ) * (a.val : ℂ)
            + (Complex.re ((ψ ^ 3) a) : ℂ) * (a.val : ℂ)) := by
            rw [Finset.sum_add_distrib]
    _ = (∑ a ∈ x4_Himg p b, S a)
          + (∑ a ∈ (Finset.univ.filter (fun a : ZMod p => a ∉ x4_Himg p b)), S a) := by
          rw [XAltHalf.xah_sum_split p (x4_Himg p b) S]
    _ = (∑ a ∈ x4_Himg p b, S a) + 0 := by rw [hzero]
    _ = (2 : ℂ) * x4_SHimg p b ψ := by rw [hHsum, add_zero]
    _ = (2 : ℂ) * (x4_SH p b : ℂ) := by rw [x4_SHimg_eq_SH p b hp8 hord ψ hψb]

/-- ofReal(Re S_all(χ)) = p·ofReal(Re B₁,χ): Re(S_all) = Re(p·B₁) = p·Re(B₁)
(S_all = p·B₁, p — вещественный скаляр). -/
lemma x4_sall_re_B1 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    (Complex.re (x4_Sall p χ) : ℂ) = (p : ℂ) * (Complex.re (x4_B1 p χ) : ℂ) := by
  have hs := x4_sall_eq_p_mul_B1 p χ
  have hc : (p : ℂ) = ((p : ℝ) : ℂ) := by rfl
  calc
    (Complex.re (x4_Sall p χ) : ℂ) = (Complex.re ((p : ℂ) * x4_B1 p χ) : ℂ) := by
      rw [← hs]
    _ = (Complex.re (((p : ℝ) : ℂ) * x4_B1 p χ) : ℂ) := by rw [hc]
    _ = ((p : ℝ) : ℂ) * (Complex.re (x4_B1 p χ) : ℂ) := by
          exact x4_re_mul_real (p : ℝ) (x4_B1 p χ)
    _ = (p : ℂ) * (Complex.re (x4_B1 p χ) : ℂ) := by rw [hc]

/-- **(ЧИСТЫЙ ФИНАЛ, k=4, DFT-3)**: для четверть-периода 1/p (p ≡ 1 (mod 8),
ord_p(b) = (p−1)/4 = T) и характера ψ с ψ(b) = −1 (порядок 8; ψ³(b) = −1 тоже),
вне H — Re-антисимметрия пары (ψ, ψ³) (hψR):

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2,
    B₁,ψ = (1/p)·Σ_a ψ(a)·a.

Цепочка: p·X = (b+1)·S_H (x4_convolve_int); S_H = (Re S_all(ψ) + Re S_all(ψ³))/2
(x4_re_pair: R1 на H — из hψb, R2 вне H — hψR); Re S_all(χ) = p·Re B₁,χ
(x4_sall_re_B1). Гипотезы hψC/hψC3 из x4_main сняты (для k=4 они ложны). -/
theorem x4_main_clean (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4)
    (ψ : MulChar (ZMod p) ℂ) (hψb : ψ (b : ZMod p) = -1)
    (hψR : ∀ a : ZMod p, a ∉ x4_Himg p b → Complex.re ((ψ ^ 3) a) = -Complex.re (ψ a)) :
    (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) *
      (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
  classical
  have hpz : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have h1 : (p : ℂ) * (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) := by
    exact_mod_cast (x4_convolve_int p b hp8 hord)
  have hpair : (p : ℂ) * ((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) =
      (2 : ℂ) * (x4_SH p b : ℂ) := by
    calc
      (p : ℂ) * ((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ))
          = (p : ℂ) * (Complex.re (x4_B1 p ψ) : ℂ)
              + (p : ℂ) * (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ) := by ring
      _ = (Complex.re (x4_Sall p ψ) : ℂ) + (Complex.re (x4_Sall p (ψ ^ 3)) : ℂ) := by
            rw [← x4_sall_re_B1 p ψ, ← x4_sall_re_B1 p (ψ ^ 3)]
      _ = (2 : ℂ) * (x4_SH p b : ℂ) := x4_re_pair p b hp8 hord ψ hψb hψR
  have hX1 : (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := by
    calc
      (x4_X p b : ℂ) = (p : ℂ)⁻¹ * ((p : ℂ) * (x4_X p b : ℂ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpz, one_mul]
      _ = (p : ℂ)⁻¹ * (((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ)) := by rw [h1]
      _ = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := by ring
  have hA : (p : ℂ) *
      (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) =
      (x4_SH p b : ℂ) := by
    calc
      (p : ℂ) * (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2)
          = ((p : ℂ) * ((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ))) / 2 := by
            ring
      _ = ((2 : ℂ) * (x4_SH p b : ℂ)) / 2 := by rw [hpair]
      _ = (x4_SH p b : ℂ) := by
            have h2 : (2 : ℂ) ≠ 0 := by norm_num
            field_simp [h2]
  have hdiv : ((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2 =
      (x4_SH p b : ℂ) / (p : ℂ) := by
    apply mul_left_cancel₀ hpz
    rw [hA]
    field_simp [hpz]
  have hmid : ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) =
      ((b + 1 : ℕ) : ℂ) *
        (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
    calc
      ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ)
          = ((b + 1 : ℕ) : ℂ) * ((x4_SH p b : ℂ) / (p : ℂ)) := by ring
      _ = ((b + 1 : ℕ) : ℂ) *
            (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
            rw [hdiv]
  calc
    (x4_X p b : ℂ) = ((b + 1 : ℕ) : ℂ) * (x4_SH p b : ℂ) / (p : ℂ) := hX1
    _ = ((b + 1 : ℕ) : ℂ) *
          (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := hmid
end XAltK4

-- ============================================================
-- 12. СУЩЕСТВОВАНИЕ ψ₈ И БЕЗУСЛОВНЫЙ ФИНАЛ DFT-3 k=4
--    (сняты гипотезы hψb/hψR из x4_main_clean)
-- ============================================================
-- (Добавлено 08.09.2026, задача M3 «существование ψ₈ и безусловный финал k=4».)
--
-- МАТЕМАТИКА. p ≡ 1 (mod 8) (простое), четверть-рептенд: orderOf (b : ZMod p) =
-- T = (p−1)/4 = 2·q, q := (p−1)/8. Шаги:
--   (1) Существование характера ψ порядка 8: 8 ∣ p−1 (p ≡ 1 mod 8), и
--       ζ₈ = exp(2πI/8) примитивный: MulChar.exists_mulChar_orderOf
--       (x4e_exists_order8). Для ЛЮБОГО такого ψ (orderOf ψ = 8):
--   (2) (ψg)⁴ = −1 для генератора g группы (ZMod p)ˣ: ψ⁸ = 1 и ψ⁴ ≠ 1
--       (порядок 8), характеры равны, если равны на генераторе
--       (MulChar.eq_iff) ⟹ (ψg)⁸ = 1, (ψg)⁴ ≠ 1 ⟹ (ψg)⁴ = −1
--       (x4e_gen_val_pow4_neg).
--   (3) b^q = −1 (b^{T/2}: порядок b = T = 2q; единственный элемент порядка
--       2 в поле — −1): x4e_b_pow_octant; g^{(p−1)/2} = g^{4q} = −1
--       (порядок g = p−1): x4e_gen_pow_half.
--   (4) ψ(b) = −1: b = g^e (e < p−1); b^q = −1 = g^{4q} ⟹ e·q ≡ 4q
--       (mod 8q) ⟹ e ≡ 4 (mod 8) ⟹ ψ(b) = (ψg)^e = (ψg)^4·1^k = −1
--       (x4e_psi_b_neg_one).
--   (5) Ядро ψ² = H (x4e_sq_one_mem_Himg): (ψ a)² = 1, a ≠ 0 ⟹ a ∈ H
--       (a = g^t: ((ψg)²)^t = 1 ⟹ 4 | t (x4e_sq_pow4_dvd) ⟹ t = 4j;
--       b = g^e = g^{4e₂}, gcd(e₂, 2q) = 1 (x4e_exp_decomp: из
--       orderOf (g^e) = 2q) ⟹ e₂·i ≡ j (mod 2q) разрешимо
--       (ZMod.unitOfCoprime) ⟹ a = g^{4j} = b^i ∈ H).
--   (6) hψR (пара вне H): a ∉ H, a ≠ 0 ⟹ z := ψa: z⁸ = 1 (порядок 8) и
--       z² ≠ 1 (ядро ψ² = H) ⟹ Re(z³) = −Re z (x4e_re_pow3_neg:
--       z⁸=1 ⟹ conj z = z⁷ (x4e_star_eq_pow7_of_pow8); (z²−1)·(1+z²+z⁴+z⁶)
--       = z⁸−1 и z² ≠ 1 ⟹ z+z³+z⁵+z⁷ = 0; z²¹ = z⁵ (z¹⁶ = (z⁸)² = 1));
--       a = 0 (вне H): ψ 0 = 0. Итог x4e_hpsiR.
--   (7) ИТОГ x4e_exists_formula: ∃ ψ (порядка 8), формула
--       X = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2 — пересборка x4_main_clean
--       (секция 11): все гипотезы о ψ сняты.
-- 0 sorry/axiom/admit. Только полные имена. См. x_alt_k3.lean секция 12
-- (xah3e_* — k=3-образец) и x_alt_half.lean секция 11 (xah_exists_formula).
-- ============================================================

namespace XAltK4

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

-- ---------- 12.1 арифметика: p ≡ 1 (mod 8) ----------

/-- p % 8 = 1 (простое) ⟹ 9 ≤ p. -/
lemma x4e_nine_le (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 9 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- q := (p−1)/8 > 0. -/
lemma x4e_qpos (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : 0 < (p - 1) / 8 := by
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

/-- (p−1)/2 = 4·q: «половина» p−1 — учетверённый q. -/
lemma x4e_half_four_q (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (p - 1) / 2 = 4 * ((p - 1) / 8) := by
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

/-- (p−1)/4 = 2·q: T — удвоенный q. -/
lemma x4e_quarter_two_q (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    (p - 1) / 4 = 2 * ((p - 1) / 8) := by
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

/-- p−1 = 8·q. -/
lemma x4e_pred_eight_q (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    p - 1 = 8 * ((p - 1) / 8) := by
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

/-- (p−1)/2 < p−1. -/
lemma x4e_half_lt_pred (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) : (p - 1) / 2 < p - 1 := by
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

/-- 8 ∣ p−1 (для exists_mulChar_orderOf). -/
lemma x4e_eight_dvd_pred (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    8 ∣ p - 1 := by
  refine ⟨(p - 1) / 8, ?_⟩
  have hp9 : 9 ≤ p := x4e_nine_le p hp8
  omega

-- ---------- 12.2 генератор группы единиц (ZMod p)ˣ ----------

/-- Порядок генератора g (в группе единиц) равен p−1. -/
lemma x4e_gen_order (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg]
  rw [Nat.card_eq_fintype_card]
  exact ZMod.card_units p

/-- Порядок (g : ZMod p) в моноиде поля равен p−1. -/
lemma x4e_gen_order_monoid (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) : orderOf (g : ZMod p) = p - 1 := by
  rw [orderOf_units]
  exact x4e_gen_order p hg

/-- y² = 1, y ≠ 1 ⟹ y = −1 в ZMod p (p простое). -/
lemma x4e_zmod_neg_one_of_sq_one_ne_one (p : ℕ) [Fact p.Prime] {y : ZMod p}
    (hy2 : y ^ 2 = 1) (hyne : y ≠ 1) : y = -1 := by
  rcases sq_eq_one_iff.mp hy2 with h1 | hneg1
  · exact False.elim (hyne h1)
  · exact hneg1

/-- (g : ZMod p)^{(p−1)/2} = −1: единственный элемент порядка 2 в поле — −1. -/
lemma x4e_gen_pow_half (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (g : ZMod p) ^ ((p - 1) / 2) = -1 := by
  let y : ZMod p := (g : ZMod p) ^ ((p - 1) / 2)
  have hgm : orderOf (g : ZMod p) = p - 1 := x4e_gen_order_monoid p hg
  have hy2 : y ^ 2 = 1 := by
    calc
      y ^ 2 = (g : ZMod p) ^ (((p - 1) / 2) * 2) := by
        simp [y, pow_mul]
      _ = (g : ZMod p) ^ (p - 1) := by
        congr 1
        have hp9 : 9 ≤ p := x4e_nine_le p hp8
        omega
      _ = 1 := by
        simpa [hgm] using (pow_orderOf_eq_one (x := (g : ZMod p)))
  have hyne : y ≠ 1 := by
    intro h1
    have hd : orderOf (g : ZMod p) ∣ (p - 1) / 2 := by
      exact (orderOf_dvd_iff_pow_eq_one (x := (g : ZMod p))).mpr (by simpa [y] using h1)
    rw [hgm] at hd
    have hqpos : 0 < (p - 1) / 2 := by
      have hp9 : 9 ≤ p := x4e_nine_le p hp8
      omega
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd hqpos hd
    have hlt : (p - 1) / 2 < p - 1 := x4e_half_lt_pred p hp8
    omega
  exact x4e_zmod_neg_one_of_sq_one_ne_one p hy2 hyne

-- ---------- 12.3 четверть-рептенд b: b^q = −1 ----------

/-- b^{(p−1)/8} = −1 (b^{T/2} = −1, T/2 = (p−1)/8: порядок b = T = 2q). -/
lemma x4e_b_pow_octant (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    (b : ZMod p) ^ ((p - 1) / 8) = -1 := by
  let q : ℕ := (p - 1) / 8
  let y : ZMod p := (b : ZMod p) ^ q
  have hy2 : y ^ 2 = 1 := by
    calc
      y ^ 2 = (b : ZMod p) ^ (q * 2) := by
        simp [y, pow_mul]
      _ = (b : ZMod p) ^ ((p - 1) / 4) := by
        congr 1
        have hp9 : 9 ≤ p := x4e_nine_le p hp8
        omega
      _ = 1 := by
        simpa [x4_T] using (x4_pow_order p b hord)
  have hyne : y ≠ 1 := by
    intro h1
    have hd : orderOf (b : ZMod p) ∣ q := by
      exact (orderOf_dvd_iff_pow_eq_one (x := (b : ZMod p))).mpr (by simpa [y] using h1)
    rw [hord] at hd
    have hqpos : 0 < q := by
      dsimp [q]
      exact x4e_qpos p hp8
    have hle : (p - 1) / 4 ≤ q := Nat.le_of_dvd hqpos hd
    have hlt : q < (p - 1) / 4 := by
      dsimp [q]
      have hp9 : 9 ≤ p := x4e_nine_le p hp8
      omega
    omega
  exact x4e_zmod_neg_one_of_sq_one_ne_one p hy2 hyne

-- ---------- 12.4 порядок-8 характер ψ: базовые факты ----------

/-- **(1) Существование ψ порядка 8**: 8 ∣ p−1 (p ≡ 1 mod 8),
ζ₈ = exp(2πI/8) — примитивный корень: MulChar.exists_mulChar_orderOf. -/
theorem x4e_exists_order8 (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) :
    ∃ ψ : MulChar (ZMod p) ℂ, orderOf ψ = 8 := by
  have hcard : 8 ∣ Fintype.card (ZMod p) - 1 := by
    simpa [ZMod.card] using x4e_eight_dvd_pred p hp8
  simpa using (MulChar.exists_mulChar_orderOf (F := ZMod p) (R := ℂ) (n := 8)
    hcard (Complex.isPrimitiveRoot_exp 8 (by norm_num : (8 : ℕ) ≠ 0)))

/-- orderOf ψ = 8 ⟹ ψ⁸ = 1. -/
lemma x4e_order8_pow8 (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ) (hord8 : orderOf ψ = 8) :
    ψ ^ 8 = 1 := by
  simpa [hord8] using (pow_orderOf_eq_one (x := ψ))

/-- orderOf ψ = 8 ⟹ ψ⁴ ≠ 1. -/
lemma x4e_order8_pow4_ne (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hord8 : orderOf ψ = 8) : ψ ^ 4 ≠ 1 := by
  intro hsq
  have hd : orderOf ψ ∣ 4 := (orderOf_dvd_iff_pow_eq_one (x := ψ)).mpr hsq
  rw [hord8] at hd
  norm_num at hd

/-- Значение порядка-8 характера на единице u: (ψ u)⁸ = 1. -/
lemma x4e_value_pow8 (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (ψ : MulChar (ZMod p) ℂ)
    (hord8 : orderOf ψ = 8) : (ψ (u : ZMod p)) ^ 8 = 1 := by
  calc
    (ψ (u : ZMod p)) ^ 8 = (ψ ^ 8) (u : ZMod p) :=
      (MulChar.pow_apply' ψ (by norm_num : (8 : ℕ) ≠ 0) (u : ZMod p)).symm
    _ = 1 := by
      rw [x4e_order8_pow8 p ψ hord8]
      simp

/-- (ψg)⁴ ≠ 1 для генератора g: иначе ψ⁴ = 1 (равенство на генераторе),
а orderOf ψ = 8 исключает ψ⁴ = 1. -/
lemma x4e_gen_val_pow4_ne (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hord8 : orderOf ψ = 8) : (ψ (g : ZMod p)) ^ 4 ≠ 1 := by
  intro h1
  have hg1 : (ψ ^ 4) (g : ZMod p) = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by
    calc
      (ψ ^ 4) (g : ZMod p) = (ψ (g : ZMod p)) ^ 4 :=
        MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0) (g : ZMod p)
      _ = (1 : MulChar (ZMod p) ℂ) (g : ZMod p) := by rw [h1]; simp
  exact (x4e_order8_pow4_ne p ψ hord8)
    ((MulChar.eq_iff (R := ZMod p) (R' := ℂ) hg (ψ ^ 4) (1 : MulChar (ZMod p) ℂ)).mpr hg1)

/-- (ψg)⁴ = −1: ((ψg)⁴)² = (ψg)⁸ = 1, (ψg)⁴ ≠ 1. -/
lemma x4e_gen_val_pow4_neg (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (ψ : MulChar (ZMod p) ℂ)
    (hord8 : orderOf ψ = 8) : (ψ (g : ZMod p)) ^ 4 = -1 := by
  have hz8 : (ψ (g : ZMod p)) ^ 8 = 1 := x4e_value_pow8 p g ψ hord8
  have hzz : ((ψ (g : ZMod p)) ^ 4) ^ 2 = 1 := by
    calc
      ((ψ (g : ZMod p)) ^ 4) ^ 2 = (ψ (g : ZMod p)) ^ (4 * 2) := by rw [pow_mul]
      _ = (ψ (g : ZMod p)) ^ 8 := by norm_num
      _ = 1 := hz8
  rcases sq_eq_one_iff.mp hzz with h1 | hneg1
  · exfalso
    exact (x4e_gen_val_pow4_ne p hg ψ hord8) h1
  · exact hneg1

/-- x^m = 1 ⟹ x^n = x^(n % m) (редукция показателя по модулю). -/
lemma x4e_pow_mod {M : Type*} [Monoid M] (x : M) {m n : ℕ} (_hm : 0 < m)
    (h : x ^ m = 1) : x ^ n = x ^ (n % m) := by
  have hdm := Nat.div_add_mod n m
  calc
    x ^ n = x ^ (m * (n / m) + n % m) := by
      congr 1
      omega
    _ = x ^ (m * (n / m)) * x ^ (n % m) := by rw [pow_add]
    _ = (x ^ m) ^ (n / m) * x ^ (n % m) := by rw [pow_mul]
    _ = x ^ (n % m) := by rw [h]; simp

/-- (z²)^t = 1, z⁸ = 1, z⁴ ≠ 1 ⟹ 4 ∣ t (z² — примитивный корень 4-й степени
из 1: (z²)⁴ = z⁸ = 1, (z²)² = z⁴ ≠ 1, z² ≠ 1). -/
lemma x4e_sq_pow4_dvd {z : ℂ} (hz8 : z ^ 8 = 1) (hz4 : z ^ 4 ≠ 1) (t : ℕ)
    (ht1 : (z ^ 2) ^ t = 1) : 4 ∣ t := by
  have hw4 : (z ^ 2) ^ 4 = 1 := by
    calc (z ^ 2) ^ 4 = z ^ 8 := by ring
    _ = 1 := hz8
  have hw1 : z ^ 2 ≠ 1 := by
    intro h1
    apply hz4
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h1]; norm_num
  have hw2 : (z ^ 2) ^ 2 ≠ 1 := by
    intro h1
    apply hz4
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
    _ = 1 := h1
  have hmod : (z ^ 2) ^ t = (z ^ 2) ^ (t % 4) := x4e_pow_mod (z ^ 2) (by norm_num : 0 < 4) hw4
  have hmod1 : (z ^ 2) ^ (t % 4) = 1 := by
    rwa [hmod] at ht1
  have hcases : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact ⟨t / 4, by omega⟩
  · exfalso
    rw [h1] at hmod1
    exact hw1 (by simpa using hmod1)
  · exfalso
    rw [h2] at hmod1
    exact hw2 (by simpa using hmod1)
  · exfalso
    rw [h3] at hmod1
    have hw3 : (z ^ 2) ^ 3 = 1 := by simpa using hmod1
    have hz2 : z ^ 2 = 1 := by
      calc
        z ^ 2 = (z ^ 2) * 1 := by rw [mul_one]
        _ = (z ^ 2) * (z ^ 2) ^ 3 := by rw [hw3]
        _ = (z ^ 2) ^ 4 := by ring
        _ = 1 := hw4
    exact hw1 hz2

-- ---------- 12.5 ψ(b) = −1 (из orderOf ψ = 8) ----------

/-- Порядок единицы u = mk0 b равен порядку (b : ZMod p). -/
lemma x4e_unit_order (p b : ℕ) [Fact p.Prime] (hb0 : (b : ZMod p) ≠ 0) :
    orderOf (Units.mk0 (b : ZMod p) hb0) = orderOf (b : ZMod p) := by
  have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective
    (Units.mk0 (b : ZMod p) hb0)).symm
  simpa using h1

/-- **(4) ψ(b) = −1**: b = g^e (e < p−1); b^q = −1 = g^{4q} ⟹
e·q ≡ 4q (mod 8q) ⟹ e ≡ 4 (mod 8) ⟹ ψ(b) = (ψg)^e = (ψg)^4·((ψg)^8)^k = −1. -/
theorem x4e_psi_b_neg_one (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {ψ : MulChar (ZMod p) ℂ}
    (hord8 : orderOf ψ = 8) : ψ (b : ZMod p) = -1 := by
  classical
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hb0 : (b : ZMod p) ≠ 0 := x4_g_ne_zero p b hp8 hord
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) hb0
  have hgm : orderOf g = p - 1 := x4e_gen_order p hg
  have hgmo : orderOf (g : ZMod p) = p - 1 := by
    rw [orderOf_units]
    exact hgm
  have hu0 : orderOf u = orderOf (b : ZMod p) := by
    have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).symm
    simpa [u] using h1
  have hu_o : orderOf u = (p - 1) / 4 := by
    simpa [hu0, hord]
  have hgu : u ∈ Subgroup.zpowers g := hg u
  have hmem : u ∈ (Finset.range (orderOf g)).image (fun e : ℕ => g ^ e) :=
    (mem_zpowers_iff_mem_range_orderOf (x := g) (y := u)).mp hgu
  rcases Finset.mem_image.mp hmem with ⟨e, he, hge⟩
  have hbc : (b : ZMod p) = (g : ZMod p) ^ e := by
    have hval := congrArg Units.val hge
    calc
      (b : ZMod p) = (u : ZMod p) := rfl
      _ = ((g ^ e : (ZMod p)ˣ) : ZMod p) := hval.symm
      _ = (g : ZMod p) ^ e := by rw [Units.val_pow_eq_pow_val]
  have hbq : (b : ZMod p) ^ ((p - 1) / 8) = -1 := x4e_b_pow_octant p b hp8 hord
  have hgmhalf : (g : ZMod p) ^ ((p - 1) / 2) = -1 := x4e_gen_pow_half p hp8 hg
  have huq : u ^ ((p - 1) / 8) = g ^ ((p - 1) / 2) := by
    apply Units.val_injective
    calc
      ((u ^ ((p - 1) / 8) : (ZMod p)ˣ) : ZMod p)
          = (b : ZMod p) ^ ((p - 1) / 8) := by rw [Units.val_pow_eq_pow_val]; rfl
      _ = -1 := hbq
      _ = (g : ZMod p) ^ ((p - 1) / 2) := hgmhalf.symm
      _ = ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) := by
            rw [Units.val_pow_eq_pow_val]
  have heqpow : g ^ (e * ((p - 1) / 8)) = g ^ ((p - 1) / 2) := by
    calc
      g ^ (e * ((p - 1) / 8)) = (g ^ e) ^ ((p - 1) / 8) := by rw [pow_mul]
      _ = u ^ ((p - 1) / 8) := by rw [hge]
      _ = g ^ ((p - 1) / 2) := huq
  have hcong0 : e * ((p - 1) / 8) ≡ (p - 1) / 2 [MOD orderOf g] := by
    exact (pow_eq_pow_iff_modEq (x := g) (n := e * ((p - 1) / 8)) (m := (p - 1) / 2)).mp heqpow
  have hcong1 : e * ((p - 1) / 8) ≡ 4 * ((p - 1) / 8) [MOD 8 * ((p - 1) / 8)] := by
    have hog8 : orderOf g = 8 * ((p - 1) / 8) := by
      rw [hgm]
      exact x4e_pred_eight_q p hp8
    have hA : e * ((p - 1) / 8) ≡ (p - 1) / 2 [MOD 8 * ((p - 1) / 8)] := by
      rw [hog8] at hcong0
      exact hcong0
    have hB : (p - 1) / 2 = 4 * ((p - 1) / 8) := x4e_half_four_q p hp8
    rw [hB] at hA
    exact hA
  have hqne : (p - 1) / 8 ≠ 0 := by
    have hp9 : 9 ≤ p := x4e_nine_le p hp8
    omega
  have hcong2 : e ≡ 4 [MOD 8] := by
    exact Nat.ModEq.mul_left_cancel' hqne (by simpa [mul_comm] using hcong1)
  have hem : e % 8 = 4 := by
    unfold Nat.ModEq at hcong2
    simpa using hcong2
  have he4 : e = 8 * (e / 8) + 4 := by
    have hdm := (Nat.div_add_mod e 8).symm
    omega
  have hz8 : (ψ (g : ZMod p)) ^ 8 = 1 := x4e_value_pow8 p g ψ hord8
  have hz4 : (ψ (g : ZMod p)) ^ 4 = -1 := x4e_gen_val_pow4_neg p hg ψ hord8
  calc
    ψ (b : ZMod p) = ψ ((g : ZMod p) ^ e) := by rw [← hbc]
    _ = (ψ (g : ZMod p)) ^ e := map_pow ψ (g : ZMod p) e
    _ = -1 := by
      rw [he4, pow_add, pow_mul, hz8, hz4]
      norm_num


-- ============================================================
-- 12.6 ЯДРО ψ² = H: exp-разложение e = 4·e₂ И РЕШЕНИЕ e₂·i ≡ j (mod 2q)
-- ============================================================

/-- Разложение показателя: u = g^e порядка (p−1)/4, порядок g = p−1, p ≡ 1 mod 8
⟹ e = 4·e₂ с gcd(e₂, 2·q) = 1 (e₂ := e/4 взаимно прост с 2·((p−1)/8)). -/
lemma x4e_exp_decomp (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1) {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) {e : ℕ}
    (he : e ≠ 0) (heord : orderOf (g ^ e) = (p - 1) / 4) :
    ∃ e₂ : ℕ, e = 4 * e₂ ∧ Nat.Coprime e₂ (2 * ((p - 1) / 8)) := by
  have hA : (p - 1) / 4 = 2 * ((p - 1) / 8) := x4e_quarter_two_q p hp8
  have hgm : orderOf g = p - 1 := x4e_gen_order p hg
  have heord' : orderOf (g ^ e) = 2 * ((p - 1) / 8) := by
    simpa [hA] using heord
  have hpoword : orderOf (g ^ e) = orderOf g / (orderOf g).gcd e := orderOf_pow' g he
  have hdiv : (p - 1) / (p - 1).gcd e = 2 * ((p - 1) / 8) := by
    rw [hgm] at hpoword
    rwa [hpoword] at heord'
  have hdvd : (p - 1).gcd e ∣ p - 1 := Nat.gcd_dvd_left (p - 1) e
  have hmul : (p - 1) / (p - 1).gcd e * (p - 1).gcd e = p - 1 := Nat.div_mul_cancel hdvd
  have h1 : 2 * ((p - 1) / 8) * (p - 1).gcd e = p - 1 := by
    rwa [hdiv] at hmul
  have h2 : 2 * ((p - 1) / 8) * 4 = p - 1 := by
    have hp9 : 9 ≤ p := x4e_nine_le p hp8
    omega
  have hmul' : 2 * ((p - 1) / 8) * (p - 1).gcd e = 2 * ((p - 1) / 8) * 4 := by
    rw [h1, h2]
  have hgcd4 : (p - 1).gcd e = 4 := by
    exact Nat.mul_left_cancel (by
      have hp9 : 9 ≤ p := x4e_nine_le p hp8
      omega : 0 < 2 * ((p - 1) / 8)) hmul'
  have hg4 : (p - 1).gcd e ∣ e := Nat.gcd_dvd_right (p - 1) e
  have h4e : 4 ∣ e := by
    rwa [hgcd4] at hg4
  have he4 : e = 4 * (e / 4) := by
    have hdm := Nat.div_mul_cancel h4e
    calc
      e = (e / 4) * 4 := hdm.symm
      _ = 4 * (e / 4) := by rw [Nat.mul_comm]
  have hgcd1' : 4 * ((2 * ((p - 1) / 8)).gcd (e / 4)) = 4 := by
    calc
      4 * ((2 * ((p - 1) / 8)).gcd (e / 4))
          = (4 * (2 * ((p - 1) / 8))).gcd (4 * (e / 4)) :=
            (Nat.gcd_mul_left 4 (2 * ((p - 1) / 8)) (e / 4)).symm
      _ = (8 * ((p - 1) / 8)).gcd e := by
            rw [show 4 * (2 * ((p - 1) / 8)) = 8 * ((p - 1) / 8) by ring, ← he4]
      _ = (p - 1).gcd e := by rw [← x4e_pred_eight_q p hp8]
      _ = 4 := hgcd4
  have hgcd1 : (2 * ((p - 1) / 8)).gcd (e / 4) = 1 := by
    exact Nat.mul_left_cancel (by norm_num : 0 < 4) (by simpa using hgcd1')
  refine ⟨e / 4, he4, ?_⟩
  exact (Nat.coprime_iff_gcd_eq_one.mpr (by simpa [Nat.gcd_comm] using hgcd1))

/-- **(5) Ядро ψ² = H**: (ψ a)² = 1, a ≠ 0 ⟹ a ∈ H = ⟨b⟩ (x4_Himg).
a = g^t: (ψ a)² = (ψg)^{2t} = 1 ⟹ 4 ∣ t (x4e_sq_pow4_dvd) ⟹ t = 4j;
b = g^e = g^{4e₂}, gcd(e₂, 2q) = 1 (x4e_exp_decomp) ⟹ e₂·i ≡ j (mod 2q)
разрешимо (ZMod.unitOfCoprime: i < 2q) ⟹ (b)^i = g^{e·i} = g^{4j} = a. -/
lemma x4e_sq_one_mem_Himg (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {ψ : MulChar (ZMod p) ℂ}
    (hord8 : orderOf ψ = 8) {a : ZMod p} (ha0 : a ≠ 0) (hsq : (ψ a) ^ 2 = 1) :
    a ∈ x4_Himg p b := by
  classical
  have hb0 : (b : ZMod p) ≠ 0 := x4_g_ne_zero p b hp8 hord
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  let u : (ZMod p)ˣ := Units.mk0 (b : ZMod p) hb0
  let v : (ZMod p)ˣ := Units.mk0 a ha0
  have hmemu : u ∈ (Finset.range (orderOf g)).image (fun e : ℕ => g ^ e) :=
    (mem_zpowers_iff_mem_range_orderOf (x := g) (y := u)).mp (hg u)
  rcases Finset.mem_image.mp hmemu with ⟨e, he, hge⟩
  have hmemv : v ∈ (Finset.range (orderOf g)).image (fun t : ℕ => g ^ t) :=
    (mem_zpowers_iff_mem_range_orderOf (x := g) (y := v)).mp (hg v)
  rcases Finset.mem_image.mp hmemv with ⟨t, ht, hgt⟩
  -- 4 ∣ t из (ψa)² = 1
  have hzt : ((ψ (g : ZMod p)) ^ 2) ^ t = 1 := by
    have hav : a = (g : ZMod p) ^ t := by
      have hval := congrArg Units.val hgt
      calc
        a = (v : ZMod p) := rfl
        _ = ((g ^ t : (ZMod p)ˣ) : ZMod p) := hval.symm
        _ = (g : ZMod p) ^ t := by rw [Units.val_pow_eq_pow_val]
    calc
      ((ψ (g : ZMod p)) ^ 2) ^ t = (ψ (g : ZMod p)) ^ (2 * t) := by
        rw [pow_mul]
      _ = (ψ (g : ZMod p)) ^ (t * 2) := by congr 1; omega
      _ = ((ψ (g : ZMod p)) ^ t) ^ 2 := by rw [pow_mul]
      _ = (ψ ((g : ZMod p) ^ t)) ^ 2 := by rw [← map_pow]
      _ = (ψ a) ^ 2 := by rw [← hav]
      _ = 1 := hsq
  have h4t : 4 ∣ t :=
    x4e_sq_pow4_dvd (x4e_value_pow8 p g ψ hord8)
      (x4e_gen_val_pow4_ne p hg ψ hord8) t hzt
  rcases h4t with ⟨j, hjt⟩
  -- данные об e
  have hu_o : orderOf u = (p - 1) / 4 := by
    have h1 := (orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective u).symm
    simpa [u, hord] using h1
  have hgeord : orderOf (g ^ e) = (p - 1) / 4 := by
    calc
      orderOf (g ^ e) = orderOf u := by rw [hge]
      _ = (p - 1) / 4 := hu_o
  have hEne : e ≠ 0 := by
    intro he0
    have h1 : orderOf (g ^ e) = 1 := by
      rw [he0]
      simp
    have h2 : 1 = (p - 1) / 4 := by
      rwa [h1] at hgeord
    have hq : 1 < (p - 1) / 4 := by
      have hp9 : 9 ≤ p := x4e_nine_le p hp8
      omega
    omega
  rcases x4e_exp_decomp p hp8 hg hEne hgeord with ⟨e₂, he_e2, hcop⟩
  let q : ℕ := (p - 1) / 8
  have hcop' : Nat.Coprime e₂ (2 * q) := by simpa [q] using hcop
  have hq'pos : 0 < 2 * q := by
    dsimp [q]
    have hp9 : 9 ≤ p := x4e_nine_le p hp8
    omega
  haveI : NeZero (2 * q) := ⟨by omega⟩
  let c : (ZMod (2 * q))ˣ := ZMod.unitOfCoprime e₂ hcop'
  have hcval : (c : ZMod (2 * q)) = (e₂ : ZMod (2 * q)) := by rfl
  let x : ZMod (2 * q) := ((c⁻¹ : (ZMod (2 * q))ˣ) : ZMod (2 * q)) * (j : ZMod (2 * q))
  let i : ℕ := x.val
  have hiv : i < 2 * q := by
    dsimp [i]
    exact ZMod.val_lt x
  have hcc : (c : ZMod (2 * q)) * ((c⁻¹ : (ZMod (2 * q))ˣ) : ZMod (2 * q)) = 1 := by
    calc
      (c : ZMod (2 * q)) * ((c⁻¹ : (ZMod (2 * q))ˣ) : ZMod (2 * q))
          = ((c * c⁻¹ : (ZMod (2 * q))ˣ) : ZMod (2 * q)) := (Units.val_mul c c⁻¹).symm
      _ = 1 := by
        have hu : c * c⁻¹ = (1 : (ZMod (2 * q))ˣ) := mul_inv_cancel c
        rw [hu]
        simp
  have hci : (e₂ : ZMod (2 * q)) * (i : ZMod (2 * q)) = (j : ZMod (2 * q)) := by
    calc
      (e₂ : ZMod (2 * q)) * (i : ZMod (2 * q)) = (c : ZMod (2 * q)) * (i : ZMod (2 * q)) := by
        rw [hcval]
      _ = (c : ZMod (2 * q)) * x := by
        dsimp [i]
        rw [ZMod.natCast_zmod_val]
      _ = 1 * (j : ZMod (2 * q)) := by
        dsimp [x]
        rw [← mul_assoc, hcc, one_mul]
      _ = (j : ZMod (2 * q)) := by rw [one_mul]
  have hcong0 : e₂ * i ≡ j [MOD 2 * q] := by
    have hcim : ((e₂ * i : ℕ) : ZMod (2 * q)) = (j : ZMod (2 * q)) := by
      simpa [Nat.cast_mul] using hci
    exact (ZMod.natCast_eq_natCast_iff' (e₂ * i) j (2 * q)).mp hcim
  have hgm : orderOf g = p - 1 := x4e_gen_order p hg
  have hcong1 : e * i ≡ 4 * j [MOD orderOf g] := by
    have hmul4 : 4 * (e₂ * i) ≡ 4 * j [MOD 4 * (2 * q)] :=
      Nat.ModEq.mul_left' 4 hcong0
    have heqi : 4 * (e₂ * i) = e * i := by
      calc
        4 * (e₂ * i) = (4 * e₂) * i := by ring
        _ = e * i := by rw [he_e2]
    have hmul4' : e * i ≡ 4 * j [MOD 4 * (2 * q)] := by
      simpa [heqi] using hmul4
    have hmodeq : 4 * (2 * q) = p - 1 := by
      dsimp [q]
      have hp9 : 9 ≤ p := x4e_nine_le p hp8
      omega
    have hmodp : e * i ≡ 4 * j [MOD p - 1] := by
      simpa [hmodeq] using hmul4'
    have hmodg : e * i ≡ 4 * j [MOD orderOf g] := by
      rwa [← hgm] at hmodp
    exact hmodg
  have heqpow : g ^ (e * i) = g ^ (4 * j) := by
    exact (pow_eq_pow_iff_modEq (x := g) (n := e * i) (m := 4 * j)).mpr hcong1
  have hbc : (b : ZMod p) = (g : ZMod p) ^ e := by
    have hval := congrArg Units.val hge
    calc
      (b : ZMod p) = (u : ZMod p) := rfl
      _ = ((g ^ e : (ZMod p)ˣ) : ZMod p) := hval.symm
      _ = (g : ZMod p) ^ e := by rw [Units.val_pow_eq_pow_val]
  have hav : a = (g : ZMod p) ^ t := by
    have hval := congrArg Units.val hgt
    calc
      a = (v : ZMod p) := rfl
      _ = ((g ^ t : (ZMod p)ˣ) : ZMod p) := hval.symm
      _ = (g : ZMod p) ^ t := by rw [Units.val_pow_eq_pow_val]
  have hmem : ∃ i₀ : ℕ, i₀ < x4_T p ∧ ((ConvS3Real.r3_r p b i₀ : ℕ) : ZMod p) = a := by
    refine ⟨i, ?_, ?_⟩
    · have hi2 : i < 2 * ((p - 1) / 8) := by
        dsimp [q] at hiv
        exact hiv
      have hiT : i < (p - 1) / 4 := by
        rw [x4e_quarter_two_q p hp8]
        exact hi2
      simpa [x4_T] using hiT
    · calc
        ((ConvS3Real.r3_r p b i : ℕ) : ZMod p) = (b : ZMod p) ^ i := x4_r_class p b i
        _ = (g : ZMod p) ^ (e * i) := by
          calc
            (b : ZMod p) ^ i = ((g : ZMod p) ^ e) ^ i := by rw [← hbc]
            _ = (g : ZMod p) ^ (e * i) := by
              rw [pow_mul]
        _ = (g : ZMod p) ^ (4 * j) := by
          have hval := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) heqpow
          simpa [Units.val_pow_eq_pow_val] using hval
        _ = (g : ZMod p) ^ t := by rw [← hjt]
        _ = a := by rw [hav]
  rcases hmem with ⟨i₀, hi₀, hr₀⟩
  unfold x4_Himg
  exact Finset.mem_image.mpr ⟨i₀, Finset.mem_range.mpr hi₀, hr₀⟩

-- ============================================================
-- 12.7 Re-МАШИНЕРИЯ: z⁸ = 1, z² ≠ 1 ⟹ Re(z³) = −Re z
-- ============================================================

/-- r⁸ = 1, r ≥ 0 ⟹ r = 1 (вещественный корень 8-й степени). -/
lemma x4e_real_pow_eight_eq_one (r : ℝ) (hr0 : 0 ≤ r) (hr8 : r ^ 8 = 1) : r = 1 := by
  have hr4 : r ^ 4 = 1 := by
    have hs : (r ^ 4) ^ 2 = 1 := by
      calc (r ^ 4) ^ 2 = r ^ (4 * 2) := by rw [pow_mul]
      _ = r ^ 8 := by norm_num
      _ = 1 := hr8
    rcases sq_eq_one_iff.mp hs with h | h
    · exact h
    · exfalso
      have hnn : 0 ≤ r ^ 4 := pow_nonneg hr0 4
      have hneg : r ^ 4 < 0 := by rw [h]; norm_num
      exact (not_lt_of_ge hnn) hneg
  have hr2 : r ^ 2 = 1 := by
    have hs : (r ^ 2) ^ 2 = 1 := by
      calc (r ^ 2) ^ 2 = r ^ (2 * 2) := by rw [pow_mul]
      _ = r ^ 4 := by norm_num
      _ = 1 := hr4
    rcases sq_eq_one_iff.mp hs with h | h
    · exact h
    · exfalso
      have hnn : 0 ≤ r ^ 2 := sq_nonneg r
      have hneg : r ^ 2 < 0 := by rw [h]; norm_num
      exact (not_lt_of_ge hnn) hneg
  rcases sq_eq_one_iff.mp hr2 with h | h
  · exact h
  · exfalso
    have hneg : r < 0 := by rw [h]; norm_num
    exact (not_lt_of_ge hr0) hneg

/-- z⁸ = 1 ⟹ conj z = z⁷ (z — корень 8-й степени из 1: ‖z‖ = 1). -/
lemma x4e_star_eq_pow7_of_pow8 {z : ℂ} (hz8 : z ^ 8 = 1) :
    starRingEnd ℂ z = z ^ 7 := by
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz8
    norm_num at hz8
  have hn : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ 8 = 1 := by
      calc ‖z‖ ^ 8 = ‖z ^ 8‖ := by rw [Complex.norm_pow]
      _ = ‖(1 : ℂ)‖ := by rw [hz8]
      _ = 1 := by simp
    exact x4e_real_pow_eight_eq_one ‖z‖ (norm_nonneg z) hpow
  have hns : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn]
    norm_num
  have h1 : z * starRingEnd ℂ z = z ^ 7 * z := by
    calc
      z * starRingEnd ℂ z = ((Complex.normSq z : ℝ) : ℂ) := by rw [Complex.mul_conj]
      _ = (1 : ℂ) := by rw [hns]; norm_num
      _ = z ^ 7 * z := by
            exact hz8.symm.trans (pow_succ z 7)
  have h2 : starRingEnd ℂ z * z = z ^ 7 * z := by
    calc
      starRingEnd ℂ z * z = z * starRingEnd ℂ z := by rw [mul_comm]
      _ = z ^ 7 * z := h1
  exact mul_right_cancel₀ hz0 h2

/-- z⁸ = 1, z² ≠ 1 ⟹ Re(z³) = −Re z (z — не ±1 корень 8-й степени:
(z²−1)·(1+z²+z⁴+z⁶) = z⁸−1 = 0 и z² ≠ 1 ⟹ z+z³+z⁵+z⁷ = 0;
conj z = z⁷, conj(z³) = z²¹ = z⁵ (z¹⁶ = (z⁸)² = 1)). -/
lemma x4e_re_pow3_neg {z : ℂ} (hz8 : z ^ 8 = 1) (hz2 : z ^ 2 ≠ 1) :
    Complex.re (z ^ 3) = -Complex.re z := by
  have hfac : (z ^ 2 - 1) * (1 + z ^ 2 + z ^ 4 + z ^ 6) = z ^ 8 - 1 := by ring
  have hfac0 : (z ^ 2 - 1) * (1 + z ^ 2 + z ^ 4 + z ^ 6) = 0 := by
    rw [hfac, hz8]
    norm_num
  have hsum : 1 + z ^ 2 + z ^ 4 + z ^ 6 = 0 := by
    exact (mul_eq_zero.mp hfac0).resolve_left (sub_ne_zero.mpr hz2)
  have hzsum : z + z ^ 3 + z ^ 5 + z ^ 7 = 0 := by
    calc
      z + z ^ 3 + z ^ 5 + z ^ 7 = z * (1 + z ^ 2 + z ^ 4 + z ^ 6) := by ring
      _ = 0 := by rw [hsum]; ring
  have hc7 : starRingEnd ℂ z = z ^ 7 := x4e_star_eq_pow7_of_pow8 hz8
  have hc3 : starRingEnd ℂ (z ^ 3) = z ^ 5 := by
    have hz16 : z ^ 16 = 1 := by
      calc
        z ^ 16 = z ^ (8 * 2) := by norm_num
        _ = (z ^ 8) ^ 2 := by rw [pow_mul]
        _ = 1 := by rw [hz8]; norm_num
    have hs3 := x4e_star_eq_pow7_of_pow8 (z := z ^ 3) (by
      calc
        (z ^ 3) ^ 8 = z ^ (3 * 8) := by rw [pow_mul]
        _ = z ^ 24 := by norm_num
        _ = z ^ (16 + 8) := by norm_num
        _ = z ^ 16 * z ^ 8 := by rw [pow_add]
        _ = 1 := by rw [hz16, hz8]; norm_num)
    calc
      starRingEnd ℂ (z ^ 3) = (z ^ 3) ^ 7 := hs3
      _ = z ^ (3 * 7) := by rw [pow_mul]
      _ = z ^ 21 := by norm_num
      _ = z ^ (5 + 16) := by norm_num
      _ = z ^ 5 * z ^ 16 := by rw [pow_add]
      _ = z ^ 5 * 1 := by rw [hz16]
      _ = z ^ 5 := by ring
  have hw0 : (z + z ^ 3) + starRingEnd ℂ (z + z ^ 3) = 0 := by
    rw [map_add (starRingEnd ℂ), hc7, hc3]
    have hz0' : z + z ^ 3 + z ^ 5 + z ^ 7 = 0 := hzsum
    simpa [add_assoc, add_comm, add_left_comm] using hz0'
  have hreC : (Complex.re (z + z ^ 3) : ℂ) = 0 := by
    calc
      (Complex.re (z + z ^ 3) : ℂ) = ((z + z ^ 3) + starRingEnd ℂ (z + z ^ 3)) / 2 := by
        rw [Complex.re_eq_add_conj (z + z ^ 3)]
      _ = 0 := by rw [hw0]; norm_num
  have hsum0 : Complex.re z + Complex.re (z ^ 3) = 0 := by
    have hreR : Complex.re (z + z ^ 3) = 0 := Complex.ofReal_injective hreC
    rw [Complex.add_re] at hreR
    simpa [add_comm, add_left_comm] using hreR
  linarith

/-- (ψ a)⁸ = 1 для a ≠ 0 (значение на единице; ψ⁸ = 1). -/
lemma x4e_val_pow8_of_ne_zero (p : ℕ) [Fact p.Prime] (ψ : MulChar (ZMod p) ℂ)
    (hord8 : orderOf ψ = 8) {a : ZMod p} (ha0 : a ≠ 0) : (ψ a) ^ 8 = 1 := by
  exact x4e_value_pow8 p (Units.mk0 a ha0) ψ hord8

/-- **(6) hψR-вывод**: a ∉ H, a ≠ 0 ⟹ z := ψ a: z⁸ = 1 (порядок 8) и
z² ≠ 1 (ядро ψ² = H: x4e_sq_one_mem_Himg) ⟹ Re((ψ³) a) = Re(z³) = −Re z
(x4e_re_pow3_neg). Случай a = 0 (0 ∉ H): ψ 0 = ψ³ 0 = 0. -/
lemma x4e_hpsiR (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) {ψ : MulChar (ZMod p) ℂ}
    (hord8 : orderOf ψ = 8) :
    ∀ a : ZMod p, a ∉ x4_Himg p b → Complex.re ((ψ ^ 3) a) = -Complex.re (ψ a) := by
  intro a ha
  by_cases ha0 : a = 0
  · subst a
    rw [MulChar.map_nonunit (ψ ^ 3) (by simp : ¬ IsUnit (0 : ZMod p)),
      MulChar.map_nonunit ψ (by simp : ¬ IsUnit (0 : ZMod p))]
    norm_num
  · have hz8 : (ψ a) ^ 8 = 1 := x4e_val_pow8_of_ne_zero p ψ hord8 ha0
    have hz2 : (ψ a) ^ 2 ≠ 1 := by
      intro h1
      exact ha (x4e_sq_one_mem_Himg p b hp8 hord hord8 ha0 h1)
    have hR : Complex.re ((ψ a) ^ 3) = -Complex.re (ψ a) := x4e_re_pow3_neg hz8 hz2
    calc
      Complex.re ((ψ ^ 3) a) = Complex.re ((ψ a) ^ 3) := by
        rw [MulChar.pow_apply' ψ (by norm_num : (3 : ℕ) ≠ 0) a]
      _ = -Complex.re (ψ a) := hR

-- ============================================================
-- 12.8 БЕЗУСЛОВНЫЙ ФИНАЛ
-- ============================================================

/-- **(7) БЕЗУСЛОВНЫЙ ФИНАЛ (k=4, DFT-3)**: для четверть-периода 1/p (p ≡ 1 (mod 8),
ord_p(b) = (p−1)/4 = T) существует характер ψ (порядка 8; автоматически ψ(b) = −1,
вне H — Re-антисимметрия пары (ψ, ψ³): hψR) с

    X = Σ_{i<T} (−1)^i·d_i = (b+1)·(Re B₁,ψ + Re B₁,ψ³)/2,
    B₁,ψ = (1/p)·Σ_a ψ(a)·a.

Сборка: x4e_exists_order8 + x4e_psi_b_neg_one (ψ(b) = −1) + x4e_hpsiR (hψR-вывод
из порядка 8) + x4_main_clean (секция 11). Все гипотезы о ψ сняты. -/
theorem x4e_exists_formula (p b : ℕ) [Fact p.Prime] (hp8 : p % 8 = 1)
    (hord : orderOf (b : ZMod p) = (p - 1) / 4) :
    ∃ ψ : MulChar (ZMod p) ℂ,
      (x4_X p b : ℂ) =
        ((b + 1 : ℕ) : ℂ) *
          (((Complex.re (x4_B1 p ψ) : ℂ) + (Complex.re (x4_B1 p (ψ ^ 3)) : ℂ)) / 2) := by
  rcases x4e_exists_order8 p hp8 with ⟨ψ, hord8⟩
  refine ⟨ψ, ?_⟩
  exact x4_main_clean p b hp8 hord ψ (x4e_psi_b_neg_one p b hp8 hord hord8)
    (x4e_hpsiR p b hp8 hord hord8)

/-- Числовой свидетель (p = 281, b = 2): X = −3 = 3·(Re B₁,ψ + Re B₁,ψ³)/2 для ψ
порядка 8 (281 % 8 = 1; 281.Prime; orderOf (2 : ZMod 281) = (281−1)/4 — гипотезы
свидетеля, norm_num/native_decide-проверяемые). -/
example (h281 : Fact (Nat.Prime 281)) (hord : orderOf (2 : ZMod 281) = (281 - 1) / 4) :
    ∃ ψ : MulChar (ZMod 281) ℂ,
      (x4_X 281 2 : ℂ) =
        ((2 + 1 : ℕ) : ℂ) *
          (((Complex.re (x4_B1 281 ψ) : ℂ) + (Complex.re (x4_B1 281 (ψ ^ 3)) : ℂ)) / 2) := by
  exact x4e_exists_formula 281 2 (by norm_num : 281 % 8 = 1) hord

end XAltK4
