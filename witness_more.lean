import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.RamificationInertia.Inertia

open scoped Polynomial NumberField Real
open Polynomial

/-!
# witness_more.lean — Свидетели в других базах (задача A3, блок A)

X_{T/2} = −(b+1)·classNumber(ℚ(√−p)) для b ≠ 10, machine-checked:
  p = 11, b = 2:   период 1/11 в базе 2: 0001011101 (T=10): X = −3 = −(2+1)·1
  p = 43, b = 3:   период 1/43 в базе 3: T = 42:           X = −4 = −(3+1)·1
  p = 67, b = 2:   период 1/67 в базе 2: T = 66:           X = −3 = −(2+1)·1

K_p = ℚ[X]/(X²−X+c), c = (1+p)/4 (p ≡ 3 mod 4):
  p = 11: X²−X+3, p = 43: X²−X+11, p = 67: X²−X+17.
Механика classNumber = 1 — порт WitnessP19 (Galois-Минковский): для простых
q ≤ ⌊M⌋₊ минимальный многочлен X²−X+c неприводим mod q (инерция 2), и для
q с q² > ⌊M⌋₊ берём ветку ⌊M⌋₊ < q^f, а для q = 2 (p=43,67: 2² ≤ ⌊M⌋₊)
пользуемся тем, что инертный простой (2) = (2, ω²−ω+c) главный.

Периоды и суммы проверены python'ом; X-суммы — norm_num.
-/

noncomputable section

namespace WitnessMore

/-- Знак: sgn i = (−1)^i -/
def wm_sgn (i : ℕ) : ℤ := (-1 : ℤ) ^ i

/-- Сумма Дирихле: S(p) = Σ_{a=0}^{p−1} (a/p)·a -/
def wm_dirichletSum (p : ℕ) [Fact p.Prime] : ℤ :=
  ∑ a ∈ Finset.range p, legendreSym p (a : ℤ) * (a : ℤ)

/-- h₋(p) := −S(p)/p -/
def wm_hminus (p : ℕ) [Fact p.Prime] : ℤ := -wm_dirichletSum p / (p : ℤ)

-- простоты, нужные для численных проверок и typeclass-синтеза (2, 3 есть в mathlib)
instance instPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance instPrime11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance instPrime43 : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance instPrime67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- span {a, 0} = span {a} -/
lemma span_pair_zero_eq {R : Type*} [CommRing R] (a : R) :
    Ideal.span ({(a : R), (0 : R)} : Set R) = Ideal.span ({a} : Set R) := by
  ext x
  constructor
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrs⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨r, ?_⟩
    calc
      x = r * a + s * 0 := hrs.symm
      _ = a * r := by ring
  · intro hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨r, hr⟩
    rw [Ideal.mem_span_pair]
    refine ⟨r, 0, ?_⟩
    calc
      r * a + 0 * 0 = a * r := by ring
      _ = x := hr.symm

-- ============================================================
-- Цифры периодов 1/p в базе b (деление в столбик, python-проверено)
-- ============================================================

/-- Цифры периода 1/11 в базе 2: 0.(0001011101)₂ (T = 10) -/
def wm_d11 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 0
  | 9 => 1 | _ => 0

/-- Цифры периода 1/43 в базе 3: 0.(000121221202002111210222101001020220111012)₃ (T = 42) -/
def wm_d43 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 1
  | 9 => 2 | 10 => 0 | 11 => 2 | 12 => 0 | 13 => 0 | 14 => 2 | 15 => 1 | 16 => 1
  | 17 => 1 | 18 => 2 | 19 => 1 | 20 => 0 | 21 => 2 | 22 => 2 | 23 => 2 | 24 => 1
  | 25 => 0 | 26 => 1 | 27 => 0 | 28 => 0 | 29 => 1 | 30 => 0 | 31 => 2 | 32 => 0
  | 33 => 2 | 34 => 2 | 35 => 0 | 36 => 1 | 37 => 1 | 38 => 1 | 39 => 0 | 40 => 1
  | 41 => 2 | _ => 0

/-- Цифры периода 1/67 в базе 2: 0.(000000111101001000100110001101010111111000010110111011001110010101)₂ (T=66) -/
def wm_d67 : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 1 | 7 => 1 | 8 => 1
  | 9 => 1 | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 0 | 14 => 1 | 15 => 0 | 16 => 0
  | 17 => 0 | 18 => 1 | 19 => 0 | 20 => 0 | 21 => 1 | 22 => 1 | 23 => 0 | 24 => 0
  | 25 => 0 | 26 => 1 | 27 => 1 | 28 => 0 | 29 => 1 | 30 => 0 | 31 => 1 | 32 => 0
  | 33 => 1 | 34 => 1 | 35 => 1 | 36 => 1 | 37 => 1 | 38 => 1 | 39 => 0 | 40 => 0
  | 41 => 0 | 42 => 0 | 43 => 1 | 44 => 0 | 45 => 1 | 46 => 1 | 47 => 0 | 48 => 1
  | 49 => 1 | 50 => 1 | 51 => 0 | 52 => 1 | 53 => 1 | 54 => 0 | 55 => 0 | 56 => 1
  | 57 => 1 | 58 => 1 | 59 => 0 | 60 => 0 | 61 => 1 | 62 => 0 | 63 => 1 | 64 => 0
  | 65 => 1 | _ => 0

-- ============================================================
-- Знакопеременные суммы цифр X_{T/2} = Σ_{i<T} d_i·(−1)^i
-- ============================================================

theorem wm_sum11 : (∑ i ∈ Finset.range 10, (wm_d11 i : ℤ) * wm_sgn i) = -3 := by
  norm_num [Finset.sum_range_succ, wm_d11, wm_sgn]

theorem wm_sum43 : (∑ i ∈ Finset.range 42, (wm_d43 i : ℤ) * wm_sgn i) = -4 := by
  norm_num [Finset.sum_range_succ, wm_d43, wm_sgn]

set_option maxHeartbeats 800000 in
theorem wm_sum67 : (∑ i ∈ Finset.range 66, (wm_d67 i : ℤ) * wm_sgn i) = -3 := by
  norm_num [Finset.sum_range_succ, wm_d67, wm_sgn]

-- ============================================================
-- Суммы Дирихле и h₋(p) (классика: h(−p) = 1 для p = 11, 43, 67)
-- ============================================================

theorem wm_dirichletSum11 : wm_dirichletSum 11 = -11 := by
  norm_num [wm_dirichletSum, Finset.sum_range_succ]

theorem wm_dirichletSum43 : wm_dirichletSum 43 = -43 := by
  norm_num [wm_dirichletSum, Finset.sum_range_succ]

theorem wm_dirichletSum67 : wm_dirichletSum 67 = -67 := by
  norm_num [wm_dirichletSum, Finset.sum_range_succ]

theorem wm_hminus11 : wm_hminus 11 = 1 := by
  unfold wm_hminus
  rw [wm_dirichletSum11]
  norm_num

theorem wm_hminus43 : wm_hminus 43 = 1 := by
  unfold wm_hminus
  rw [wm_dirichletSum43]
  norm_num

theorem wm_hminus67 : wm_hminus 67 = 1 := by
  unfold wm_hminus
  rw [wm_dirichletSum67]
  norm_num

-- ============================================================
-- X_{T/2} = −(b+1)·h₋(p) при b = 2 (p = 11, 67) и b = 3 (p = 43)
-- ============================================================

theorem wm_main11 :
    (∑ i ∈ Finset.range 10, (wm_d11 i : ℤ) * wm_sgn i) = -((2 + 1 : ℕ) : ℤ) * wm_hminus 11 := by
  rw [wm_sum11, wm_hminus11]
  norm_num

theorem wm_main43 :
    (∑ i ∈ Finset.range 42, (wm_d43 i : ℤ) * wm_sgn i) = -((3 + 1 : ℕ) : ℤ) * wm_hminus 43 := by
  rw [wm_sum43, wm_hminus43]
  norm_num

theorem wm_main67 :
    (∑ i ∈ Finset.range 66, (wm_d67 i : ℤ) * wm_sgn i) = -((2 + 1 : ℕ) : ℤ) * wm_hminus 67 := by
  rw [wm_sum67, wm_hminus67]
  norm_num

-- ============================================================
-- X = −(b+1) (чистое численное свидетельство)
-- ============================================================

theorem wm_X11 : (∑ i ∈ Finset.range 10, (wm_d11 i : ℤ) * wm_sgn i) = -((2 + 1 : ℕ) : ℤ) := by
  norm_num [Finset.sum_range_succ, wm_d11, wm_sgn]

theorem wm_X43 : (∑ i ∈ Finset.range 42, (wm_d43 i : ℤ) * wm_sgn i) = -((3 + 1 : ℕ) : ℤ) := by
  norm_num [Finset.sum_range_succ, wm_d43, wm_sgn]

set_option maxHeartbeats 800000 in
theorem wm_X67 : (∑ i ∈ Finset.range 66, (wm_d67 i : ℤ) * wm_sgn i) = -((2 + 1 : ℕ) : ℤ) := by
  norm_num [Finset.sum_range_succ, wm_d67, wm_sgn]

namespace K11


/-- f11 = X^2 - X + 3 : минимальный многочлен omega = (1+sqrt(-11))/2 -/
abbrev f11 : ℚ[X] := X ^ 2 - X + 3

lemma f11_natDegree : f11.natDegree = 2 := by
  unfold f11
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (3 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℚ[X]) = X ^ 2 + (-X + (3 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f11_eval_ne_zero (x : ℚ) : f11.eval x ≠ 0 := by
  intro h
  simp [f11] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f11_ne_zero : f11 ≠ 0 := by
  intro h
  have hnd := f11_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f11_irreducible : Irreducible f11 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f11_natDegree]
    norm_num
  · intro x hx
    exact f11_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f11) := ⟨f11_irreducible⟩

/-- K11 = Q(omega), omega = (1+sqrt(-11))/2 -/
abbrev K11 : Type := AdjoinRoot f11

/-- omega11 : корень f11 в K11 -/
abbrev omega11 : K11 := AdjoinRoot.root f11

lemma omega11_sq_sub : omega11 ^ 2 - omega11 + (3 : K11) = 0 := by
  have h := AdjoinRoot.eval₂_root f11
  simpa [f11, omega11] using h

lemma omega11_isIntegral : IsIntegral ℤ (omega11 : K11) := by
  refine ⟨X ^ 2 - X + (3 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 3 : ℤ[X])
    have hnd : (X ^ 2 - X + (3 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega11 (X^2 - X + 3 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K11) omega11 (X ^ 2 - X + (3 : ℤ[X])) = 0
    simp [omega11_sq_sub]

/-- omega11 как элемент кольца целых -/
def omega11_int : 𝓞 K11 := ⟨omega11, omega11_isIntegral⟩

@[simp] lemma coe_omega11_int : (omega11_int : K11) = omega11 := rfl

lemma finrank_K11 : Module.finrank ℚ K11 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f11) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f11_natDegree

-- =====================================================================
-- Шаг: (1, omega11) — ℤ-базис 𝓞 K11. Подготовительные леммы.
-- =====================================================================

lemma f11_monic : f11.Monic := by
  unfold f11 Monic leadingCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f11_nextCoeff : f11.nextCoeff = (-1 : ℚ) := by
  unfold f11 Polynomial.nextCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega11^2 = omega11 - 3 -/
lemma omega11_sq : omega11 ^ 2 = omega11 - (3 : K11) := by
  apply eq_sub_of_add_eq
  calc
    omega11 ^ 2 + 3 = (omega11 ^ 2 - omega11 + 3) + omega11 := by ring
    _ = omega11 := by rw [omega11_sq_sub, zero_add]

/-- 1 - omega11 — второй корень f11 -/
lemma conj11_root : (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) = 0 := by
  calc
    (1 - omega11) ^ 2 - (1 - omega11) + 3 = omega11 ^ 2 - omega11 + 3 := by ring
    _ = 0 := omega11_sq_sub

/-- (2*omega11 - 1)^2 = -11 -/
lemma two_omega11_sub_one_sq : (2 * omega11 - 1) ^ 2 = (-11 : K11) := by
  calc
    (2 * omega11 - 1) ^ 2 = 4 * omega11 ^ 2 - 4 * omega11 + 1 := by ring
    _ = 4 * (omega11 - 3) - 4 * omega11 + 1 := by rw [omega11_sq]
    _ = -11 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace11_one : Algebra.trace ℚ K11 (1 : K11) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (1 : ℚ))
  rw [show algebraMap ℚ K11 (1 : ℚ) = (1 : K11) by simp] at h
  rw [finrank_K11] at h
  norm_num at h
  exact h

/-- 1 - omega11 — корень f11 (условие для подъёма sigma) -/
lemma sigma11_root_condition : f11.eval₂ (algebraMap ℚ K11) (1 - omega11) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega11) f11 = (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) := by
      simp [f11]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj11_root

/-- нетривиальный автоморфизм колец K11: sigma(omega11) = 1 - omega11 -/
noncomputable def sigma11 : K11 →+* K11 :=
  AdjoinRoot.lift (algebraMap ℚ K11) (1 - omega11) sigma11_root_condition

@[simp] lemma sigma11_omega : sigma11 omega11 = 1 - omega11 := by
  simp [sigma11, omega11]

lemma sigma11_sq_omega : sigma11 (sigma11 omega11) = omega11 := by
  calc
    sigma11 (sigma11 omega11) = sigma11 (1 - omega11) := by rw [sigma11_omega]
    _ = 1 - (1 - omega11) := by simp [sigma11_omega]
    _ = omega11 := by ring

/-- произведение сопряжённых: omega11·(1-omega11) = 3 (норма omega11) -/
lemma omega11_mul_conj : omega11 * (1 - omega11) = (3 : K11) := by
  calc
    omega11 * (1 - omega11) = omega11 - omega11 ^ 2 := by ring
    _ = omega11 - (omega11 - 3) := by rw [omega11_sq]
    _ = 3 := by ring

-- =====================================================================
-- След omega11 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega11 равен 1 -/
lemma omega11_trace : Algebra.trace ℚ K11 omega11 = 1 := by
  let pb : PowerBasis ℚ K11 := AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero
  have htrace : Algebra.trace ℚ K11 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K11) (pb := pb)
  have haeval : Polynomial.aeval omega11 f11 = 0 := by
    calc
      Polynomial.aeval omega11 f11 = omega11 ^ 2 - omega11 + (3 : K11) := by
        simp [f11]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega11_sq_sub
  have hmin : minpoly ℚ pb.gen = f11 := by
    change minpoly ℚ (AdjoinRoot.root f11) = f11
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K11) (x := omega11) (p := f11)
      f11_irreducible haeval f11_monic).symm
  calc
    Algebra.trace ℚ K11 omega11 = Algebra.trace ℚ K11 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f11_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma11_algebraMap (q : ℚ) :
    sigma11 (algebraMap ℚ K11 q) = algebraMap ℚ K11 q := by
  simpa [sigma11] using
    (AdjoinRoot.lift_of (f := f11) (i := algebraMap ℚ K11) (a := 1 - omega11)
      (h := sigma11_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma11_smul (q : ℚ) (x : K11) : sigma11 (q • x) = q • sigma11 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K11 => t * sigma11 x) (sigma11_algebraMap q)

/-- sigma координатной записи -/
lemma sigma11_coord (u v : ℚ) :
    sigma11 (u • (1 : K11) + v • omega11) = u • (1 : K11) + v • (1 - omega11) := by
  rw [map_add, sigma11_smul, sigma11_smul]
  rw [map_one, sigma11_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma11_int (y : 𝓞 K11) : 𝓞 K11 :=
  ⟨sigma11 (y : K11), map_isIntegral_int (f := sigma11) y.2⟩

@[simp] lemma coe_sigma11_int (y : 𝓞 K11) : (sigma11_int y : K11) = sigma11 (y : K11) := rfl

-- =====================================================================
-- ℚ-базис (1, omega11) поля K11
-- =====================================================================

/-- PowerBasis K11 над ℚ с генератором omega11 -/
noncomputable def pb11 : PowerBasis ℚ K11 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero

lemma pb11_dim : pb11.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f11_natDegree]

/-- ℚ-базис (1, omega11) поля K11 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K11 := pb11.basis.reindex (finCongr pb11_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K11) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (0 : Fin 2) = ⟨0, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega11 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (1 : Fin 2) = ⟨1, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow, pow_one]
  change AdjoinRoot.root f11 = omega11
  rfl

/-- представление любого элемента K11 в базисе (1, ω) -/
lemma coord_two (z : K11) : ∃ u v : ℚ, z = u • (1 : K11) + v • omega11 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K11) + bQ.repr z 1 • omega11 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K11) + v • omega11 = algebraMap ℚ K11 u + algebraMap ℚ K11 v * omega11 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K11 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K11) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K11 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K11) = 0 := by
      have h1 := congrArg (algebraMap ℚ K11) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K11 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K11) (algebraMap ℚ K11 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K11, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K11 :=
  ⟨algebraMap ℚ K11 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K11) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K11) = algebraMap ℚ K11 (k : ℚ) := rfl

/-- (k : K11) = algebraMap ℚ K11 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K11 (z : ℚ) = (z : K11) := by
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K11) : K11) = (k : K11) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K11) : K11) = (k : K11) := by
  rfl

/-- (int_elem k : 𝓞 K11) = (k : 𝓞 K11) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K11) := by
  apply Subtype.ext
  change algebraMap ℚ K11 (k : ℚ) = ((k : 𝓞 K11) : K11)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 11v и 11v² целые ⇒ v целое (11 простое)
-- =====================================================================

/-- 11v и 11v² целые ⇒ v целое (11 простое) -/
lemma int_of_mul_sq_int11 {v : ℚ} (h11v : ∃ m : ℤ, (m : ℚ) = 11 * v)
    (h11v2 : ∃ n : ℤ, (n : ℚ) = 11 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h11v with ⟨m, hm⟩
  rcases h11v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((11 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (11 * v) ^ 2 := by rw [hm]
      _ = (11 : ℚ) * (11 * v ^ 2) := by ring
      _ = (11 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((11 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 11 * n := Rat.intCast_injective hqq
  have h11div : (11 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp11 : Nat.Prime 11 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 11 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp11 m h11div
  have hdivz : (11 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (11 : ℚ) * (k : ℚ) = 11 * v := by
    have hkq' : ((11 * k : ℤ) : ℚ) = 11 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (11 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -11·v², (v·δ)·δ = -11·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -11v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega11 - 1)) ^ 2 = algebraMap ℚ K11 (-11 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) ^ 2 =
        algebraMap ℚ K11 v ^ 2 * (2 * omega11 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K11 (v ^ 2) * (2 * omega11 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K11 (v ^ 2) * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 (v ^ 2) * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (v ^ 2 * -11) := by rw [← map_mul]
    _ = algebraMap ℚ K11 (-11 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -11v -/
lemma coord_mul_delta11 (v : ℚ) :
    (v • (2 * omega11 - 1)) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) * (2 * omega11 - 1) =
        algebraMap ℚ K11 v * ((2 * omega11 - 1) * (2 * omega11 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K11 v * (2 * omega11 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K11 v * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 v * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (-11 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma11_sub_coord (u v : ℚ) :
    (u • (1 : K11) + v • omega11) - sigma11 (u • (1 : K11) + v • omega11) =
      v • (2 * omega11 - 1) := by
  rw [sigma11_coord]
  calc
    (u • (1 : K11) + v • omega11) - (u • (1 : K11) + v • (1 - omega11)) =
        v • omega11 - v • (1 - omega11) := by abel
    _ = v • (omega11 - (1 - omega11)) := by rw [← smul_sub]
    _ = v • (2 * omega11 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K11 := x0 - sigma11_int x0
  let d0 : 𝓞 K11 := (2 : 𝓞 K11) * omega11_int - 1
  have hy : (y0 : K11) = v • (2 * omega11 - 1) := by
    change (x0 : K11) - (sigma11_int x0 : K11) = v • (2 * omega11 - 1)
    change (x0 : K11) - sigma11 (x0 : K11) = v • (2 * omega11 - 1)
    rw [hz, sigma11_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v ^ 2) := by
    change (y0 : K11) * (y0 : K11) = algebraMap ℚ K11 (-11 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-11 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 11 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v) := by
    change (y0 : K11) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v)
    rw [hy]
    exact coord_mul_delta11 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-11 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 11 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int11 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K11 := x0 - int_elem k * omega11_int
  have ht : (t0 : K11) = algebraMap ℚ K11 u := by
    change (x0 : K11) - algebraMap ℚ K11 (k : ℚ) * omega11 = algebraMap ℚ K11 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K11 v = algebraMap ℚ K11 (k : ℚ) :=
      (congrArg (algebraMap ℚ K11) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K11 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω11) — ℤ-порождающая 𝓞 K11: каждый x = a + b·ω11, a,b ∈ ℤ -/
lemma integral_basis11 (x0 : 𝓞 K11) : ∃ a b : ℤ,
    (x0 : K11) = algebraMap ℚ K11 (a : ℚ) + algebraMap ℚ K11 (b : ℚ) * omega11 := by
  rcases coord_two (x0 : K11) with ⟨u, v, hz⟩
  rcases v_integer_of_integral11 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral11 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- след omega11^2 = -5
-- =====================================================================

/-- след omega11^2 равен -5 -/
lemma omega11_sq_trace : Algebra.trace ℚ K11 (omega11 ^ 2) = -5 := by
  have h3 : Algebra.trace ℚ K11 (3 : K11) = 6 := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (3 : ℚ))
    rw [show algebraMap ℚ K11 (3 : ℚ) = (3 : K11) by norm_num] at h
    rw [finrank_K11] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K11 (omega11 ^ 2) = Algebra.trace ℚ K11 (omega11 - (3 : K11)) := by
      rw [omega11_sq]
    _ = Algebra.trace ℚ K11 omega11 - Algebra.trace ℚ K11 (3 : K11) := by
      rw [map_sub]
    _ = -5 := by
      rw [omega11_trace, h3]
      norm_num

-- =====================================================================
-- (1, omega11) — ℤ-базис 𝓞 K11: явный Basis (Fin 2) ℤ (𝓞 K11)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis11_internal (x0 : 𝓞 K11) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega11_int := by
  rcases integral_basis11 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K11) = (int_elem a : K11) + (int_elem b : K11) * omega11
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega11_int -/
def basis11_vec (i : Fin 2) : 𝓞 K11 := if i = 0 then (1 : 𝓞 K11) else omega11_int

@[simp] lemma basis11_vec_zero : basis11_vec 0 = (1 : 𝓞 K11) := by
  simp [basis11_vec]

@[simp] lemma basis11_vec_one : basis11_vec 1 = omega11_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis11_vec, h]

/-- ℚ-независимость (1, ω) в K11 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K11 a + algebraMap ℚ K11 b * omega11 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis11_linearIndependent : LinearIndependent ℤ basis11_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K11) + (g 1 : 𝓞 K11) * omega11_int = 0 := by
    simpa [basis11_vec_zero, basis11_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K11) + ((g 1 : ℤ) : K11) * omega11 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K11 => (t : K11)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K11 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K11 ((g 1 : ℤ) : ℚ) * omega11 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K11:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega11) порождает 𝓞 K11 как ℤ-модуль -/
lemma basis11_span : ⊤ ≤ Submodule.span ℤ (Set.range basis11_vec) := by
  intro x hx
  rcases integral_basis11_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K11) = a • basis11_vec 0 := by
    simp [basis11_vec_zero]
  have hvb : (b : 𝓞 K11) * omega11_int = b • basis11_vec 1 := by
    simp [basis11_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b11 0 = 1, b11 1 = omega11_int -/
noncomputable def b11 : Module.Basis (Fin 2) ℤ (𝓞 K11) :=
  Module.Basis.mk basis11_linearIndependent basis11_span

lemma b11_apply_zero : b11 0 = (1 : 𝓞 K11) := by
  simpa [b11, basis11_vec_zero] using
    (Module.Basis.coe_mk basis11_linearIndependent basis11_span)

lemma b11_apply_one : b11 1 = omega11_int := by
  simpa [b11, basis11_vec_one] using
    (Module.Basis.coe_mk basis11_linearIndependent basis11_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K11 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b11Q : Module.Basis (Fin 2) ℚ K11 :=
  b11.localizationLocalization ℚ (nonZeroDivisors ℤ) K11

lemma b11Q_apply_zero : b11Q 0 = (1 : K11) := by
  rw [b11Q]
  simp [b11_apply_zero]

lemma b11Q_apply_one : b11Q 1 = omega11 := by
  rw [b11Q]
  simp [b11_apply_one]

/-- дискриминант ℚ-базиса b11Q равен -11 -/
lemma b11Q_discr : Algebra.discr ℚ b11Q = (-11 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, trace11_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, b11Q_apply_one,
      omega11_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, b11Q_apply_one,
      omega11_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 1 1 = -5 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_one]
    rw [← pow_two]
    exact omega11_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K11 равен -11 -/
lemma discr_K11 : NumberField.discr K11 = (-11 : ℤ) := by
  have hloc : (Algebra.discr ℤ b11 : ℚ) = Algebra.discr ℚ b11Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K11)
      (M := nonZeroDivisors ℤ) b11
    simpa [b11Q] using h.symm
  have hcast : ((Algebra.discr ℤ b11) : ℚ) = (-11 : ℚ) := by
    rw [hloc]
    exact b11Q_discr
  have hdiscZ : Algebra.discr ℤ b11 = (-11 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K11) b11
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K11 = 1 через Galois-версию Минковского.
-- |discr| = 11 > π², но M K11 = (2/π)·√11 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+3, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K11⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K11 — PID.
-- =====================================================================

/-- X^2 - X + 3 как многочлен над ℤ -/
abbrev pZ11 : ℤ[X] := X ^ 2 - X + (3 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K11 = 0, nrComplexPlaces K11 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast11 (ρ : K11 →+* ℝ) (n : ℤ) : ρ (n : K11) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K11)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K11: (2·ω−1)² = −11 -/
lemma no_real_embedding11 (φ : K11 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K11 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega11 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega11 - 1))
  have hneg : ρ ((2 * omega11 - 1) ^ 2) = (-11 : ℝ) := by
    rw [two_omega11_sub_one_sq]
    rw [show (-11 : K11) = ((-11 : ℤ) : K11) by norm_num]
    simpa using (ringHom_intCast11 ρ (-11 : ℤ))
  linarith

/-- вещественных комплексных вложений K11 нет -/
instance realEmbedding_empty11 : IsEmpty
    {φ : K11 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding11 φ hφ⟩

/-- у K11 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero11 : NumberField.InfinitePlace.nrRealPlaces K11 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K11)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one11 : NumberField.InfinitePlace.nrComplexPlaces K11 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K11
  rw [nrRealPlaces_zero11, finrank_K11] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K11 = (2/π)·√11 < 3 ⟹ ⌊M K11⌋₊ ≤ 2
-- =====================================================================

/-- M K11: граница Минковского (r₂ = 1, n = 2, |discr| = 11) -/
abbrev minkowskiM11 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K11 *
    ((Nat.factorial (Module.finrank ℚ K11) /
        (Module.finrank ℚ K11) ^ (Module.finrank ℚ K11)) *
      √|NumberField.discr K11|)

/-- M K11 = (2/π)·√11 -/
lemma minkowskiM11_eq : minkowskiM11 = (2 / π) * √(11 : ℝ) := by
  rw [minkowskiM11]
  rw [nrComplexPlaces_one11, finrank_K11, discr_K11]
  norm_num [Nat.factorial]
  ring_nf

/-- M K11 > 0 -/
lemma minkowskiM11_pos : 0 < minkowskiM11 := by
  rw [minkowskiM11_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq11 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K11 < 3 -/
lemma minkowskiM11_lt_three : minkowskiM11 < 3 := by
  rw [minkowskiM11_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(11 : ℝ)) ^ 2 < ((3 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), mul_pow]
    nlinarith [nine_lt_pi_sq11]
  have hlt : √(11 : ℝ) < (3 / 2) * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    exact h1
  have hlt' : 2 * √(11 : ℝ) < 3 * π := by nlinarith
  rw [show (2 : ℝ) / π * √(11 : ℝ) = (2 * √(11 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K11⌋₊ ≤ 2 -/
lemma minkowskiM11_floor_le_two : ⌊minkowskiM11⌋₊ ≤ 2 := by
  have hfl3 : ⌊minkowskiM11⌋₊ < 3 :=
    (Nat.floor_lt (le_of_lt minkowskiM11_pos)).2 minkowskiM11_lt_three
  exact Nat.lt_succ_iff.mp hfl3

-- =====================================================================
-- ШАГ C: K11/ℚ — Galois (поле разложения сепарабельного f11)
-- =====================================================================

/-- f11 сепарабелен (характеристика 0) -/
lemma f11_separable : f11.Separable := Irreducible.separable f11_irreducible

/-- aeval ω f11 = 0 -/
lemma aeval_omega11_f11 : Polynomial.aeval (omega11 : K11) f11 = 0 := by
  calc
    Polynomial.aeval (omega11 : K11) f11 = omega11 ^ 2 - omega11 + (3 : K11) := by
      simp [f11]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega11_sq_sub

/-- ω — корень f11 -/
lemma omega11_rootSet : omega11 ∈ f11.rootSet K11 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f11_ne_zero, aeval_omega11_f11⟩

/-- 1 − ω — корень f11 -/
lemma conj11_rootSet : (1 - omega11 : K11) ∈ f11.rootSet K11 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f11_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma11_root_condition : f11.eval₂ (algebraMap ℚ K11) (1 - omega11) = 0)⟩

/-- K11 = ℚ[ω] -/
lemma omega11_adjoin_top : Algebra.adjoin ℚ ({omega11} : Set K11) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega11).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f11) p⟩

/-- разложение f11 над K11 -/
lemma f11_map_eq_prod :
    f11.map (algebraMap ℚ K11) = (X - C (omega11 : K11)) * (X - C (1 - omega11)) := by
  have hL : f11.map (algebraMap ℚ K11) = (X ^ 2 - X + (3 : K11[X])) := by
    simp [f11]
  rw [hL]
  rw [show (3 : K11[X]) = C (3 : K11) by
    rw [show (3 : K11) = ((3 : ℕ) : K11) by norm_num]
    rw [show (3 : K11[X]) = ((3 : ℕ) : K11[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K11) (n := 3)).symm]
  have hsum : ((1 - omega11) + omega11 : K11) = 1 := by ring
  have hfac : (X - C (omega11 : K11)) * (X - C (1 - omega11)) = X ^ 2 - X + C (3 : K11) := by
    rw [show (X - C (omega11 : K11)) * (X - C (1 - omega11)) =
        X * X - X * (C ((1 - omega11) : K11) + C (omega11 : K11)) +
          C (omega11 : K11) * C ((1 - omega11) : K11) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega11_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f11 — расщепляющий многочлен для K11/ℚ -/
instance f11_IsSplittingField : f11.IsSplittingField ℚ K11 := by
  refine ⟨?_, ?_⟩
  · rw [f11_map_eq_prod]
    exact (Splits.X_sub_C (omega11 : K11)).mul (Splits.X_sub_C (1 - omega11))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega11} : Set K11) ≤ Algebra.adjoin ℚ (f11.rootSet K11) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega11_rootSet)
      rw [← omega11_adjoin_top]
      exact hmono

/-- K11/ℚ — Galois -/
instance : IsGalois ℚ K11 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K11) (p := f11) f11_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega11_int) = pZ11
-- =====================================================================

/-- minpoly ℚ ω = f11 -/
lemma minpolyQ_omega11 : minpoly ℚ (omega11 : K11) = f11 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K11) (x := omega11) (p := f11)
    f11_irreducible aeval_omega11_f11 f11_monic).symm

/-- aeval θ pZ11 = 0 в кольце целых -/
lemma aeval_theta_pZ11 : Polynomial.aeval (omega11_int : 𝓞 K11) pZ11 = 0 := by
  have hsub : (omega11_int : 𝓞 K11) ^ 2 - omega11_int + (3 : 𝓞 K11) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega11_sq_sub
  simpa [pZ11, Polynomial.aeval_def] using hsub

lemma pZ11_natDegree : pZ11.natDegree = 2 := by
  unfold pZ11
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ11_monic : pZ11.Monic := by
  unfold Monic leadingCoeff
  rw [pZ11_natDegree]
  norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega11_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega11_int : 𝓞 K11) := by
  exact ⟨pZ11, pZ11_monic, aeval_theta_pZ11⟩

/-- minpoly ℤ omega11_int = pZ11 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega11 : minpoly ℤ (omega11_int : 𝓞 K11) = pZ11 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K11) ℚ K11
    (s := omega11_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := by
    simpa [minpolyQ_omega11] using hfl.symm
  have hpZmap : pZ11.map (algebraMap ℤ ℚ) = f11 := by
    simp [pZ11, f11]
  have hmapeq : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = pZ11.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := hmap
      _ = pZ11.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K11 = ℤ[ω]), см. integral_basis11_internal
-- =====================================================================

/-- ℤ[omega11_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis11_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K11) := Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11))
  have hSt : omega11_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega11_int)
  have hScalar (k : ℤ) : (k : 𝓞 K11) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega11_one : RingOfIntegers.exponent (omega11_int : 𝓞 K11) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega11_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ11 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ11 mod 2 = q2 -/
lemma pZ11_mod2 : map (Int.castRingHom (ZMod 2)) pZ11 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ11.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ11_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================
-- ШАГ G: Galois-теорема Минковского ⟹ PID ⟹ classNumber = 1
-- =====================================================================

/-- 𝓞 K11 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois : IsPrincipalIdealRing (𝓞 K11) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K11) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le2 : ⌊minkowskiM11⌋₊ ≤ 2 := minkowskiM11_floor_le_two
  have hp_le_floor : p ≤ ⌊minkowskiM11⌋₊ := by
    simpa [minkowskiM11] using hpIcc.2
  have hp_le2 : p ≤ 2 := le_trans hp_le_floor hfloor_le2
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: Kummer–Dedekind даёт P над (2) с inertiaDeg = 2
    have hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
      rw [exponent_omega11_one]
      norm_num
    have hQmem2 : q2 ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 2 := q2_mem_monicFactors
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K11) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 2) hp2).symm
        ⟨q2, hQmem2⟩
    refine ⟨(P0 : Ideal (𝓞 K11)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K11)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K11) (θ := omega11_int) (p := 2) hp2 (Q := q2) hQmem2
      rw [q2_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le2 (by norm_num : (2 : ℕ) < 4)

/-- classNumber K11 = 1 -/
theorem witness11_classNumber_one : NumberField.classNumber K11 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K11)).mpr ringOfIntegers_PID_galois


end K11

namespace K43


/-- f43 = X^2 - X + 11 : минимальный многочлен omega = (1+sqrt(-43))/2 -/
abbrev f43 : ℚ[X] := X ^ 2 - X + 11

lemma f43_natDegree : f43.natDegree = 2 := by
  unfold f43
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (11 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (11 : ℚ[X]) = X ^ 2 + (-X + (11 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f43_eval_ne_zero (x : ℚ) : f43.eval x ≠ 0 := by
  intro h
  simp [f43] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f43_ne_zero : f43 ≠ 0 := by
  intro h
  have hnd := f43_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f43_irreducible : Irreducible f43 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f43_natDegree]
    norm_num
  · intro x hx
    exact f43_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f43) := ⟨f43_irreducible⟩

/-- K43 = Q(omega), omega = (1+sqrt(-43))/2 -/
abbrev K43 : Type := AdjoinRoot f43

/-- omega43 : корень f43 в K43 -/
abbrev omega43 : K43 := AdjoinRoot.root f43

lemma omega43_sq_sub : omega43 ^ 2 - omega43 + (11 : K43) = 0 := by
  have h := AdjoinRoot.eval₂_root f43
  simpa [f43, omega43] using h

lemma omega43_isIntegral : IsIntegral ℤ (omega43 : K43) := by
  refine ⟨X ^ 2 - X + (11 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 11 : ℤ[X])
    have hnd : (X ^ 2 - X + (11 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (11 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (11 : ℤ[X]) = X ^ 2 + (-X + (11 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega43 (X^2 - X + 11 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K43) omega43 (X ^ 2 - X + (11 : ℤ[X])) = 0
    simp [omega43_sq_sub]

/-- omega43 как элемент кольца целых -/
def omega43_int : 𝓞 K43 := ⟨omega43, omega43_isIntegral⟩

@[simp] lemma coe_omega43_int : (omega43_int : K43) = omega43 := rfl

lemma finrank_K43 : Module.finrank ℚ K43 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f43) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f43_natDegree

-- =====================================================================
-- Шаг: (1, omega43) — ℤ-базис 𝓞 K43. Подготовительные леммы.
-- =====================================================================

lemma f43_monic : f43.Monic := by
  unfold f43 Monic leadingCoeff
  rw [f43_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f43_nextCoeff : f43.nextCoeff = (-1 : ℚ) := by
  unfold f43 Polynomial.nextCoeff
  rw [f43_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega43^2 = omega43 - 11 -/
lemma omega43_sq : omega43 ^ 2 = omega43 - (11 : K43) := by
  apply eq_sub_of_add_eq
  calc
    omega43 ^ 2 + 11 = (omega43 ^ 2 - omega43 + 11) + omega43 := by ring
    _ = omega43 := by rw [omega43_sq_sub, zero_add]

/-- 1 - omega43 — второй корень f43 -/
lemma conj43_root : (1 - omega43) ^ 2 - (1 - omega43) + (11 : K43) = 0 := by
  calc
    (1 - omega43) ^ 2 - (1 - omega43) + 11 = omega43 ^ 2 - omega43 + 11 := by ring
    _ = 0 := omega43_sq_sub

/-- (2*omega43 - 1)^2 = -43 -/
lemma two_omega43_sub_one_sq : (2 * omega43 - 1) ^ 2 = (-43 : K43) := by
  calc
    (2 * omega43 - 1) ^ 2 = 4 * omega43 ^ 2 - 4 * omega43 + 1 := by ring
    _ = 4 * (omega43 - 11) - 4 * omega43 + 1 := by rw [omega43_sq]
    _ = -43 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace43_one : Algebra.trace ℚ K43 (1 : K43) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K43) (x := (1 : ℚ))
  rw [show algebraMap ℚ K43 (1 : ℚ) = (1 : K43) by simp] at h
  rw [finrank_K43] at h
  norm_num at h
  exact h

/-- 1 - omega43 — корень f43 (условие для подъёма sigma) -/
lemma sigma43_root_condition : f43.eval₂ (algebraMap ℚ K43) (1 - omega43) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega43) f43 = (1 - omega43) ^ 2 - (1 - omega43) + (11 : K43) := by
      simp [f43]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj43_root

/-- нетривиальный автоморфизм колец K43: sigma(omega43) = 1 - omega43 -/
noncomputable def sigma43 : K43 →+* K43 :=
  AdjoinRoot.lift (algebraMap ℚ K43) (1 - omega43) sigma43_root_condition

@[simp] lemma sigma43_omega : sigma43 omega43 = 1 - omega43 := by
  simp [sigma43, omega43]

lemma sigma43_sq_omega : sigma43 (sigma43 omega43) = omega43 := by
  calc
    sigma43 (sigma43 omega43) = sigma43 (1 - omega43) := by rw [sigma43_omega]
    _ = 1 - (1 - omega43) := by simp [sigma43_omega]
    _ = omega43 := by ring

/-- произведение сопряжённых: omega43·(1-omega43) = 11 (норма omega43) -/
lemma omega43_mul_conj : omega43 * (1 - omega43) = (11 : K43) := by
  calc
    omega43 * (1 - omega43) = omega43 - omega43 ^ 2 := by ring
    _ = omega43 - (omega43 - 11) := by rw [omega43_sq]
    _ = 11 := by ring

-- =====================================================================
-- След omega43 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega43 равен 1 -/
lemma omega43_trace : Algebra.trace ℚ K43 omega43 = 1 := by
  let pb : PowerBasis ℚ K43 := AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero
  have htrace : Algebra.trace ℚ K43 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K43) (pb := pb)
  have haeval : Polynomial.aeval omega43 f43 = 0 := by
    calc
      Polynomial.aeval omega43 f43 = omega43 ^ 2 - omega43 + (11 : K43) := by
        simp [f43]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega43_sq_sub
  have hmin : minpoly ℚ pb.gen = f43 := by
    change minpoly ℚ (AdjoinRoot.root f43) = f43
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K43) (x := omega43) (p := f43)
      f43_irreducible haeval f43_monic).symm
  calc
    Algebra.trace ℚ K43 omega43 = Algebra.trace ℚ K43 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f43_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma43_algebraMap (q : ℚ) :
    sigma43 (algebraMap ℚ K43 q) = algebraMap ℚ K43 q := by
  simpa [sigma43] using
    (AdjoinRoot.lift_of (f := f43) (i := algebraMap ℚ K43) (a := 1 - omega43)
      (h := sigma43_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma43_smul (q : ℚ) (x : K43) : sigma43 (q • x) = q • sigma43 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K43 => t * sigma43 x) (sigma43_algebraMap q)

/-- sigma координатной записи -/
lemma sigma43_coord (u v : ℚ) :
    sigma43 (u • (1 : K43) + v • omega43) = u • (1 : K43) + v • (1 - omega43) := by
  rw [map_add, sigma43_smul, sigma43_smul]
  rw [map_one, sigma43_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma43_int (y : 𝓞 K43) : 𝓞 K43 :=
  ⟨sigma43 (y : K43), map_isIntegral_int (f := sigma43) y.2⟩

@[simp] lemma coe_sigma43_int (y : 𝓞 K43) : (sigma43_int y : K43) = sigma43 (y : K43) := rfl

-- =====================================================================
-- ℚ-базис (1, omega43) поля K43
-- =====================================================================

/-- PowerBasis K43 над ℚ с генератором omega43 -/
noncomputable def pb43 : PowerBasis ℚ K43 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero

lemma pb43_dim : pb43.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f43_natDegree]

/-- ℚ-базис (1, omega43) поля K43 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K43 := pb43.basis.reindex (finCongr pb43_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K43) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb43_dim).symm (0 : Fin 2) = ⟨0, by rw [pb43_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb43.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega43 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb43_dim).symm (1 : Fin 2) = ⟨1, by rw [pb43_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb43.basis_eq_pow, pow_one]
  change AdjoinRoot.root f43 = omega43
  rfl

/-- представление любого элемента K43 в базисе (1, ω) -/
lemma coord_two (z : K43) : ∃ u v : ℚ, z = u • (1 : K43) + v • omega43 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K43) + bQ.repr z 1 • omega43 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K43) + v • omega43 = algebraMap ℚ K43 u + algebraMap ℚ K43 v * omega43 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K43 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K43 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K43) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K43 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K43) = 0 := by
      have h1 := congrArg (algebraMap ℚ K43) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K43).comp (algebraMap ℤ ℚ) = algebraMap ℤ K43 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K43 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K43) (algebraMap ℚ K43 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K43, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K43 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K43 :=
  ⟨algebraMap ℚ K43 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K43) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K43) = algebraMap ℚ K43 (k : ℚ) := rfl

/-- (k : K43) = algebraMap ℚ K43 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K43 (z : ℚ) = (z : K43) := by
  have hT : (algebraMap ℚ K43).comp (algebraMap ℤ ℚ) = algebraMap ℤ K43 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K43) : K43) = (k : K43) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K43) : K43) = (k : K43) := by
  rfl

/-- (int_elem k : 𝓞 K43) = (k : 𝓞 K43) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K43) := by
  apply Subtype.ext
  change algebraMap ℚ K43 (k : ℚ) = ((k : 𝓞 K43) : K43)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 43v и 43v² целые ⇒ v целое (43 простое)
-- =====================================================================

/-- 43v и 43v² целые ⇒ v целое (43 простое) -/
lemma int_of_mul_sq_int43 {v : ℚ} (h43v : ∃ m : ℤ, (m : ℚ) = 43 * v)
    (h43v2 : ∃ n : ℤ, (n : ℚ) = 43 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h43v with ⟨m, hm⟩
  rcases h43v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((43 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (43 * v) ^ 2 := by rw [hm]
      _ = (43 : ℚ) * (43 * v ^ 2) := by ring
      _ = (43 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((43 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 43 * n := Rat.intCast_injective hqq
  have h43div : (43 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp43 : Nat.Prime 43 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 43 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp43 m h43div
  have hdivz : (43 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (43 : ℚ) * (k : ℚ) = 43 * v := by
    have hkq' : ((43 * k : ℤ) : ℚ) = 43 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (43 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -43·v², (v·δ)·δ = -43·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -43v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega43 - 1)) ^ 2 = algebraMap ℚ K43 (-43 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K43 v * (2 * omega43 - 1)) ^ 2 =
        algebraMap ℚ K43 v ^ 2 * (2 * omega43 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K43 (v ^ 2) * (2 * omega43 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K43 (v ^ 2) * (-43 : K43) := by rw [two_omega43_sub_one_sq]
    _ = algebraMap ℚ K43 (v ^ 2) * algebraMap ℚ K43 (-43 : ℚ) := by
      rw [show (-43 : K43) = algebraMap ℚ K43 (-43 : ℚ) by norm_num]
    _ = algebraMap ℚ K43 (v ^ 2 * -43) := by rw [← map_mul]
    _ = algebraMap ℚ K43 (-43 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -43v -/
lemma coord_mul_delta43 (v : ℚ) :
    (v • (2 * omega43 - 1)) * (2 * omega43 - 1) = algebraMap ℚ K43 (-43 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K43 v * (2 * omega43 - 1)) * (2 * omega43 - 1) =
        algebraMap ℚ K43 v * ((2 * omega43 - 1) * (2 * omega43 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K43 v * (2 * omega43 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K43 v * (-43 : K43) := by rw [two_omega43_sub_one_sq]
    _ = algebraMap ℚ K43 v * algebraMap ℚ K43 (-43 : ℚ) := by
      rw [show (-43 : K43) = algebraMap ℚ K43 (-43 : ℚ) by norm_num]
    _ = algebraMap ℚ K43 (-43 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma43_sub_coord (u v : ℚ) :
    (u • (1 : K43) + v • omega43) - sigma43 (u • (1 : K43) + v • omega43) =
      v • (2 * omega43 - 1) := by
  rw [sigma43_coord]
  calc
    (u • (1 : K43) + v • omega43) - (u • (1 : K43) + v • (1 - omega43)) =
        v • omega43 - v • (1 - omega43) := by abel
    _ = v • (omega43 - (1 - omega43)) := by rw [← smul_sub]
    _ = v • (2 * omega43 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral43 {x0 : 𝓞 K43} {u v : ℚ}
    (hz : (x0 : K43) = u • (1 : K43) + v • omega43) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K43 := x0 - sigma43_int x0
  let d0 : 𝓞 K43 := (2 : 𝓞 K43) * omega43_int - 1
  have hy : (y0 : K43) = v • (2 * omega43 - 1) := by
    change (x0 : K43) - (sigma43_int x0 : K43) = v • (2 * omega43 - 1)
    change (x0 : K43) - sigma43 (x0 : K43) = v • (2 * omega43 - 1)
    rw [hz, sigma43_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K43) : K43) = algebraMap ℚ K43 (-43 * v ^ 2) := by
    change (y0 : K43) * (y0 : K43) = algebraMap ℚ K43 (-43 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K43 (-43 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-43 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 43 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K43) : K43) = algebraMap ℚ K43 (-43 * v) := by
    change (y0 : K43) * (2 * omega43 - 1) = algebraMap ℚ K43 (-43 * v)
    rw [hy]
    exact coord_mul_delta43 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K43 (-43 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-43 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 43 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int43 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral43 {x0 : 𝓞 K43} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K43) = u • (1 : K43) + v • omega43) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K43 := x0 - int_elem k * omega43_int
  have ht : (t0 : K43) = algebraMap ℚ K43 u := by
    change (x0 : K43) - algebraMap ℚ K43 (k : ℚ) * omega43 = algebraMap ℚ K43 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K43 v = algebraMap ℚ K43 (k : ℚ) :=
      (congrArg (algebraMap ℚ K43) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K43 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω43) — ℤ-порождающая 𝓞 K43: каждый x = a + b·ω43, a,b ∈ ℤ -/
lemma integral_basis43 (x0 : 𝓞 K43) : ∃ a b : ℤ,
    (x0 : K43) = algebraMap ℚ K43 (a : ℚ) + algebraMap ℚ K43 (b : ℚ) * omega43 := by
  rcases coord_two (x0 : K43) with ⟨u, v, hz⟩
  rcases v_integer_of_integral43 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral43 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- след omega43^2 = -21
-- =====================================================================

/-- след omega43^2 равен -21 -/
lemma omega43_sq_trace : Algebra.trace ℚ K43 (omega43 ^ 2) = -21 := by
  have h11 : Algebra.trace ℚ K43 (11 : K43) = 22 := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K43) (x := (11 : ℚ))
    rw [show algebraMap ℚ K43 (11 : ℚ) = (11 : K43) by norm_num] at h
    rw [finrank_K43] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K43 (omega43 ^ 2) = Algebra.trace ℚ K43 (omega43 - (11 : K43)) := by
      rw [omega43_sq]
    _ = Algebra.trace ℚ K43 omega43 - Algebra.trace ℚ K43 (11 : K43) := by
      rw [map_sub]
    _ = -21 := by
      rw [omega43_trace, h11]
      norm_num

-- =====================================================================
-- (1, omega43) — ℤ-базис 𝓞 K43: явный Basis (Fin 2) ℤ (𝓞 K43)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis43_internal (x0 : 𝓞 K43) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega43_int := by
  rcases integral_basis43 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K43) = (int_elem a : K43) + (int_elem b : K43) * omega43
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega43_int -/
def basis43_vec (i : Fin 2) : 𝓞 K43 := if i = 0 then (1 : 𝓞 K43) else omega43_int

@[simp] lemma basis43_vec_zero : basis43_vec 0 = (1 : 𝓞 K43) := by
  simp [basis43_vec]

@[simp] lemma basis43_vec_one : basis43_vec 1 = omega43_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis43_vec, h]

/-- ℚ-независимость (1, ω) в K43 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K43 a + algebraMap ℚ K43 b * omega43 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis43_linearIndependent : LinearIndependent ℤ basis43_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K43) + (g 1 : 𝓞 K43) * omega43_int = 0 := by
    simpa [basis43_vec_zero, basis43_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K43) + ((g 1 : ℤ) : K43) * omega43 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K43 => (t : K43)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K43 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K43 ((g 1 : ℤ) : ℚ) * omega43 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K43:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega43) порождает 𝓞 K43 как ℤ-модуль -/
lemma basis43_span : ⊤ ≤ Submodule.span ℤ (Set.range basis43_vec) := by
  intro x hx
  rcases integral_basis43_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K43) = a • basis43_vec 0 := by
    simp [basis43_vec_zero]
  have hvb : (b : 𝓞 K43) * omega43_int = b • basis43_vec 1 := by
    simp [basis43_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b43 0 = 1, b43 1 = omega43_int -/
noncomputable def b43 : Module.Basis (Fin 2) ℤ (𝓞 K43) :=
  Module.Basis.mk basis43_linearIndependent basis43_span

lemma b43_apply_zero : b43 0 = (1 : 𝓞 K43) := by
  simpa [b43, basis43_vec_zero] using
    (Module.Basis.coe_mk basis43_linearIndependent basis43_span)

lemma b43_apply_one : b43 1 = omega43_int := by
  simpa [b43, basis43_vec_one] using
    (Module.Basis.coe_mk basis43_linearIndependent basis43_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K43 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b43Q : Module.Basis (Fin 2) ℚ K43 :=
  b43.localizationLocalization ℚ (nonZeroDivisors ℤ) K43

lemma b43Q_apply_zero : b43Q 0 = (1 : K43) := by
  rw [b43Q]
  simp [b43_apply_zero]

lemma b43Q_apply_one : b43Q 1 = omega43 := by
  rw [b43Q]
  simp [b43_apply_one]

/-- дискриминант ℚ-базиса b43Q равен -43 -/
lemma b43Q_discr : Algebra.discr ℚ b43Q = (-43 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, trace43_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, b43Q_apply_one,
      omega43_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, b43Q_apply_one,
      omega43_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 1 1 = -21 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_one]
    rw [← pow_two]
    exact omega43_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K43 равен -43 -/
lemma discr_K43 : NumberField.discr K43 = (-43 : ℤ) := by
  have hloc : (Algebra.discr ℤ b43 : ℚ) = Algebra.discr ℚ b43Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K43)
      (M := nonZeroDivisors ℤ) b43
    simpa [b43Q] using h.symm
  have hcast : ((Algebra.discr ℤ b43) : ℚ) = (-43 : ℚ) := by
    rw [hloc]
    exact b43Q_discr
  have hdiscZ : Algebra.discr ℤ b43 = (-43 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K43) b43
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K43 = 1 через Galois-версию Минковского.
-- |discr| = 43 > π², но M K43 = (2/π)·√43 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+11, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K43⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K43 — PID.
-- =====================================================================

/-- X^2 - X + 11 как многочлен над ℤ -/
abbrev pZ43 : ℤ[X] := X ^ 2 - X + (11 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K43 = 0, nrComplexPlaces K43 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast43 (ρ : K43 →+* ℝ) (n : ℤ) : ρ (n : K43) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K43)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K43: (2·ω−1)² = −43 -/
lemma no_real_embedding43 (φ : K43 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K43 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega43 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega43 - 1))
  have hneg : ρ ((2 * omega43 - 1) ^ 2) = (-43 : ℝ) := by
    rw [two_omega43_sub_one_sq]
    rw [show (-43 : K43) = ((-43 : ℤ) : K43) by norm_num]
    simpa using (ringHom_intCast43 ρ (-43 : ℤ))
  linarith

/-- вещественных комплексных вложений K43 нет -/
instance realEmbedding_empty43 : IsEmpty
    {φ : K43 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding43 φ hφ⟩

/-- у K43 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero43 : NumberField.InfinitePlace.nrRealPlaces K43 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K43)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one43 : NumberField.InfinitePlace.nrComplexPlaces K43 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K43
  rw [nrRealPlaces_zero43, finrank_K43] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K43 = (2/π)·√43 < 3 ⟹ ⌊M K43⌋₊ ≤ 2
-- =====================================================================

/-- M K43: граница Минковского (r₂ = 1, n = 2, |discr| = 43) -/
abbrev minkowskiM43 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K43 *
    ((Nat.factorial (Module.finrank ℚ K43) /
        (Module.finrank ℚ K43) ^ (Module.finrank ℚ K43)) *
      √|NumberField.discr K43|)

/-- M K43 = (2/π)·√43 -/
lemma minkowskiM43_eq : minkowskiM43 = (2 / π) * √(43 : ℝ) := by
  rw [minkowskiM43]
  rw [nrComplexPlaces_one43, finrank_K43, discr_K43]
  norm_num [Nat.factorial]
  ring_nf

/-- M K43 > 0 -/
lemma minkowskiM43_pos : 0 < minkowskiM43 := by
  rw [minkowskiM43_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq43 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K43 < 5 -/
lemma minkowskiM43_lt_five : minkowskiM43 < 5 := by
  rw [minkowskiM43_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(43 : ℝ)) ^ 2 < ((5 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 43), mul_pow]
    nlinarith [nine_lt_pi_sq43]
  have hlt : √(43 : ℝ) < (5 / 2) * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    linarith
  have hlt' : 2 * √(43 : ℝ) < 5 * π := by nlinarith
  rw [show (2 : ℝ) / π * √(43 : ℝ) = (2 * √(43 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K43⌋₊ ≤ 4 -/
lemma minkowskiM43_floor_le_four : ⌊minkowskiM43⌋₊ ≤ 4 := by
  have hfl5 : ⌊minkowskiM43⌋₊ < 5 :=
    (Nat.floor_lt (le_of_lt minkowskiM43_pos)).2 minkowskiM43_lt_five
  exact Nat.lt_succ_iff.mp hfl5

-- ШАГ C: K43/ℚ — Galois (поле разложения сепарабельного f43)
-- =====================================================================

/-- f43 сепарабелен (характеристика 0) -/
lemma f43_separable : f43.Separable := Irreducible.separable f43_irreducible

/-- aeval ω f43 = 0 -/
lemma aeval_omega43_f43 : Polynomial.aeval (omega43 : K43) f43 = 0 := by
  calc
    Polynomial.aeval (omega43 : K43) f43 = omega43 ^ 2 - omega43 + (11 : K43) := by
      simp [f43]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega43_sq_sub

/-- ω — корень f43 -/
lemma omega43_rootSet : omega43 ∈ f43.rootSet K43 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f43_ne_zero, aeval_omega43_f43⟩

/-- 1 − ω — корень f43 -/
lemma conj43_rootSet : (1 - omega43 : K43) ∈ f43.rootSet K43 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f43_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma43_root_condition : f43.eval₂ (algebraMap ℚ K43) (1 - omega43) = 0)⟩

/-- K43 = ℚ[ω] -/
lemma omega43_adjoin_top : Algebra.adjoin ℚ ({omega43} : Set K43) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega43).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f43) p⟩

/-- разложение f43 над K43 -/
lemma f43_map_eq_prod :
    f43.map (algebraMap ℚ K43) = (X - C (omega43 : K43)) * (X - C (1 - omega43)) := by
  have hL : f43.map (algebraMap ℚ K43) = (X ^ 2 - X + (11 : K43[X])) := by
    simp [f43]
  rw [hL]
  rw [show (11 : K43[X]) = C (11 : K43) by
    rw [show (11 : K43) = ((11 : ℕ) : K43) by norm_num]
    rw [show (11 : K43[X]) = ((11 : ℕ) : K43[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K43) (n := 11)).symm]
  have hsum : ((1 - omega43) + omega43 : K43) = 1 := by ring
  have hfac : (X - C (omega43 : K43)) * (X - C (1 - omega43)) = X ^ 2 - X + C (11 : K43) := by
    rw [show (X - C (omega43 : K43)) * (X - C (1 - omega43)) =
        X * X - X * (C ((1 - omega43) : K43) + C (omega43 : K43)) +
          C (omega43 : K43) * C ((1 - omega43) : K43) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega43_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f43 — расщепляющий многочлен для K43/ℚ -/
instance f43_IsSplittingField : f43.IsSplittingField ℚ K43 := by
  refine ⟨?_, ?_⟩
  · rw [f43_map_eq_prod]
    exact (Splits.X_sub_C (omega43 : K43)).mul (Splits.X_sub_C (1 - omega43))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega43} : Set K43) ≤ Algebra.adjoin ℚ (f43.rootSet K43) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega43_rootSet)
      rw [← omega43_adjoin_top]
      exact hmono

/-- K43/ℚ — Galois -/
instance : IsGalois ℚ K43 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K43) (p := f43) f43_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega43_int) = pZ43
-- =====================================================================

/-- minpoly ℚ ω = f43 -/
lemma minpolyQ_omega43 : minpoly ℚ (omega43 : K43) = f43 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K43) (x := omega43) (p := f43)
    f43_irreducible aeval_omega43_f43 f43_monic).symm

/-- aeval θ pZ43 = 0 в кольце целых -/
lemma aeval_theta_pZ43 : Polynomial.aeval (omega43_int : 𝓞 K43) pZ43 = 0 := by
  have hsub : (omega43_int : 𝓞 K43) ^ 2 - omega43_int + (11 : 𝓞 K43) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega43_sq_sub
  simpa [pZ43, Polynomial.aeval_def] using hsub

lemma pZ43_natDegree : pZ43.natDegree = 2 := by
  unfold pZ43
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (11 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (11 : ℤ[X]) = X ^ 2 + (-X + (11 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ43_monic : pZ43.Monic := by
  unfold Monic leadingCoeff
  rw [pZ43_natDegree]
  norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega43_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega43_int : 𝓞 K43) := by
  exact ⟨pZ43, pZ43_monic, aeval_theta_pZ43⟩

/-- minpoly ℤ omega43_int = pZ43 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega43 : minpoly ℤ (omega43_int : 𝓞 K43) = pZ43 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K43) ℚ K43
    (s := omega43_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = f43 := by
    simpa [minpolyQ_omega43] using hfl.symm
  have hpZmap : pZ43.map (algebraMap ℤ ℚ) = f43 := by
    simp [pZ43, f43]
  have hmapeq : (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = pZ43.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = f43 := hmap
      _ = pZ43.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K43 = ℤ[ω]), см. integral_basis43_internal
-- =====================================================================

/-- ℤ[omega43_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega43_int} : Set (𝓞 K43)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis43_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K43) := Algebra.adjoin ℤ ({omega43_int} : Set (𝓞 K43))
  have hSt : omega43_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega43_int)
  have hScalar (k : ℤ) : (k : 𝓞 K43) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega43_one : RingOfIntegers.exponent (omega43_int : 𝓞 K43) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega43_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ43 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ43 mod 2 = q2 -/
lemma pZ43_mod2 : map (Int.castRingHom (ZMod 2)) pZ43 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ43.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ43_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega43_int : 𝓞 K43)))).toFinset
  rw [minpolyZ_omega43]
  rw [pZ43_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================

-- =====================================================================
-- ШАГ F3: qq3 = X^2 - X + C(2) mod 3 неприводим (3 инертен в K43)
-- =====================================================================

/-- qq3 = X^2 - X + C(2) в (ZMod 3)[X] -/
abbrev qq3 : (ZMod 3)[X] := X ^ 2 - X + C (2 : ZMod 3)

lemma qq3_natDegree : qq3.natDegree = 2 := by
  unfold qq3
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  have htail : (-X + C (2 : ZMod 3) : (ZMod 3)[X]).natDegree = 1 := by
    have h : (-X + C (2 : ZMod 3) : (ZMod 3)[X]) = -(X - C (2 : ZMod 3)) := by ring
    rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [show X ^ 2 - X + C (2 : ZMod 3) = X ^ 2 + (-X + C (2 : ZMod 3)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (2 : ZMod 3)))]
  · exact hdegX2
  · rw [htail, hdegX2]
    norm_num

lemma qq3_no_root (x : ZMod 3) : qq3.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 3 := ZMod.val_lt x
  interval_cases x.val <;> simp [qq3] <;> decide

lemma qq3_monic : qq3.Monic := by
  unfold Monic leadingCoeff
  rw [qq3_natDegree]
  norm_num [qq3, coeff_X_pow, coeff_X, coeff_C]

lemma qq3_ne_zero : qq3 ≠ 0 := qq3_monic.ne_zero

lemma qq3_irreducible : Irreducible (qq3 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [qq3_natDegree]
    norm_num
  · intro x hx
    exact qq3_no_root x (IsRoot.def.mp hx)

lemma qq3_coeff0 : qq3.coeff 0 = (2 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq3_coeff1 : qq3.coeff 1 = (-1 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq3_coeff2 : qq3.coeff 2 = (1 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

/-- pZ43 mod 3 = qq3 -/
lemma pZ43_mod3 : map (Int.castRingHom (ZMod 3)) pZ43 = qq3 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [qq3_coeff0]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [qq3_coeff1]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [qq3_coeff2]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ43.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ43_natDegree]; omega)
    have hz2 : qq3.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [qq3_natDegree]; omega)
    simp [hz1, hz2]

/-- qq3 ∈ monicFactorsMod ω 3 -/
lemma qq3_mem_monicFactors : qq3 ∈ RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 3 := by
  change qq3 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega43_int : 𝓞 K43)))).toFinset
  rw [minpolyZ_omega43]
  rw [pZ43_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff qq3_ne_zero]
  exact ⟨qq3_irreducible, qq3_monic, dvd_rfl⟩


-- =====================================================================
-- ШАГ G: Galois-Минковский: p=2: (2) = (2, pZ43(ω)) главный; p=3 инертен: 3^2 > 4.
-- =====================================================================

/-- 2 не делит exponent ω -/
lemma hp243 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega43_int : 𝓞 K43) := by
  rw [exponent_omega43_one]
  norm_num

/-- 3 не делит exponent ω -/
lemma hp343 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega43_int : 𝓞 K43) := by
  rw [exponent_omega43_one]
  norm_num

/-- map pZ43 mod 2 ∈ monicFactorsMod ω 2 -/
lemma pZ43_mod2_mem : Polynomial.map (Int.castRingHom (ZMod 2)) pZ43 ∈
    RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 2 := by
  rw [pZ43_mod2]
  exact q2_mem_monicFactors

/-- KD-простой над (2) равен (2): (2, pZ43(ω)) = (2), так как pZ43(ω) = 0 -/
lemma KD2_eq_span_two :
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K43) (θ := omega43_int)
        (p := 2) hp243).symm
      ⟨Polynomial.map (Int.castRingHom (ZMod 2)) pZ43, pZ43_mod2_mem⟩ : Ideal (𝓞 K43)) =
    Ideal.span ({(2 : 𝓞 K43)} : Set (𝓞 K43)) := by
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K43) (θ := omega43_int) (p := 2) hp243 (Q := pZ43) pZ43_mod2_mem]
  rw [aeval_theta_pZ43]
  exact span_pair_zero_eq (a := (2 : 𝓞 K43))

/-- 𝓞 K43 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois43 : IsPrincipalIdealRing (𝓞 K43) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K43) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le4 : ⌊minkowskiM43⌋₊ ≤ 4 := minkowskiM43_floor_le_four
  have hp_le_floor : p ≤ ⌊minkowskiM43⌋₊ := by
    simpa [minkowskiM43] using hpIcc.2
  have hp_le4 : p ≤ 4 := le_trans hp_le_floor hfloor_le4
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: инертен: простой над (2) есть (2), он главный
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K43) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K43) (θ := omega43_int)
        (p := 2) hp243).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) pZ43, pZ43_mod2_mem⟩
    refine ⟨(P0 : Ideal (𝓞 K43)), P0.2, ?_⟩
    right
    refine ⟨(2 : 𝓞 K43), ?_⟩
    change ↑P0 = Ideal.span ({(2 : 𝓞 K43)} : Set (𝓞 K43))
    exact KD2_eq_span_two
  · -- p = 3: инертен: 3^2 = 9 > 4 ≥ ⌊M K43⌋₊
    let P0 : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K43) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K43) (θ := omega43_int)
        (p := 3) hp343).symm
        ⟨qq3, qq3_mem_monicFactors⟩
    refine ⟨(P0 : Ideal (𝓞 K43)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K43)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K43) (θ := omega43_int) (p := 3) hp343 (Q := qq3) qq3_mem_monicFactors
      rw [qq3_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le4 (by norm_num : (4 : ℕ) < 9)
  · -- p = 4: не простое
    norm_num at hpprime

/-- classNumber K43 = 1: безусловный свидетель для p = 43 -/
theorem witness43_classNumber_one : NumberField.classNumber K43 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K43)).mpr ringOfIntegers_PID_galois43

end K43

namespace K67


/-- f67 = X^2 - X + 17 : минимальный многочлен omega = (1+sqrt(-67))/2 -/
abbrev f67 : ℚ[X] := X ^ 2 - X + 17

lemma f67_natDegree : f67.natDegree = 2 := by
  unfold f67
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (17 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (17 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (17 : ℚ[X]) = X ^ 2 + (-X + (17 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (17 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f67_eval_ne_zero (x : ℚ) : f67.eval x ≠ 0 := by
  intro h
  simp [f67] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f67_ne_zero : f67 ≠ 0 := by
  intro h
  have hnd := f67_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f67_irreducible : Irreducible f67 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f67_natDegree]
    norm_num
  · intro x hx
    exact f67_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f67) := ⟨f67_irreducible⟩

/-- K67 = Q(omega), omega = (1+sqrt(-67))/2 -/
abbrev K67 : Type := AdjoinRoot f67

/-- omega67 : корень f67 в K67 -/
abbrev omega67 : K67 := AdjoinRoot.root f67

lemma omega67_sq_sub : omega67 ^ 2 - omega67 + (17 : K67) = 0 := by
  have h := AdjoinRoot.eval₂_root f67
  simpa [f67, omega67] using h

lemma omega67_isIntegral : IsIntegral ℤ (omega67 : K67) := by
  refine ⟨X ^ 2 - X + (17 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 17 : ℤ[X])
    have hnd : (X ^ 2 - X + (17 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (17 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (17 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (17 : ℤ[X]) = X ^ 2 + (-X + (17 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (17 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega67 (X^2 - X + 17 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K67) omega67 (X ^ 2 - X + (17 : ℤ[X])) = 0
    simp [omega67_sq_sub]

/-- omega67 как элемент кольца целых -/
def omega67_int : 𝓞 K67 := ⟨omega67, omega67_isIntegral⟩

@[simp] lemma coe_omega67_int : (omega67_int : K67) = omega67 := rfl

lemma finrank_K67 : Module.finrank ℚ K67 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f67) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f67) f67_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f67_natDegree

-- =====================================================================
-- Шаг: (1, omega67) — ℤ-базис 𝓞 K67. Подготовительные леммы.
-- =====================================================================

lemma f67_monic : f67.Monic := by
  unfold f67 Monic leadingCoeff
  rw [f67_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f67_nextCoeff : f67.nextCoeff = (-1 : ℚ) := by
  unfold f67 Polynomial.nextCoeff
  rw [f67_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega67^2 = omega67 - 17 -/
lemma omega67_sq : omega67 ^ 2 = omega67 - (17 : K67) := by
  apply eq_sub_of_add_eq
  calc
    omega67 ^ 2 + 17 = (omega67 ^ 2 - omega67 + 17) + omega67 := by ring
    _ = omega67 := by rw [omega67_sq_sub, zero_add]

/-- 1 - omega67 — второй корень f67 -/
lemma conj67_root : (1 - omega67) ^ 2 - (1 - omega67) + (17 : K67) = 0 := by
  calc
    (1 - omega67) ^ 2 - (1 - omega67) + 17 = omega67 ^ 2 - omega67 + 17 := by ring
    _ = 0 := omega67_sq_sub

/-- (2*omega67 - 1)^2 = -67 -/
lemma two_omega67_sub_one_sq : (2 * omega67 - 1) ^ 2 = (-67 : K67) := by
  calc
    (2 * omega67 - 1) ^ 2 = 4 * omega67 ^ 2 - 4 * omega67 + 1 := by ring
    _ = 4 * (omega67 - 17) - 4 * omega67 + 1 := by rw [omega67_sq]
    _ = -67 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace67_one : Algebra.trace ℚ K67 (1 : K67) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K67) (x := (1 : ℚ))
  rw [show algebraMap ℚ K67 (1 : ℚ) = (1 : K67) by simp] at h
  rw [finrank_K67] at h
  norm_num at h
  exact h

/-- 1 - omega67 — корень f67 (условие для подъёма sigma) -/
lemma sigma67_root_condition : f67.eval₂ (algebraMap ℚ K67) (1 - omega67) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega67) f67 = (1 - omega67) ^ 2 - (1 - omega67) + (17 : K67) := by
      simp [f67]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj67_root

/-- нетривиальный автоморфизм колец K67: sigma(omega67) = 1 - omega67 -/
noncomputable def sigma67 : K67 →+* K67 :=
  AdjoinRoot.lift (algebraMap ℚ K67) (1 - omega67) sigma67_root_condition

@[simp] lemma sigma67_omega : sigma67 omega67 = 1 - omega67 := by
  simp [sigma67, omega67]

lemma sigma67_sq_omega : sigma67 (sigma67 omega67) = omega67 := by
  calc
    sigma67 (sigma67 omega67) = sigma67 (1 - omega67) := by rw [sigma67_omega]
    _ = 1 - (1 - omega67) := by simp [sigma67_omega]
    _ = omega67 := by ring

/-- произведение сопряжённых: omega67·(1-omega67) = 17 (норма omega67) -/
lemma omega67_mul_conj : omega67 * (1 - omega67) = (17 : K67) := by
  calc
    omega67 * (1 - omega67) = omega67 - omega67 ^ 2 := by ring
    _ = omega67 - (omega67 - 17) := by rw [omega67_sq]
    _ = 17 := by ring

-- =====================================================================
-- След omega67 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega67 равен 1 -/
lemma omega67_trace : Algebra.trace ℚ K67 omega67 = 1 := by
  let pb : PowerBasis ℚ K67 := AdjoinRoot.powerBasis (K := ℚ) (f := f67) f67_ne_zero
  have htrace : Algebra.trace ℚ K67 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K67) (pb := pb)
  have haeval : Polynomial.aeval omega67 f67 = 0 := by
    calc
      Polynomial.aeval omega67 f67 = omega67 ^ 2 - omega67 + (17 : K67) := by
        simp [f67]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega67_sq_sub
  have hmin : minpoly ℚ pb.gen = f67 := by
    change minpoly ℚ (AdjoinRoot.root f67) = f67
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K67) (x := omega67) (p := f67)
      f67_irreducible haeval f67_monic).symm
  calc
    Algebra.trace ℚ K67 omega67 = Algebra.trace ℚ K67 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f67_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma67_algebraMap (q : ℚ) :
    sigma67 (algebraMap ℚ K67 q) = algebraMap ℚ K67 q := by
  simpa [sigma67] using
    (AdjoinRoot.lift_of (f := f67) (i := algebraMap ℚ K67) (a := 1 - omega67)
      (h := sigma67_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma67_smul (q : ℚ) (x : K67) : sigma67 (q • x) = q • sigma67 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K67 => t * sigma67 x) (sigma67_algebraMap q)

/-- sigma координатной записи -/
lemma sigma67_coord (u v : ℚ) :
    sigma67 (u • (1 : K67) + v • omega67) = u • (1 : K67) + v • (1 - omega67) := by
  rw [map_add, sigma67_smul, sigma67_smul]
  rw [map_one, sigma67_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma67_int (y : 𝓞 K67) : 𝓞 K67 :=
  ⟨sigma67 (y : K67), map_isIntegral_int (f := sigma67) y.2⟩

@[simp] lemma coe_sigma67_int (y : 𝓞 K67) : (sigma67_int y : K67) = sigma67 (y : K67) := rfl

-- =====================================================================
-- ℚ-базис (1, omega67) поля K67
-- =====================================================================

/-- PowerBasis K67 над ℚ с генератором omega67 -/
noncomputable def pb67 : PowerBasis ℚ K67 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f67) f67_ne_zero

lemma pb67_dim : pb67.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f67) f67_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f67_natDegree]

/-- ℚ-базис (1, omega67) поля K67 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K67 := pb67.basis.reindex (finCongr pb67_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K67) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb67_dim).symm (0 : Fin 2) = ⟨0, by rw [pb67_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb67.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega67 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb67_dim).symm (1 : Fin 2) = ⟨1, by rw [pb67_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb67.basis_eq_pow, pow_one]
  change AdjoinRoot.root f67 = omega67
  rfl

/-- представление любого элемента K67 в базисе (1, ω) -/
lemma coord_two (z : K67) : ∃ u v : ℚ, z = u • (1 : K67) + v • omega67 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K67) + bQ.repr z 1 • omega67 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K67) + v • omega67 = algebraMap ℚ K67 u + algebraMap ℚ K67 v * omega67 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K67 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K67 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K67) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K67 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K67) = 0 := by
      have h1 := congrArg (algebraMap ℚ K67) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K67).comp (algebraMap ℤ ℚ) = algebraMap ℤ K67 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K67 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K67) (algebraMap ℚ K67 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K67, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K67 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K67 :=
  ⟨algebraMap ℚ K67 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K67) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K67) = algebraMap ℚ K67 (k : ℚ) := rfl

/-- (k : K67) = algebraMap ℚ K67 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K67 (z : ℚ) = (z : K67) := by
  have hT : (algebraMap ℚ K67).comp (algebraMap ℤ ℚ) = algebraMap ℤ K67 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K67) : K67) = (k : K67) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K67) : K67) = (k : K67) := by
  rfl

/-- (int_elem k : 𝓞 K67) = (k : 𝓞 K67) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K67) := by
  apply Subtype.ext
  change algebraMap ℚ K67 (k : ℚ) = ((k : 𝓞 K67) : K67)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 67v и 67v² целые ⇒ v целое (67 простое)
-- =====================================================================

/-- 67v и 67v² целые ⇒ v целое (67 простое) -/
lemma int_of_mul_sq_int67 {v : ℚ} (h67v : ∃ m : ℤ, (m : ℚ) = 67 * v)
    (h67v2 : ∃ n : ℤ, (n : ℚ) = 67 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h67v with ⟨m, hm⟩
  rcases h67v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((67 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (67 * v) ^ 2 := by rw [hm]
      _ = (67 : ℚ) * (67 * v ^ 2) := by ring
      _ = (67 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((67 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 67 * n := Rat.intCast_injective hqq
  have h67div : (67 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp67 : Nat.Prime 67 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 67 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp67 m h67div
  have hdivz : (67 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (67 : ℚ) * (k : ℚ) = 67 * v := by
    have hkq' : ((67 * k : ℤ) : ℚ) = 67 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (67 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -67·v², (v·δ)·δ = -67·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -67v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega67 - 1)) ^ 2 = algebraMap ℚ K67 (-67 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K67 v * (2 * omega67 - 1)) ^ 2 =
        algebraMap ℚ K67 v ^ 2 * (2 * omega67 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K67 (v ^ 2) * (2 * omega67 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K67 (v ^ 2) * (-67 : K67) := by rw [two_omega67_sub_one_sq]
    _ = algebraMap ℚ K67 (v ^ 2) * algebraMap ℚ K67 (-67 : ℚ) := by
      rw [show (-67 : K67) = algebraMap ℚ K67 (-67 : ℚ) by norm_num]
    _ = algebraMap ℚ K67 (v ^ 2 * -67) := by rw [← map_mul]
    _ = algebraMap ℚ K67 (-67 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -67v -/
lemma coord_mul_delta67 (v : ℚ) :
    (v • (2 * omega67 - 1)) * (2 * omega67 - 1) = algebraMap ℚ K67 (-67 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K67 v * (2 * omega67 - 1)) * (2 * omega67 - 1) =
        algebraMap ℚ K67 v * ((2 * omega67 - 1) * (2 * omega67 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K67 v * (2 * omega67 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K67 v * (-67 : K67) := by rw [two_omega67_sub_one_sq]
    _ = algebraMap ℚ K67 v * algebraMap ℚ K67 (-67 : ℚ) := by
      rw [show (-67 : K67) = algebraMap ℚ K67 (-67 : ℚ) by norm_num]
    _ = algebraMap ℚ K67 (-67 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma67_sub_coord (u v : ℚ) :
    (u • (1 : K67) + v • omega67) - sigma67 (u • (1 : K67) + v • omega67) =
      v • (2 * omega67 - 1) := by
  rw [sigma67_coord]
  calc
    (u • (1 : K67) + v • omega67) - (u • (1 : K67) + v • (1 - omega67)) =
        v • omega67 - v • (1 - omega67) := by abel
    _ = v • (omega67 - (1 - omega67)) := by rw [← smul_sub]
    _ = v • (2 * omega67 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral67 {x0 : 𝓞 K67} {u v : ℚ}
    (hz : (x0 : K67) = u • (1 : K67) + v • omega67) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K67 := x0 - sigma67_int x0
  let d0 : 𝓞 K67 := (2 : 𝓞 K67) * omega67_int - 1
  have hy : (y0 : K67) = v • (2 * omega67 - 1) := by
    change (x0 : K67) - (sigma67_int x0 : K67) = v • (2 * omega67 - 1)
    change (x0 : K67) - sigma67 (x0 : K67) = v • (2 * omega67 - 1)
    rw [hz, sigma67_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K67) : K67) = algebraMap ℚ K67 (-67 * v ^ 2) := by
    change (y0 : K67) * (y0 : K67) = algebraMap ℚ K67 (-67 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K67 (-67 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-67 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 67 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K67) : K67) = algebraMap ℚ K67 (-67 * v) := by
    change (y0 : K67) * (2 * omega67 - 1) = algebraMap ℚ K67 (-67 * v)
    rw [hy]
    exact coord_mul_delta67 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K67 (-67 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-67 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 67 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int67 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral67 {x0 : 𝓞 K67} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K67) = u • (1 : K67) + v • omega67) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K67 := x0 - int_elem k * omega67_int
  have ht : (t0 : K67) = algebraMap ℚ K67 u := by
    change (x0 : K67) - algebraMap ℚ K67 (k : ℚ) * omega67 = algebraMap ℚ K67 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K67 v = algebraMap ℚ K67 (k : ℚ) :=
      (congrArg (algebraMap ℚ K67) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K67 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω67) — ℤ-порождающая 𝓞 K67: каждый x = a + b·ω67, a,b ∈ ℤ -/
lemma integral_basis67 (x0 : 𝓞 K67) : ∃ a b : ℤ,
    (x0 : K67) = algebraMap ℚ K67 (a : ℚ) + algebraMap ℚ K67 (b : ℚ) * omega67 := by
  rcases coord_two (x0 : K67) with ⟨u, v, hz⟩
  rcases v_integer_of_integral67 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral67 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- след omega67^2 = -33
-- =====================================================================

/-- след omega67^2 равен -33 -/
lemma omega67_sq_trace : Algebra.trace ℚ K67 (omega67 ^ 2) = -33 := by
  have h17 : Algebra.trace ℚ K67 (17 : K67) = 34 := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K67) (x := (17 : ℚ))
    rw [show algebraMap ℚ K67 (17 : ℚ) = (17 : K67) by norm_num] at h
    rw [finrank_K67] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K67 (omega67 ^ 2) = Algebra.trace ℚ K67 (omega67 - (17 : K67)) := by
      rw [omega67_sq]
    _ = Algebra.trace ℚ K67 omega67 - Algebra.trace ℚ K67 (17 : K67) := by
      rw [map_sub]
    _ = -33 := by
      rw [omega67_trace, h17]
      norm_num

-- =====================================================================
-- (1, omega67) — ℤ-базис 𝓞 K67: явный Basis (Fin 2) ℤ (𝓞 K67)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis67_internal (x0 : 𝓞 K67) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega67_int := by
  rcases integral_basis67 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K67) = (int_elem a : K67) + (int_elem b : K67) * omega67
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega67_int -/
def basis67_vec (i : Fin 2) : 𝓞 K67 := if i = 0 then (1 : 𝓞 K67) else omega67_int

@[simp] lemma basis67_vec_zero : basis67_vec 0 = (1 : 𝓞 K67) := by
  simp [basis67_vec]

@[simp] lemma basis67_vec_one : basis67_vec 1 = omega67_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis67_vec, h]

/-- ℚ-независимость (1, ω) в K67 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K67 a + algebraMap ℚ K67 b * omega67 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis67_linearIndependent : LinearIndependent ℤ basis67_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K67) + (g 1 : 𝓞 K67) * omega67_int = 0 := by
    simpa [basis67_vec_zero, basis67_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K67) + ((g 1 : ℤ) : K67) * omega67 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K67 => (t : K67)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K67 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K67 ((g 1 : ℤ) : ℚ) * omega67 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K67:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega67) порождает 𝓞 K67 как ℤ-модуль -/
lemma basis67_span : ⊤ ≤ Submodule.span ℤ (Set.range basis67_vec) := by
  intro x hx
  rcases integral_basis67_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K67) = a • basis67_vec 0 := by
    simp [basis67_vec_zero]
  have hvb : (b : 𝓞 K67) * omega67_int = b • basis67_vec 1 := by
    simp [basis67_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b67 0 = 1, b67 1 = omega67_int -/
noncomputable def b67 : Module.Basis (Fin 2) ℤ (𝓞 K67) :=
  Module.Basis.mk basis67_linearIndependent basis67_span

lemma b67_apply_zero : b67 0 = (1 : 𝓞 K67) := by
  simpa [b67, basis67_vec_zero] using
    (Module.Basis.coe_mk basis67_linearIndependent basis67_span)

lemma b67_apply_one : b67 1 = omega67_int := by
  simpa [b67, basis67_vec_one] using
    (Module.Basis.coe_mk basis67_linearIndependent basis67_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K67 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b67Q : Module.Basis (Fin 2) ℚ K67 :=
  b67.localizationLocalization ℚ (nonZeroDivisors ℤ) K67

lemma b67Q_apply_zero : b67Q 0 = (1 : K67) := by
  rw [b67Q]
  simp [b67_apply_zero]

lemma b67Q_apply_one : b67Q 1 = omega67 := by
  rw [b67Q]
  simp [b67_apply_one]

/-- дискриминант ℚ-базиса b67Q равен -67 -/
lemma b67Q_discr : Algebra.discr ℚ b67Q = (-67 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b67Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b67Q_apply_zero, trace67_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b67Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b67Q_apply_zero, b67Q_apply_one,
      omega67_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b67Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b67Q_apply_zero, b67Q_apply_one,
      omega67_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b67Q i) 1 1 = -33 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b67Q_apply_one]
    rw [← pow_two]
    exact omega67_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K67 равен -67 -/
lemma discr_K67 : NumberField.discr K67 = (-67 : ℤ) := by
  have hloc : (Algebra.discr ℤ b67 : ℚ) = Algebra.discr ℚ b67Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K67)
      (M := nonZeroDivisors ℤ) b67
    simpa [b67Q] using h.symm
  have hcast : ((Algebra.discr ℤ b67) : ℚ) = (-67 : ℚ) := by
    rw [hloc]
    exact b67Q_discr
  have hdiscZ : Algebra.discr ℤ b67 = (-67 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K67) b67
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K67 = 1 через Galois-версию Минковского.
-- |discr| = 67 > π², но M K67 = (2/π)·√67 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+17, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K67⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K67 — PID.
-- =====================================================================

/-- X^2 - X + 17 как многочлен над ℤ -/
abbrev pZ67 : ℤ[X] := X ^ 2 - X + (17 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K67 = 0, nrComplexPlaces K67 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast67 (ρ : K67 →+* ℝ) (n : ℤ) : ρ (n : K67) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K67)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K67: (2·ω−1)² = −67 -/
lemma no_real_embedding67 (φ : K67 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K67 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega67 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega67 - 1))
  have hneg : ρ ((2 * omega67 - 1) ^ 2) = (-67 : ℝ) := by
    rw [two_omega67_sub_one_sq]
    rw [show (-67 : K67) = ((-67 : ℤ) : K67) by norm_num]
    simpa using (ringHom_intCast67 ρ (-67 : ℤ))
  linarith

/-- вещественных комплексных вложений K67 нет -/
instance realEmbedding_empty67 : IsEmpty
    {φ : K67 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding67 φ hφ⟩

/-- у K67 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero67 : NumberField.InfinitePlace.nrRealPlaces K67 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K67)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one67 : NumberField.InfinitePlace.nrComplexPlaces K67 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K67
  rw [nrRealPlaces_zero67, finrank_K67] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K67 = (2/π)·√67 < 3 ⟹ ⌊M K67⌋₊ ≤ 2
-- =====================================================================

/-- M K67: граница Минковского (r₂ = 1, n = 2, |discr| = 67) -/
abbrev minkowskiM67 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K67 *
    ((Nat.factorial (Module.finrank ℚ K67) /
        (Module.finrank ℚ K67) ^ (Module.finrank ℚ K67)) *
      √|NumberField.discr K67|)

/-- M K67 = (2/π)·√67 -/
lemma minkowskiM67_eq : minkowskiM67 = (2 / π) * √(67 : ℝ) := by
  rw [minkowskiM67]
  rw [nrComplexPlaces_one67, finrank_K67, discr_K67]
  norm_num [Nat.factorial]
  ring_nf

/-- M K67 > 0 -/
lemma minkowskiM67_pos : 0 < minkowskiM67 := by
  rw [minkowskiM67_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq67 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K67 < 6 -/
lemma minkowskiM67_lt_six : minkowskiM67 < 6 := by
  rw [minkowskiM67_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(67 : ℝ)) ^ 2 < ((6 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 67), mul_pow]
    nlinarith [nine_lt_pi_sq67]
  have hlt : √(67 : ℝ) < 3 * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    linarith
  have hlt' : 2 * √(67 : ℝ) < 6 * π := by nlinarith
  rw [show (2 : ℝ) / π * √(67 : ℝ) = (2 * √(67 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K67⌋₊ ≤ 5 -/
lemma minkowskiM67_floor_le_five : ⌊minkowskiM67⌋₊ ≤ 5 := by
  have hfl6 : ⌊minkowskiM67⌋₊ < 6 :=
    (Nat.floor_lt (le_of_lt minkowskiM67_pos)).2 minkowskiM67_lt_six
  exact Nat.lt_succ_iff.mp hfl6

-- ШАГ C: K67/ℚ — Galois (поле разложения сепарабельного f67)
-- =====================================================================

/-- f67 сепарабелен (характеристика 0) -/
lemma f67_separable : f67.Separable := Irreducible.separable f67_irreducible

/-- aeval ω f67 = 0 -/
lemma aeval_omega67_f67 : Polynomial.aeval (omega67 : K67) f67 = 0 := by
  calc
    Polynomial.aeval (omega67 : K67) f67 = omega67 ^ 2 - omega67 + (17 : K67) := by
      simp [f67]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega67_sq_sub

/-- ω — корень f67 -/
lemma omega67_rootSet : omega67 ∈ f67.rootSet K67 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f67_ne_zero, aeval_omega67_f67⟩

/-- 1 − ω — корень f67 -/
lemma conj67_rootSet : (1 - omega67 : K67) ∈ f67.rootSet K67 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f67_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma67_root_condition : f67.eval₂ (algebraMap ℚ K67) (1 - omega67) = 0)⟩

/-- K67 = ℚ[ω] -/
lemma omega67_adjoin_top : Algebra.adjoin ℚ ({omega67} : Set K67) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega67).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f67) p⟩

/-- разложение f67 над K67 -/
lemma f67_map_eq_prod :
    f67.map (algebraMap ℚ K67) = (X - C (omega67 : K67)) * (X - C (1 - omega67)) := by
  have hL : f67.map (algebraMap ℚ K67) = (X ^ 2 - X + (17 : K67[X])) := by
    simp [f67]
  rw [hL]
  rw [show (17 : K67[X]) = C (17 : K67) by
    rw [show (17 : K67) = ((17 : ℕ) : K67) by norm_num]
    rw [show (17 : K67[X]) = ((17 : ℕ) : K67[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K67) (n := 17)).symm]
  have hsum : ((1 - omega67) + omega67 : K67) = 1 := by ring
  have hfac : (X - C (omega67 : K67)) * (X - C (1 - omega67)) = X ^ 2 - X + C (17 : K67) := by
    rw [show (X - C (omega67 : K67)) * (X - C (1 - omega67)) =
        X * X - X * (C ((1 - omega67) : K67) + C (omega67 : K67)) +
          C (omega67 : K67) * C ((1 - omega67) : K67) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega67_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f67 — расщепляющий многочлен для K67/ℚ -/
instance f67_IsSplittingField : f67.IsSplittingField ℚ K67 := by
  refine ⟨?_, ?_⟩
  · rw [f67_map_eq_prod]
    exact (Splits.X_sub_C (omega67 : K67)).mul (Splits.X_sub_C (1 - omega67))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega67} : Set K67) ≤ Algebra.adjoin ℚ (f67.rootSet K67) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega67_rootSet)
      rw [← omega67_adjoin_top]
      exact hmono

/-- K67/ℚ — Galois -/
instance : IsGalois ℚ K67 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K67) (p := f67) f67_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega67_int) = pZ67
-- =====================================================================

/-- minpoly ℚ ω = f67 -/
lemma minpolyQ_omega67 : minpoly ℚ (omega67 : K67) = f67 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K67) (x := omega67) (p := f67)
    f67_irreducible aeval_omega67_f67 f67_monic).symm

/-- aeval θ pZ67 = 0 в кольце целых -/
lemma aeval_theta_pZ67 : Polynomial.aeval (omega67_int : 𝓞 K67) pZ67 = 0 := by
  have hsub : (omega67_int : 𝓞 K67) ^ 2 - omega67_int + (17 : 𝓞 K67) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega67_sq_sub
  simpa [pZ67, Polynomial.aeval_def] using hsub

lemma pZ67_natDegree : pZ67.natDegree = 2 := by
  unfold pZ67
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (17 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (17 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (17 : ℤ[X]) = X ^ 2 + (-X + (17 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (17 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ67_monic : pZ67.Monic := by
  unfold Monic leadingCoeff
  rw [pZ67_natDegree]
  norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega67_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega67_int : 𝓞 K67) := by
  exact ⟨pZ67, pZ67_monic, aeval_theta_pZ67⟩

/-- minpoly ℤ omega67_int = pZ67 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega67 : minpoly ℤ (omega67_int : 𝓞 K67) = pZ67 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K67) ℚ K67
    (s := omega67_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega67_int : 𝓞 K67)).map (algebraMap ℤ ℚ) = f67 := by
    simpa [minpolyQ_omega67] using hfl.symm
  have hpZmap : pZ67.map (algebraMap ℤ ℚ) = f67 := by
    simp [pZ67, f67]
  have hmapeq : (minpoly ℤ (omega67_int : 𝓞 K67)).map (algebraMap ℤ ℚ) = pZ67.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega67_int : 𝓞 K67)).map (algebraMap ℤ ℚ) = f67 := hmap
      _ = pZ67.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K67 = ℤ[ω]), см. integral_basis67_internal
-- =====================================================================

/-- ℤ[omega67_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega67_int} : Set (𝓞 K67)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis67_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K67) := Algebra.adjoin ℤ ({omega67_int} : Set (𝓞 K67))
  have hSt : omega67_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega67_int)
  have hScalar (k : ℤ) : (k : 𝓞 K67) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega67_one : RingOfIntegers.exponent (omega67_int : 𝓞 K67) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega67_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ67 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ67 mod 2 = q2 -/
lemma pZ67_mod2 : map (Int.castRingHom (ZMod 2)) pZ67 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ67.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ67_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega67_int : 𝓞 K67) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega67_int : 𝓞 K67)))).toFinset
  rw [minpolyZ_omega67]
  rw [pZ67_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================

-- =====================================================================
-- ШАГ F3: qq3 = X^2 - X + C(2) mod 3 неприводим (3 инертен в K67)
-- =====================================================================

/-- qq3 = X^2 - X + C(2) в (ZMod 3)[X] -/
abbrev qq3 : (ZMod 3)[X] := X ^ 2 - X + C (2 : ZMod 3)

lemma qq3_natDegree : qq3.natDegree = 2 := by
  unfold qq3
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  have htail : (-X + C (2 : ZMod 3) : (ZMod 3)[X]).natDegree = 1 := by
    have h : (-X + C (2 : ZMod 3) : (ZMod 3)[X]) = -(X - C (2 : ZMod 3)) := by ring
    rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [show X ^ 2 - X + C (2 : ZMod 3) = X ^ 2 + (-X + C (2 : ZMod 3)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (2 : ZMod 3)))]
  · exact hdegX2
  · rw [htail, hdegX2]
    norm_num

lemma qq3_no_root (x : ZMod 3) : qq3.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 3 := ZMod.val_lt x
  interval_cases x.val <;> simp [qq3] <;> decide

lemma qq3_monic : qq3.Monic := by
  unfold Monic leadingCoeff
  rw [qq3_natDegree]
  norm_num [qq3, coeff_X_pow, coeff_X, coeff_C]

lemma qq3_ne_zero : qq3 ≠ 0 := qq3_monic.ne_zero

lemma qq3_irreducible : Irreducible (qq3 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [qq3_natDegree]
    norm_num
  · intro x hx
    exact qq3_no_root x (IsRoot.def.mp hx)

lemma qq3_coeff0 : qq3.coeff 0 = (2 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq3_coeff1 : qq3.coeff 1 = (-1 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq3_coeff2 : qq3.coeff 2 = (1 : ZMod 3) := by
  rw [show qq3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

/-- pZ67 mod 3 = qq3 -/
lemma pZ67_mod3 : map (Int.castRingHom (ZMod 3)) pZ67 = qq3 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [qq3_coeff0]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [qq3_coeff1]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [qq3_coeff2]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ67.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ67_natDegree]; omega)
    have hz2 : qq3.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [qq3_natDegree]; omega)
    simp [hz1, hz2]

/-- qq3 ∈ monicFactorsMod ω 3 -/
lemma qq3_mem_monicFactors : qq3 ∈ RingOfIntegers.monicFactorsMod (omega67_int : 𝓞 K67) 3 := by
  change qq3 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega67_int : 𝓞 K67)))).toFinset
  rw [minpolyZ_omega67]
  rw [pZ67_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff qq3_ne_zero]
  exact ⟨qq3_irreducible, qq3_monic, dvd_rfl⟩


-- =====================================================================
-- ШАГ F5: qq5 = X^2 - X + C(2) mod 5 неприводим (5 инертен в K67)
-- =====================================================================

/-- qq5 = X^2 - X + C(2) в (ZMod 5)[X] -/
abbrev qq5 : (ZMod 5)[X] := X ^ 2 - X + C (2 : ZMod 5)

lemma qq5_natDegree : qq5.natDegree = 2 := by
  unfold qq5
  have hdegX2 : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 5)))
  have htail : (-X + C (2 : ZMod 5) : (ZMod 5)[X]).natDegree = 1 := by
    have h : (-X + C (2 : ZMod 5) : (ZMod 5)[X]) = -(X - C (2 : ZMod 5)) := by ring
    rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
  rw [show X ^ 2 - X + C (2 : ZMod 5) = X ^ 2 + (-X + C (2 : ZMod 5)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (2 : ZMod 5)))]
  · exact hdegX2
  · rw [htail, hdegX2]
    norm_num

lemma qq5_no_root (x : ZMod 5) : qq5.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 5) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 5 := ZMod.val_lt x
  interval_cases x.val <;> simp [qq5] <;> decide

lemma qq5_monic : qq5.Monic := by
  unfold Monic leadingCoeff
  rw [qq5_natDegree]
  norm_num [qq5, coeff_X_pow, coeff_X, coeff_C]

lemma qq5_ne_zero : qq5 ≠ 0 := qq5_monic.ne_zero

lemma qq5_irreducible : Irreducible (qq5 : (ZMod 5)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [qq5_natDegree]
    norm_num
  · intro x hx
    exact qq5_no_root x (IsRoot.def.mp hx)

lemma qq5_coeff0 : qq5.coeff 0 = (2 : ZMod 5) := by
  rw [show qq5 = X ^ 2 - X + C (2 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq5_coeff1 : qq5.coeff 1 = (-1 : ZMod 5) := by
  rw [show qq5 = X ^ 2 - X + C (2 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

lemma qq5_coeff2 : qq5.coeff 2 = (1 : ZMod 5) := by
  rw [show qq5 = X ^ 2 - X + C (2 : ZMod 5) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C]
  norm_num

/-- pZ67 mod 5 = qq5 -/
lemma pZ67_mod5 : map (Int.castRingHom (ZMod 5)) pZ67 = qq5 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [qq5_coeff0]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [qq5_coeff1]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [qq5_coeff2]
    norm_num [pZ67, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ67.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ67_natDegree]; omega)
    have hz2 : qq5.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [qq5_natDegree]; omega)
    simp [hz1, hz2]

/-- qq5 ∈ monicFactorsMod ω 5 -/
lemma qq5_mem_monicFactors : qq5 ∈ RingOfIntegers.monicFactorsMod (omega67_int : 𝓞 K67) 5 := by
  change qq5 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 5)) (minpoly ℤ (omega67_int : 𝓞 K67)))).toFinset
  rw [minpolyZ_omega67]
  rw [pZ67_mod5]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff qq5_ne_zero]
  exact ⟨qq5_irreducible, qq5_monic, dvd_rfl⟩


-- =====================================================================
-- ШАГ G: Galois-Минковский: p=2: (2) главный; p=3,5 инертны: 9,25 > 5.
-- =====================================================================

/-- 2 не делит exponent ω -/
lemma hp267 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega67_int : 𝓞 K67) := by
  rw [exponent_omega67_one]
  norm_num

/-- 3 не делит exponent ω -/
lemma hp367 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega67_int : 𝓞 K67) := by
  rw [exponent_omega67_one]
  norm_num

/-- 5 не делит exponent ω -/
lemma hp567 : ¬ (5 : ℕ) ∣ RingOfIntegers.exponent (omega67_int : 𝓞 K67) := by
  rw [exponent_omega67_one]
  norm_num

/-- map pZ67 mod 2 ∈ monicFactorsMod ω 2 -/
lemma pZ67_mod2_mem : Polynomial.map (Int.castRingHom (ZMod 2)) pZ67 ∈
    RingOfIntegers.monicFactorsMod (omega67_int : 𝓞 K67) 2 := by
  rw [pZ67_mod2]
  exact q2_mem_monicFactors

/-- KD-простой над (2) равен (2) -/
lemma KD2_eq_span_two :
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K67) (θ := omega67_int)
        (p := 2) hp267).symm
      ⟨Polynomial.map (Int.castRingHom (ZMod 2)) pZ67, pZ67_mod2_mem⟩ : Ideal (𝓞 K67)) =
    Ideal.span ({(2 : 𝓞 K67)} : Set (𝓞 K67)) := by
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K67) (θ := omega67_int) (p := 2) hp267 (Q := pZ67) pZ67_mod2_mem]
  rw [aeval_theta_pZ67]
  exact span_pair_zero_eq (a := (2 : 𝓞 K67))

/-- 𝓞 K67 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois67 : IsPrincipalIdealRing (𝓞 K67) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K67) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le5 : ⌊minkowskiM67⌋₊ ≤ 5 := minkowskiM67_floor_le_five
  have hp_le_floor : p ≤ ⌊minkowskiM67⌋₊ := by
    simpa [minkowskiM67] using hpIcc.2
  have hp_le5 : p ≤ 5 := le_trans hp_le_floor hfloor_le5
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: инертен: простой над (2) есть (2), он главный
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K67) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K67) (θ := omega67_int)
        (p := 2) hp267).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) pZ67, pZ67_mod2_mem⟩
    refine ⟨(P0 : Ideal (𝓞 K67)), P0.2, ?_⟩
    right
    refine ⟨(2 : 𝓞 K67), ?_⟩
    change ↑P0 = Ideal.span ({(2 : 𝓞 K67)} : Set (𝓞 K67))
    exact KD2_eq_span_two
  · -- p = 3: инертен: 3^2 = 9 > 5 ≥ ⌊M K67⌋₊
    let P0 : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K67) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K67) (θ := omega67_int)
        (p := 3) hp367).symm
        ⟨qq3, qq3_mem_monicFactors⟩
    refine ⟨(P0 : Ideal (𝓞 K67)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K67)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K67) (θ := omega67_int) (p := 3) hp367 (Q := qq3) qq3_mem_monicFactors
      rw [qq3_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le5 (by norm_num : (5 : ℕ) < 9)
  · -- p = 4: не простое
    norm_num at hpprime
  · -- p = 5: инертен: 5^2 = 25 > 5 ≥ ⌊M K67⌋₊
    let P0 : (Ideal.span {(5 : ℤ)}).primesOver (𝓞 K67) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K67) (θ := omega67_int)
        (p := 5) hp567).symm
        ⟨qq5, qq5_mem_monicFactors⟩
    refine ⟨(P0 : Ideal (𝓞 K67)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K67)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K67) (θ := omega67_int) (p := 5) hp567 (Q := qq5) qq5_mem_monicFactors
      rw [qq5_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le5 (by norm_num : (5 : ℕ) < 25)

/-- classNumber K67 = 1: безусловный свидетель для p = 67 -/
theorem witness67_classNumber_one : NumberField.classNumber K67 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K67)).mpr ringOfIntegers_PID_galois67

end K67


-- ============================================================
-- ФИНАЛ: X_{T/2} = −(b+1)·classNumber K_p  (p = 11, 43, 67)
-- ============================================================

/-- p = 11, b = 2: X = Σ_{i<10} d_i·(−1)^i = −(2+1)·classNumber K11 -/
theorem xwm_X11 :
    (∑ i ∈ Finset.range 10, (wm_d11 i : ℤ) * wm_sgn i) =
      -((2 + 1 : ℕ) : ℤ) * (NumberField.classNumber WitnessMore.K11.K11) := by
  rw [wm_sum11, WitnessMore.K11.witness11_classNumber_one]
  norm_num

/-- p = 43, b = 3: X = Σ_{i<42} d_i·(−1)^i = −(3+1)·classNumber K43 -/
theorem xwm_X43 :
    (∑ i ∈ Finset.range 42, (wm_d43 i : ℤ) * wm_sgn i) =
      -((3 + 1 : ℕ) : ℤ) * (NumberField.classNumber WitnessMore.K43.K43) := by
  rw [wm_sum43, WitnessMore.K43.witness43_classNumber_one]
  norm_num

/-- p = 67, b = 2: X = Σ_{i<66} d_i·(−1)^i = −(2+1)·classNumber K67 -/
theorem xwm_X67 :
    (∑ i ∈ Finset.range 66, (wm_d67 i : ℤ) * wm_sgn i) =
      -((2 + 1 : ℕ) : ℤ) * (NumberField.classNumber WitnessMore.K67.K67) := by
  rw [wm_sum67, WitnessMore.K67.witness67_classNumber_one]
  norm_num

end WitnessMore

/-! ===== СЕКЦИЯ M1 (W11/W43 + wm-хвост; объединено при merge 08.09) ===== -/
namespace WitnessMore

namespace W11

/-- f11 = X^2 - X + 3 : минимальный многочлен omega = (1+sqrt(-11))/2 -/
abbrev f11 : ℚ[X] := X ^ 2 - X + 3

lemma f11_natDegree : f11.natDegree = 2 := by
  unfold f11
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (3 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℚ[X]) = X ^ 2 + (-X + (3 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f11_eval_ne_zero (x : ℚ) : f11.eval x ≠ 0 := by
  intro h
  simp [f11] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f11_ne_zero : f11 ≠ 0 := by
  intro h
  have hnd := f11_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f11_irreducible : Irreducible f11 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f11_natDegree]
    norm_num
  · intro x hx
    exact f11_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f11) := ⟨f11_irreducible⟩

/-- K11 = Q(omega), omega = (1+sqrt(-11))/2 -/
abbrev K11 : Type := AdjoinRoot f11

/-- omega11 : корень f11 в K11 -/
abbrev omega11 : K11 := AdjoinRoot.root f11

lemma omega11_sq_sub : omega11 ^ 2 - omega11 + (3 : K11) = 0 := by
  have h := AdjoinRoot.eval₂_root f11
  simpa [f11, omega11] using h

lemma omega11_isIntegral : IsIntegral ℤ (omega11 : K11) := by
  refine ⟨X ^ 2 - X + (3 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 3 : ℤ[X])
    have hnd : (X ^ 2 - X + (3 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega11 (X^2 - X + 3 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K11) omega11 (X ^ 2 - X + (3 : ℤ[X])) = 0
    simp [omega11_sq_sub]

/-- omega11 как элемент кольца целых -/
def omega11_int : 𝓞 K11 := ⟨omega11, omega11_isIntegral⟩

@[simp] lemma coe_omega11_int : (omega11_int : K11) = omega11 := rfl

lemma finrank_K11 : Module.finrank ℚ K11 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f11) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f11_natDegree

-- =====================================================================
-- Шаг: (1, omega11) — ℤ-базис 𝓞 K11. Подготовительные леммы.
-- =====================================================================

lemma f11_monic : f11.Monic := by
  unfold f11 Monic leadingCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f11_nextCoeff : f11.nextCoeff = (-1 : ℚ) := by
  unfold f11 Polynomial.nextCoeff
  rw [f11_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega11^2 = omega11 - 3 -/
lemma omega11_sq : omega11 ^ 2 = omega11 - (3 : K11) := by
  apply eq_sub_of_add_eq
  calc
    omega11 ^ 2 + 3 = (omega11 ^ 2 - omega11 + 3) + omega11 := by ring
    _ = omega11 := by rw [omega11_sq_sub, zero_add]

/-- 1 - omega11 — второй корень f11 -/
lemma conj11_root : (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) = 0 := by
  calc
    (1 - omega11) ^ 2 - (1 - omega11) + 3 = omega11 ^ 2 - omega11 + 3 := by ring
    _ = 0 := omega11_sq_sub

/-- (2*omega11 - 1)^2 = -11 -/
lemma two_omega11_sub_one_sq : (2 * omega11 - 1) ^ 2 = (-11 : K11) := by
  calc
    (2 * omega11 - 1) ^ 2 = 4 * omega11 ^ 2 - 4 * omega11 + 1 := by ring
    _ = 4 * (omega11 - 3) - 4 * omega11 + 1 := by rw [omega11_sq]
    _ = -11 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace11_one : Algebra.trace ℚ K11 (1 : K11) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (1 : ℚ))
  rw [show algebraMap ℚ K11 (1 : ℚ) = (1 : K11) by simp] at h
  rw [finrank_K11] at h
  norm_num at h
  exact h

/-- 1 - omega11 — корень f11 (условие для подъёма sigma) -/
lemma sigma11_root_condition : f11.eval₂ (algebraMap ℚ K11) (1 - omega11) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega11) f11 = (1 - omega11) ^ 2 - (1 - omega11) + (3 : K11) := by
      simp [f11]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj11_root

/-- нетривиальный автоморфизм колец K11: sigma(omega11) = 1 - omega11 -/
noncomputable def sigma11 : K11 →+* K11 :=
  AdjoinRoot.lift (algebraMap ℚ K11) (1 - omega11) sigma11_root_condition

@[simp] lemma sigma11_omega : sigma11 omega11 = 1 - omega11 := by
  simp [sigma11, omega11]

lemma sigma11_sq_omega : sigma11 (sigma11 omega11) = omega11 := by
  calc
    sigma11 (sigma11 omega11) = sigma11 (1 - omega11) := by rw [sigma11_omega]
    _ = 1 - (1 - omega11) := by simp [sigma11_omega]
    _ = omega11 := by ring

/-- произведение сопряжённых: omega11·(1-omega11) = 3 (норма omega11) -/
lemma omega11_mul_conj : omega11 * (1 - omega11) = (3 : K11) := by
  calc
    omega11 * (1 - omega11) = omega11 - omega11 ^ 2 := by ring
    _ = omega11 - (omega11 - 3) := by rw [omega11_sq]
    _ = 3 := by ring

-- =====================================================================
-- След omega11 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega11 равен 1 -/
lemma omega11_trace : Algebra.trace ℚ K11 omega11 = 1 := by
  let pb : PowerBasis ℚ K11 := AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero
  have htrace : Algebra.trace ℚ K11 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K11) (pb := pb)
  have haeval : Polynomial.aeval omega11 f11 = 0 := by
    calc
      Polynomial.aeval omega11 f11 = omega11 ^ 2 - omega11 + (3 : K11) := by
        simp [f11]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega11_sq_sub
  have hmin : minpoly ℚ pb.gen = f11 := by
    change minpoly ℚ (AdjoinRoot.root f11) = f11
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K11) (x := omega11) (p := f11)
      f11_irreducible haeval f11_monic).symm
  calc
    Algebra.trace ℚ K11 omega11 = Algebra.trace ℚ K11 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f11_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma11_algebraMap (q : ℚ) :
    sigma11 (algebraMap ℚ K11 q) = algebraMap ℚ K11 q := by
  simpa [sigma11] using
    (AdjoinRoot.lift_of (f := f11) (i := algebraMap ℚ K11) (a := 1 - omega11)
      (h := sigma11_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma11_smul (q : ℚ) (x : K11) : sigma11 (q • x) = q • sigma11 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K11 => t * sigma11 x) (sigma11_algebraMap q)

/-- sigma координатной записи -/
lemma sigma11_coord (u v : ℚ) :
    sigma11 (u • (1 : K11) + v • omega11) = u • (1 : K11) + v • (1 - omega11) := by
  rw [map_add, sigma11_smul, sigma11_smul]
  rw [map_one, sigma11_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma11_int (y : 𝓞 K11) : 𝓞 K11 :=
  ⟨sigma11 (y : K11), map_isIntegral_int (f := sigma11) y.2⟩

@[simp] lemma coe_sigma11_int (y : 𝓞 K11) : (sigma11_int y : K11) = sigma11 (y : K11) := rfl

-- =====================================================================
-- ℚ-базис (1, omega11) поля K11
-- =====================================================================

/-- PowerBasis K11 над ℚ с генератором omega11 -/
noncomputable def pb11 : PowerBasis ℚ K11 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero

lemma pb11_dim : pb11.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f11) f11_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f11_natDegree]

/-- ℚ-базис (1, omega11) поля K11 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K11 := pb11.basis.reindex (finCongr pb11_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K11) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (0 : Fin 2) = ⟨0, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega11 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb11_dim).symm (1 : Fin 2) = ⟨1, by rw [pb11_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb11.basis_eq_pow, pow_one]
  change AdjoinRoot.root f11 = omega11
  rfl

/-- представление любого элемента K11 в базисе (1, ω) -/
lemma coord_two (z : K11) : ∃ u v : ℚ, z = u • (1 : K11) + v • omega11 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K11) + bQ.repr z 1 • omega11 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K11) + v • omega11 = algebraMap ℚ K11 u + algebraMap ℚ K11 v * omega11 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K11 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K11) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K11 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K11) = 0 := by
      have h1 := congrArg (algebraMap ℚ K11) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K11 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K11) (algebraMap ℚ K11 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K11, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K11 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K11 :=
  ⟨algebraMap ℚ K11 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K11) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K11) = algebraMap ℚ K11 (k : ℚ) := rfl

/-- (k : K11) = algebraMap ℚ K11 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K11 (z : ℚ) = (z : K11) := by
  have hT : (algebraMap ℚ K11).comp (algebraMap ℤ ℚ) = algebraMap ℤ K11 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K11) : K11) = (k : K11) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K11) : K11) = (k : K11) := by
  rfl

/-- (int_elem k : 𝓞 K11) = (k : 𝓞 K11) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K11) := by
  apply Subtype.ext
  change algebraMap ℚ K11 (k : ℚ) = ((k : 𝓞 K11) : K11)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 11v и 11v² целые ⇒ v целое (11 простое)
-- =====================================================================

/-- 11v и 11v² целые ⇒ v целое (11 простое) -/
lemma int_of_mul_sq_int11 {v : ℚ} (h11v : ∃ m : ℤ, (m : ℚ) = 11 * v)
    (h11v2 : ∃ n : ℤ, (n : ℚ) = 11 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h11v with ⟨m, hm⟩
  rcases h11v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((11 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (11 * v) ^ 2 := by rw [hm]
      _ = (11 : ℚ) * (11 * v ^ 2) := by ring
      _ = (11 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((11 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 11 * n := Rat.intCast_injective hqq
  have h11div : (11 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp11 : Nat.Prime 11 := by norm_num
  have hdivnat : 11 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp11 m h11div
  have hdivz : (11 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (11 : ℚ) * (k : ℚ) = 11 * v := by
    have hkq' : ((11 * k : ℤ) : ℚ) = 11 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (11 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -11·v², (v·δ)·δ = -11·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -11v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega11 - 1)) ^ 2 = algebraMap ℚ K11 (-11 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) ^ 2 =
        algebraMap ℚ K11 v ^ 2 * (2 * omega11 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K11 (v ^ 2) * (2 * omega11 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K11 (v ^ 2) * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 (v ^ 2) * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (v ^ 2 * -11) := by rw [← map_mul]
    _ = algebraMap ℚ K11 (-11 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -11v -/
lemma coord_mul_delta11 (v : ℚ) :
    (v • (2 * omega11 - 1)) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K11 v * (2 * omega11 - 1)) * (2 * omega11 - 1) =
        algebraMap ℚ K11 v * ((2 * omega11 - 1) * (2 * omega11 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K11 v * (2 * omega11 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K11 v * (-11 : K11) := by rw [two_omega11_sub_one_sq]
    _ = algebraMap ℚ K11 v * algebraMap ℚ K11 (-11 : ℚ) := by
      rw [show (-11 : K11) = algebraMap ℚ K11 (-11 : ℚ) by norm_num]
    _ = algebraMap ℚ K11 (-11 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma11_sub_coord (u v : ℚ) :
    (u • (1 : K11) + v • omega11) - sigma11 (u • (1 : K11) + v • omega11) =
      v • (2 * omega11 - 1) := by
  rw [sigma11_coord]
  calc
    (u • (1 : K11) + v • omega11) - (u • (1 : K11) + v • (1 - omega11)) =
        v • omega11 - v • (1 - omega11) := by abel
    _ = v • (omega11 - (1 - omega11)) := by rw [← smul_sub]
    _ = v • (2 * omega11 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K11 := x0 - sigma11_int x0
  let d0 : 𝓞 K11 := (2 : 𝓞 K11) * omega11_int - 1
  have hy : (y0 : K11) = v • (2 * omega11 - 1) := by
    change (x0 : K11) - (sigma11_int x0 : K11) = v • (2 * omega11 - 1)
    change (x0 : K11) - sigma11 (x0 : K11) = v • (2 * omega11 - 1)
    rw [hz, sigma11_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v ^ 2) := by
    change (y0 : K11) * (y0 : K11) = algebraMap ℚ K11 (-11 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-11 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 11 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K11) : K11) = algebraMap ℚ K11 (-11 * v) := by
    change (y0 : K11) * (2 * omega11 - 1) = algebraMap ℚ K11 (-11 * v)
    rw [hy]
    exact coord_mul_delta11 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K11 (-11 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-11 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 11 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int11 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral11 {x0 : 𝓞 K11} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K11) = u • (1 : K11) + v • omega11) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K11 := x0 - int_elem k * omega11_int
  have ht : (t0 : K11) = algebraMap ℚ K11 u := by
    change (x0 : K11) - algebraMap ℚ K11 (k : ℚ) * omega11 = algebraMap ℚ K11 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K11 v = algebraMap ℚ K11 (k : ℚ) :=
      (congrArg (algebraMap ℚ K11) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K11 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω11) — ℤ-порождающая 𝓞 K11: каждый x = a + b·ω11, a,b ∈ ℤ -/
lemma integral_basis11 (x0 : 𝓞 K11) : ∃ a b : ℤ,
    (x0 : K11) = algebraMap ℚ K11 (a : ℚ) + algebraMap ℚ K11 (b : ℚ) * omega11 := by
  rcases coord_two (x0 : K11) with ⟨u, v, hz⟩
  rcases v_integer_of_integral11 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral11 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]-- =====================================================================
-- след omega11^2 = -5
-- =====================================================================

/-- след omega11^2 равен -5 -/
lemma omega11_sq_trace : Algebra.trace ℚ K11 (omega11 ^ 2) = (-5 : ℚ) := by
  have hc : Algebra.trace ℚ K11 (3 : K11) = (6 : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K11) (x := (3 : ℚ))
    rw [show algebraMap ℚ K11 (3 : ℚ) = (3 : K11) by norm_num] at h
    rw [finrank_K11] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K11 (omega11 ^ 2) = Algebra.trace ℚ K11 (omega11 - (3 : K11)) := by
      rw [omega11_sq]
    _ = Algebra.trace ℚ K11 omega11 - Algebra.trace ℚ K11 (3 : K11) := by
      rw [map_sub]
    _ = (-5 : ℚ) := by
      rw [omega11_trace, hc]
      norm_num


-- =====================================================================
-- (1, omega11) — ℤ-базис 𝓞 K11: явный Basis (Fin 2) ℤ (𝓞 K11)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis11_internal (x0 : 𝓞 K11) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega11_int := by
  rcases integral_basis11 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K11) = (int_elem a : K11) + (int_elem b : K11) * omega11
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega11_int -/
def basis11_vec (i : Fin 2) : 𝓞 K11 := if i = 0 then (1 : 𝓞 K11) else omega11_int

@[simp] lemma basis11_vec_zero : basis11_vec 0 = (1 : 𝓞 K11) := by
  simp [basis11_vec]

@[simp] lemma basis11_vec_one : basis11_vec 1 = omega11_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis11_vec, h]

/-- ℚ-независимость (1, ω) в K11 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K11 a + algebraMap ℚ K11 b * omega11 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis11_linearIndependent : LinearIndependent ℤ basis11_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K11) + (g 1 : 𝓞 K11) * omega11_int = 0 := by
    simpa [basis11_vec_zero, basis11_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K11) + ((g 1 : ℤ) : K11) * omega11 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K11 => (t : K11)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K11 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K11 ((g 1 : ℤ) : ℚ) * omega11 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K11:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega11) порождает 𝓞 K11 как ℤ-модуль -/
lemma basis11_span : ⊤ ≤ Submodule.span ℤ (Set.range basis11_vec) := by
  intro x hx
  rcases integral_basis11_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K11) = a • basis11_vec 0 := by
    simp [basis11_vec_zero]
  have hvb : (b : 𝓞 K11) * omega11_int = b • basis11_vec 1 := by
    simp [basis11_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b11 0 = 1, b11 1 = omega11_int -/
noncomputable def b11 : Module.Basis (Fin 2) ℤ (𝓞 K11) :=
  Module.Basis.mk basis11_linearIndependent basis11_span

lemma b11_apply_zero : b11 0 = (1 : 𝓞 K11) := by
  simpa [b11, basis11_vec_zero] using
    (Module.Basis.coe_mk basis11_linearIndependent basis11_span)

lemma b11_apply_one : b11 1 = omega11_int := by
  simpa [b11, basis11_vec_one] using
    (Module.Basis.coe_mk basis11_linearIndependent basis11_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K11 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b11Q : Module.Basis (Fin 2) ℚ K11 :=
  b11.localizationLocalization ℚ (nonZeroDivisors ℤ) K11

lemma b11Q_apply_zero : b11Q 0 = (1 : K11) := by
  rw [b11Q]
  simp [b11_apply_zero]

lemma b11Q_apply_one : b11Q 1 = omega11 := by
  rw [b11Q]
  simp [b11_apply_one]

/-- дискриминант ℚ-базиса b11Q равен -11 -/
lemma b11Q_discr : Algebra.discr ℚ b11Q = (-11 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, trace11_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, b11Q_apply_one,
      omega11_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_zero, b11Q_apply_one,
      omega11_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b11Q i) 1 1 = (-5 : ℚ) := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b11Q_apply_one]
    rw [← pow_two]
    exact omega11_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K11 равен -11 -/
lemma discr_K11 : NumberField.discr K11 = (-11 : ℤ) := by
  have hloc : (Algebra.discr ℤ b11 : ℚ) = Algebra.discr ℚ b11Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K11)
      (M := nonZeroDivisors ℤ) b11
    simpa [b11Q] using h.symm
  have hcast : ((Algebra.discr ℤ b11) : ℚ) = (-11 : ℚ) := by
    rw [hloc]
    exact b11Q_discr
  have hdiscZ : Algebra.discr ℤ b11 = (-11 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K11) b11
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K11 = 1 через Galois-версию Минковского.
-- |discr| = 11 > π², но M K11 = (2/π)·√11 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+3, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K11⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K11 — PID.
-- =====================================================================

/-- X^2 - X + 3 как многочлен над ℤ -/
abbrev pZ11 : ℤ[X] := X ^ 2 - X + (3 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K11 = 0, nrComplexPlaces K11 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast11 (ρ : K11 →+* ℝ) (n : ℤ) : ρ (n : K11) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K11)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K11: (2·ω−1)² = −11 -/
lemma no_real_embedding11 (φ : K11 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K11 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega11 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega11 - 1))
  have hneg : ρ ((2 * omega11 - 1) ^ 2) = (-11 : ℝ) := by
    rw [two_omega11_sub_one_sq]
    rw [show (-11 : K11) = ((-11 : ℤ) : K11) by norm_num]
    simpa using (ringHom_intCast11 ρ (-11 : ℤ))
  linarith

/-- вещественных комплексных вложений K11 нет -/
instance realEmbedding_empty11 : IsEmpty
    {φ : K11 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding11 φ hφ⟩

/-- у K11 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero11 : NumberField.InfinitePlace.nrRealPlaces K11 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K11)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one11 : NumberField.InfinitePlace.nrComplexPlaces K11 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K11
  rw [nrRealPlaces_zero11, finrank_K11] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K11 = (2/π)·√11 < 3 ⟹ ⌊M K11⌋₊ ≤ 2
-- =====================================================================

/-- M K11: граница Минковского (r₂ = 1, n = 2, |discr| = 11) -/
abbrev minkowskiM11 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K11 *
    ((Nat.factorial (Module.finrank ℚ K11) /
        (Module.finrank ℚ K11) ^ (Module.finrank ℚ K11)) *
      √|NumberField.discr K11|)

/-- M K11 = (2/π)·√11 -/
lemma minkowskiM11_eq : minkowskiM11 = (2 / π) * √(11 : ℝ) := by
  rw [minkowskiM11]
  rw [nrComplexPlaces_one11, finrank_K11, discr_K11]
  norm_num [Nat.factorial]
  ring_nf

/-- M K11 > 0 -/
lemma minkowskiM11_pos : 0 < minkowskiM11 := by
  rw [minkowskiM11_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq11 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K11 < 3 -/
lemma minkowskiM11_lt_bound : minkowskiM11 < (3 : ℝ) := by
  rw [minkowskiM11_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(11 : ℝ)) ^ 2 < ((3 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), mul_pow]
    nlinarith [nine_lt_pi_sq11]
  have hlt : √(11 : ℝ) < (3 / 2) * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    exact h1
  have hlt' : 2 * √(11 : ℝ) < (3 : ℝ) * π := by nlinarith
  rw [show (2 : ℝ) / π * √(11 : ℝ) = (2 * √(11 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K11⌋₊ ≤ 2 -/
lemma minkowskiM11_floor_le_two : ⌊minkowskiM11⌋₊ ≤ 2 := by
  have hfl : ⌊minkowskiM11⌋₊ < 3 :=
    (Nat.floor_lt (le_of_lt minkowskiM11_pos)).2 minkowskiM11_lt_bound
  exact Nat.lt_succ_iff.mp hfl


-- =====================================================================
-- ШАГ C: K11/ℚ — Galois (поле разложения сепарабельного f11)
-- =====================================================================

/-- f11 сепарабелен (характеристика 0) -/
lemma f11_separable : f11.Separable := Irreducible.separable f11_irreducible

/-- aeval ω f11 = 0 -/
lemma aeval_omega11_f11 : Polynomial.aeval (omega11 : K11) f11 = 0 := by
  calc
    Polynomial.aeval (omega11 : K11) f11 = omega11 ^ 2 - omega11 + (3 : K11) := by
      simp [f11]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega11_sq_sub

/-- ω — корень f11 -/
lemma omega11_rootSet : omega11 ∈ f11.rootSet K11 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f11_ne_zero, aeval_omega11_f11⟩

/-- 1 − ω — корень f11 -/
lemma conj11_rootSet : (1 - omega11 : K11) ∈ f11.rootSet K11 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f11_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma11_root_condition : f11.eval₂ (algebraMap ℚ K11) (1 - omega11) = 0)⟩

/-- K11 = ℚ[ω] -/
lemma omega11_adjoin_top : Algebra.adjoin ℚ ({omega11} : Set K11) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega11).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f11) p⟩

/-- разложение f11 над K11 -/
lemma f11_map_eq_prod :
    f11.map (algebraMap ℚ K11) = (X - C (omega11 : K11)) * (X - C (1 - omega11)) := by
  have hL : f11.map (algebraMap ℚ K11) = (X ^ 2 - X + (3 : K11[X])) := by
    simp [f11]
  rw [hL]
  rw [show (3 : K11[X]) = C (3 : K11) by
    rw [show (3 : K11) = ((3 : ℕ) : K11) by norm_num]
    rw [show (3 : K11[X]) = ((3 : ℕ) : K11[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K11) (n := 3)).symm]
  have hsum : ((1 - omega11) + omega11 : K11) = 1 := by ring
  have hfac : (X - C (omega11 : K11)) * (X - C (1 - omega11)) = X ^ 2 - X + C (3 : K11) := by
    rw [show (X - C (omega11 : K11)) * (X - C (1 - omega11)) =
        X * X - X * (C ((1 - omega11) : K11) + C (omega11 : K11)) +
          C (omega11 : K11) * C ((1 - omega11) : K11) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega11_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f11 — расщепляющий многочлен для K11/ℚ -/
instance f11_IsSplittingField : f11.IsSplittingField ℚ K11 := by
  refine ⟨?_, ?_⟩
  · rw [f11_map_eq_prod]
    exact (Splits.X_sub_C (omega11 : K11)).mul (Splits.X_sub_C (1 - omega11))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega11} : Set K11) ≤ Algebra.adjoin ℚ (f11.rootSet K11) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega11_rootSet)
      rw [← omega11_adjoin_top]
      exact hmono

/-- K11/ℚ — Galois -/
instance : IsGalois ℚ K11 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K11) (p := f11) f11_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega11_int) = pZ11
-- =====================================================================

/-- minpoly ℚ ω = f11 -/
lemma minpolyQ_omega11 : minpoly ℚ (omega11 : K11) = f11 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K11) (x := omega11) (p := f11)
    f11_irreducible aeval_omega11_f11 f11_monic).symm

/-- aeval θ pZ11 = 0 в кольце целых -/
lemma aeval_theta_pZ11 : Polynomial.aeval (omega11_int : 𝓞 K11) pZ11 = 0 := by
  have hsub : (omega11_int : 𝓞 K11) ^ 2 - omega11_int + (3 : 𝓞 K11) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega11_sq_sub
  simpa [pZ11, Polynomial.aeval_def] using hsub

lemma pZ11_natDegree : pZ11.natDegree = 2 := by
  unfold pZ11
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (3 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (3 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (3 : ℤ[X]) = X ^ 2 + (-X + (3 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (3 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ11_monic : pZ11.Monic := by
  unfold Monic leadingCoeff
  rw [pZ11_natDegree]
  norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega11_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega11_int : 𝓞 K11) := by
  exact ⟨pZ11, pZ11_monic, aeval_theta_pZ11⟩

/-- minpoly ℤ omega11_int = pZ11 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega11 : minpoly ℤ (omega11_int : 𝓞 K11) = pZ11 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K11) ℚ K11
    (s := omega11_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := by
    simpa [minpolyQ_omega11] using hfl.symm
  have hpZmap : pZ11.map (algebraMap ℤ ℚ) = f11 := by
    simp [pZ11, f11]
  have hmapeq : (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = pZ11.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega11_int : 𝓞 K11)).map (algebraMap ℤ ℚ) = f11 := hmap
      _ = pZ11.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K11 = ℤ[ω]), см. integral_basis11_internal
-- =====================================================================

/-- ℤ[omega11_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis11_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K11) := Algebra.adjoin ℤ ({omega11_int} : Set (𝓞 K11))
  have hSt : omega11_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega11_int)
  have hScalar (k : ℤ) : (k : 𝓞 K11) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega11_one : RingOfIntegers.exponent (omega11_int : 𝓞 K11) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega11_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ11 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ11 mod 2 = q2 -/
lemma pZ11_mod2 : map (Int.castRingHom (ZMod 2)) pZ11 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ11, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ11.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ11_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega11_int : 𝓞 K11)))).toFinset
  rw [minpolyZ_omega11]
  rw [pZ11_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================
-- ШАГ G: Galois-теорема Минковского ⟹ PID ⟹ classNumber = 1
-- =====================================================================

/-- 𝓞 K11 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois : IsPrincipalIdealRing (𝓞 K11) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K11) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le2 : ⌊minkowskiM11⌋₊ ≤ 2 := minkowskiM11_floor_le_two
  have hp_le_floor : p ≤ ⌊minkowskiM11⌋₊ := by
    simpa [minkowskiM11] using hpIcc.2
  have hp_le2 : p ≤ 2 := le_trans hp_le_floor hfloor_le2
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: Kummer–Dedekind даёт P над (2) с inertiaDeg = 2
    have hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega11_int : 𝓞 K11) := by
      rw [exponent_omega11_one]
      norm_num
    have hQmem2 : q2 ∈ RingOfIntegers.monicFactorsMod (omega11_int : 𝓞 K11) 2 := q2_mem_monicFactors
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K11) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K11) (θ := omega11_int) (p := 2) hp2).symm
        ⟨q2, hQmem2⟩
    refine ⟨(P0 : Ideal (𝓞 K11)), P0.2, ?_⟩
    left
    have hfd : ((P0 : Ideal (𝓞 K11)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K11) (θ := omega11_int) (p := 2) hp2 (Q := q2) hQmem2
      rw [q2_natDegree] at h'
      simpa [P0] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le2 (by norm_num : (2 : ℕ) < 4)

/-- classNumber K11 = 1 -/
theorem witness11_classNumber_one : NumberField.classNumber K11 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K11)).mpr ringOfIntegers_PID_galois
end W11

namespace W43

/-- f43 = X^2 - X + 11 : минимальный многочлен omega = (1+sqrt(-43))/2 -/
abbrev f43 : ℚ[X] := X ^ 2 - X + 11

lemma f43_natDegree : f43.natDegree = 2 := by
  unfold f43
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (11 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (11 : ℚ[X]) = X ^ 2 + (-X + (11 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f43_eval_ne_zero (x : ℚ) : f43.eval x ≠ 0 := by
  intro h
  simp [f43] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f43_ne_zero : f43 ≠ 0 := by
  intro h
  have hnd := f43_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f43_irreducible : Irreducible f43 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f43_natDegree]
    norm_num
  · intro x hx
    exact f43_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f43) := ⟨f43_irreducible⟩

/-- K43 = Q(omega), omega = (1+sqrt(-43))/2 -/
abbrev K43 : Type := AdjoinRoot f43

/-- omega43 : корень f43 в K43 -/
abbrev omega43 : K43 := AdjoinRoot.root f43

lemma omega43_sq_sub : omega43 ^ 2 - omega43 + (11 : K43) = 0 := by
  have h := AdjoinRoot.eval₂_root f43
  simpa [f43, omega43] using h

lemma omega43_isIntegral : IsIntegral ℤ (omega43 : K43) := by
  refine ⟨X ^ 2 - X + (11 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 11 : ℤ[X])
    have hnd : (X ^ 2 - X + (11 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (11 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (11 : ℤ[X]) = X ^ 2 + (-X + (11 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega43 (X^2 - X + 11 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K43) omega43 (X ^ 2 - X + (11 : ℤ[X])) = 0
    simp [omega43_sq_sub]

/-- omega43 как элемент кольца целых -/
def omega43_int : 𝓞 K43 := ⟨omega43, omega43_isIntegral⟩

@[simp] lemma coe_omega43_int : (omega43_int : K43) = omega43 := rfl

lemma finrank_K43 : Module.finrank ℚ K43 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f43) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f43_natDegree

-- =====================================================================
-- Шаг: (1, omega43) — ℤ-базис 𝓞 K43. Подготовительные леммы.
-- =====================================================================

lemma f43_monic : f43.Monic := by
  unfold f43 Monic leadingCoeff
  rw [f43_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f43_nextCoeff : f43.nextCoeff = (-1 : ℚ) := by
  unfold f43 Polynomial.nextCoeff
  rw [f43_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega43^2 = omega43 - 11 -/
lemma omega43_sq : omega43 ^ 2 = omega43 - (11 : K43) := by
  apply eq_sub_of_add_eq
  calc
    omega43 ^ 2 + 11 = (omega43 ^ 2 - omega43 + 11) + omega43 := by ring
    _ = omega43 := by rw [omega43_sq_sub, zero_add]

/-- 1 - omega43 — второй корень f43 -/
lemma conj43_root : (1 - omega43) ^ 2 - (1 - omega43) + (11 : K43) = 0 := by
  calc
    (1 - omega43) ^ 2 - (1 - omega43) + 11 = omega43 ^ 2 - omega43 + 11 := by ring
    _ = 0 := omega43_sq_sub

/-- (2*omega43 - 1)^2 = -43 -/
lemma two_omega43_sub_one_sq : (2 * omega43 - 1) ^ 2 = (-43 : K43) := by
  calc
    (2 * omega43 - 1) ^ 2 = 4 * omega43 ^ 2 - 4 * omega43 + 1 := by ring
    _ = 4 * (omega43 - 11) - 4 * omega43 + 1 := by rw [omega43_sq]
    _ = -43 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace43_one : Algebra.trace ℚ K43 (1 : K43) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K43) (x := (1 : ℚ))
  rw [show algebraMap ℚ K43 (1 : ℚ) = (1 : K43) by simp] at h
  rw [finrank_K43] at h
  norm_num at h
  exact h

/-- 1 - omega43 — корень f43 (условие для подъёма sigma) -/
lemma sigma43_root_condition : f43.eval₂ (algebraMap ℚ K43) (1 - omega43) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega43) f43 = (1 - omega43) ^ 2 - (1 - omega43) + (11 : K43) := by
      simp [f43]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj43_root

/-- нетривиальный автоморфизм колец K43: sigma(omega43) = 1 - omega43 -/
noncomputable def sigma43 : K43 →+* K43 :=
  AdjoinRoot.lift (algebraMap ℚ K43) (1 - omega43) sigma43_root_condition

@[simp] lemma sigma43_omega : sigma43 omega43 = 1 - omega43 := by
  simp [sigma43, omega43]

lemma sigma43_sq_omega : sigma43 (sigma43 omega43) = omega43 := by
  calc
    sigma43 (sigma43 omega43) = sigma43 (1 - omega43) := by rw [sigma43_omega]
    _ = 1 - (1 - omega43) := by simp [sigma43_omega]
    _ = omega43 := by ring

/-- произведение сопряжённых: omega43·(1-omega43) = 11 (норма omega43) -/
lemma omega43_mul_conj : omega43 * (1 - omega43) = (11 : K43) := by
  calc
    omega43 * (1 - omega43) = omega43 - omega43 ^ 2 := by ring
    _ = omega43 - (omega43 - 11) := by rw [omega43_sq]
    _ = 11 := by ring

-- =====================================================================
-- След omega43 = 1 через PowerBasis.trace_gen_eq_nextCoeff_minpoly
-- =====================================================================

/-- след omega43 равен 1 -/
lemma omega43_trace : Algebra.trace ℚ K43 omega43 = 1 := by
  let pb : PowerBasis ℚ K43 := AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero
  have htrace : Algebra.trace ℚ K43 pb.gen = -(minpoly ℚ pb.gen).nextCoeff := by
    exact PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K43) (pb := pb)
  have haeval : Polynomial.aeval omega43 f43 = 0 := by
    calc
      Polynomial.aeval omega43 f43 = omega43 ^ 2 - omega43 + (11 : K43) := by
        simp [f43]
        norm_num [Polynomial.aeval_def]
      _ = 0 := omega43_sq_sub
  have hmin : minpoly ℚ pb.gen = f43 := by
    change minpoly ℚ (AdjoinRoot.root f43) = f43
    exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K43) (x := omega43) (p := f43)
      f43_irreducible haeval f43_monic).symm
  calc
    Algebra.trace ℚ K43 omega43 = Algebra.trace ℚ K43 pb.gen := by congr 1
    _ = -(minpoly ℚ pb.gen).nextCoeff := htrace
    _ = 1 := by
      rw [hmin, f43_nextCoeff]
      norm_num

-- =====================================================================
-- sigma фиксирует ℚ / коммутирует со скалярами / координатная запись
-- =====================================================================

/-- sigma фиксирует ℚ -/
lemma sigma43_algebraMap (q : ℚ) :
    sigma43 (algebraMap ℚ K43 q) = algebraMap ℚ K43 q := by
  simpa [sigma43] using
    (AdjoinRoot.lift_of (f := f43) (i := algebraMap ℚ K43) (a := 1 - omega43)
      (h := sigma43_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma43_smul (q : ℚ) (x : K43) : sigma43 (q • x) = q • sigma43 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K43 => t * sigma43 x) (sigma43_algebraMap q)

/-- sigma координатной записи -/
lemma sigma43_coord (u v : ℚ) :
    sigma43 (u • (1 : K43) + v • omega43) = u • (1 : K43) + v • (1 - omega43) := by
  rw [map_add, sigma43_smul, sigma43_smul]
  rw [map_one, sigma43_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma43_int (y : 𝓞 K43) : 𝓞 K43 :=
  ⟨sigma43 (y : K43), map_isIntegral_int (f := sigma43) y.2⟩

@[simp] lemma coe_sigma43_int (y : 𝓞 K43) : (sigma43_int y : K43) = sigma43 (y : K43) := rfl

-- =====================================================================
-- ℚ-базис (1, omega43) поля K43
-- =====================================================================

/-- PowerBasis K43 над ℚ с генератором omega43 -/
noncomputable def pb43 : PowerBasis ℚ K43 :=
  AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero

lemma pb43_dim : pb43.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f43) f43_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f43_natDegree]

/-- ℚ-базис (1, omega43) поля K43 -/
noncomputable def bQ : Module.Basis (Fin 2) ℚ K43 := pb43.basis.reindex (finCongr pb43_dim)

lemma bQ_apply_zero : bQ 0 = (1 : K43) := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb43_dim).symm (0 : Fin 2) = ⟨0, by rw [pb43_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb43.basis_eq_pow]
  simp

lemma bQ_apply_one : bQ 1 = omega43 := by
  rw [bQ]
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb43_dim).symm (1 : Fin 2) = ⟨1, by rw [pb43_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb43.basis_eq_pow, pow_one]
  change AdjoinRoot.root f43 = omega43
  rfl

/-- представление любого элемента K43 в базисе (1, ω) -/
lemma coord_two (z : K43) : ∃ u v : ℚ, z = u • (1 : K43) + v • omega43 := by
  refine ⟨bQ.repr z 0, bQ.repr z 1, ?_⟩
  calc
    z = ∑ i : Fin 2, bQ.repr z i • bQ i := (bQ.sum_repr z).symm
    _ = bQ.repr z 0 • bQ 0 + bQ.repr z 1 • bQ 1 := by rw [Fin.sum_univ_two]
    _ = bQ.repr z 0 • (1 : K43) + bQ.repr z 1 • omega43 := by rw [bQ_apply_zero, bQ_apply_one]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K43) + v • omega43 = algebraMap ℚ K43 u + algebraMap ℚ K43 v * omega43 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

-- =====================================================================
-- целость: рациональное, целое над ℤ, является целым
-- =====================================================================

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K43 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K43 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K43) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K43 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K43) = 0 := by
      have h1 := congrArg (algebraMap ℚ K43) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K43).comp (algebraMap ℤ ℚ) = algebraMap ℤ K43 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K43 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K43) (algebraMap ℚ K43 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K43, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K43 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K43 :=
  ⟨algebraMap ℚ K43 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K43) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K43) = algebraMap ℚ K43 (k : ℚ) := rfl

/-- (k : K43) = algebraMap ℚ K43 (k : ℚ), k : ℤ -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K43 (z : ℚ) = (z : K43) := by
  have hT : (algebraMap ℚ K43).comp (algebraMap ℤ ℚ) = algebraMap ℤ K43 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- ((k : 𝓞 K43) : K43) = (k : K43) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K43) : K43) = (k : K43) := by
  rfl

/-- (int_elem k : 𝓞 K43) = (k : 𝓞 K43) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K43) := by
  apply Subtype.ext
  change algebraMap ℚ K43 (k : ℚ) = ((k : 𝓞 K43) : K43)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

-- =====================================================================
-- 43v и 43v² целые ⇒ v целое (43 простое)
-- =====================================================================

/-- 43v и 43v² целые ⇒ v целое (43 простое) -/
lemma int_of_mul_sq_int43 {v : ℚ} (h43v : ∃ m : ℤ, (m : ℚ) = 43 * v)
    (h43v2 : ∃ n : ℤ, (n : ℚ) = 43 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h43v with ⟨m, hm⟩
  rcases h43v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((43 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (43 * v) ^ 2 := by rw [hm]
      _ = (43 : ℚ) * (43 * v ^ 2) := by ring
      _ = (43 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((43 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 43 * n := Rat.intCast_injective hqq
  have h43div : (43 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp43 : Nat.Prime 43 := by norm_num
  have hdivnat : 43 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp43 m h43div
  have hdivz : (43 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (43 : ℚ) * (k : ℚ) = 43 * v := by
    have hkq' : ((43 * k : ℤ) : ℚ) = 43 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (43 : ℚ) ≠ 0) hkq

-- =====================================================================
-- (v·δ)^2 = -43·v², (v·δ)·δ = -43·v, где δ = 2ω−1
-- =====================================================================

/-- (v·δ)^2 = -43v² -/
lemma coord_sq_nineteen (v : ℚ) :
    (v • (2 * omega43 - 1)) ^ 2 = algebraMap ℚ K43 (-43 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K43 v * (2 * omega43 - 1)) ^ 2 =
        algebraMap ℚ K43 v ^ 2 * (2 * omega43 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K43 (v ^ 2) * (2 * omega43 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K43 (v ^ 2) * (-43 : K43) := by rw [two_omega43_sub_one_sq]
    _ = algebraMap ℚ K43 (v ^ 2) * algebraMap ℚ K43 (-43 : ℚ) := by
      rw [show (-43 : K43) = algebraMap ℚ K43 (-43 : ℚ) by norm_num]
    _ = algebraMap ℚ K43 (v ^ 2 * -43) := by rw [← map_mul]
    _ = algebraMap ℚ K43 (-43 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -43v -/
lemma coord_mul_delta43 (v : ℚ) :
    (v • (2 * omega43 - 1)) * (2 * omega43 - 1) = algebraMap ℚ K43 (-43 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K43 v * (2 * omega43 - 1)) * (2 * omega43 - 1) =
        algebraMap ℚ K43 v * ((2 * omega43 - 1) * (2 * omega43 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K43 v * (2 * omega43 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K43 v * (-43 : K43) := by rw [two_omega43_sub_one_sq]
    _ = algebraMap ℚ K43 v * algebraMap ℚ K43 (-43 : ℚ) := by
      rw [show (-43 : K43) = algebraMap ℚ K43 (-43 : ℚ) by norm_num]
    _ = algebraMap ℚ K43 (-43 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma43_sub_coord (u v : ℚ) :
    (u • (1 : K43) + v • omega43) - sigma43 (u • (1 : K43) + v • omega43) =
      v • (2 * omega43 - 1) := by
  rw [sigma43_coord]
  calc
    (u • (1 : K43) + v • omega43) - (u • (1 : K43) + v • (1 - omega43)) =
        v • omega43 - v • (1 - omega43) := by abel
    _ = v • (omega43 - (1 - omega43)) := by rw [← smul_sub]
    _ = v • (2 * omega43 - 1) := by congr 1; ring

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral43 {x0 : 𝓞 K43} {u v : ℚ}
    (hz : (x0 : K43) = u • (1 : K43) + v • omega43) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K43 := x0 - sigma43_int x0
  let d0 : 𝓞 K43 := (2 : 𝓞 K43) * omega43_int - 1
  have hy : (y0 : K43) = v • (2 * omega43 - 1) := by
    change (x0 : K43) - (sigma43_int x0 : K43) = v • (2 * omega43 - 1)
    change (x0 : K43) - sigma43 (x0 : K43) = v • (2 * omega43 - 1)
    rw [hz, sigma43_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K43) : K43) = algebraMap ℚ K43 (-43 * v ^ 2) := by
    change (y0 : K43) * (y0 : K43) = algebraMap ℚ K43 (-43 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_nineteen v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K43 (-43 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-43 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 43 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K43) : K43) = algebraMap ℚ K43 (-43 * v) := by
    change (y0 : K43) * (2 * omega43 - 1) = algebraMap ℚ K43 (-43 * v)
    rw [hy]
    exact coord_mul_delta43 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K43 (-43 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-43 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 43 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_int43 h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral43 {x0 : 𝓞 K43} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K43) = u • (1 : K43) + v • omega43) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K43 := x0 - int_elem k * omega43_int
  have ht : (t0 : K43) = algebraMap ℚ K43 u := by
    change (x0 : K43) - algebraMap ℚ K43 (k : ℚ) * omega43 = algebraMap ℚ K43 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K43 v = algebraMap ℚ K43 (k : ℚ) :=
      (congrArg (algebraMap ℚ K43) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K43 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω43) — ℤ-порождающая 𝓞 K43: каждый x = a + b·ω43, a,b ∈ ℤ -/
lemma integral_basis43 (x0 : 𝓞 K43) : ∃ a b : ℤ,
    (x0 : K43) = algebraMap ℚ K43 (a : ℚ) + algebraMap ℚ K43 (b : ℚ) * omega43 := by
  rcases coord_two (x0 : K43) with ⟨u, v, hz⟩
  rcases v_integer_of_integral43 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral43 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]-- =====================================================================
-- след omega43^2 = -21
-- =====================================================================

/-- след omega43^2 равен -21 -/
lemma omega43_sq_trace : Algebra.trace ℚ K43 (omega43 ^ 2) = (-21 : ℚ) := by
  have hc : Algebra.trace ℚ K43 (11 : K43) = (22 : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K43) (x := (11 : ℚ))
    rw [show algebraMap ℚ K43 (11 : ℚ) = (11 : K43) by norm_num] at h
    rw [finrank_K43] at h
    norm_num at h
    exact h
  calc
    Algebra.trace ℚ K43 (omega43 ^ 2) = Algebra.trace ℚ K43 (omega43 - (11 : K43)) := by
      rw [omega43_sq]
    _ = Algebra.trace ℚ K43 omega43 - Algebra.trace ℚ K43 (11 : K43) := by
      rw [map_sub]
    _ = (-21 : ℚ) := by
      rw [omega43_trace, hc]
      norm_num


-- =====================================================================
-- (1, omega43) — ℤ-базис 𝓞 K43: явный Basis (Fin 2) ℤ (𝓞 K43)
-- =====================================================================

/-- представление целого в 𝓞-терминах -/
lemma integral_basis43_internal (x0 : 𝓞 K43) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega43_int := by
  rcases integral_basis43 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K43) = (int_elem a : K43) + (int_elem b : K43) * omega43
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega43_int -/
def basis43_vec (i : Fin 2) : 𝓞 K43 := if i = 0 then (1 : 𝓞 K43) else omega43_int

@[simp] lemma basis43_vec_zero : basis43_vec 0 = (1 : 𝓞 K43) := by
  simp [basis43_vec]

@[simp] lemma basis43_vec_one : basis43_vec 1 = omega43_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis43_vec, h]

/-- ℚ-независимость (1, ω) в K43 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K43 a + algebraMap ℚ K43 b * omega43 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • bQ i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, bQ_apply_zero, bQ_apply_one]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis43_linearIndependent : LinearIndependent ℤ basis43_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K43) + (g 1 : 𝓞 K43) * omega43_int = 0 := by
    simpa [basis43_vec_zero, basis43_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K43) + ((g 1 : ℤ) : K43) * omega43 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K43 => (t : K43)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K43 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K43 ((g 1 : ℤ) : ℚ) * omega43 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  -- применение ℚ-независимости (1, ω) в K43:
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega43) порождает 𝓞 K43 как ℤ-модуль -/
lemma basis43_span : ⊤ ≤ Submodule.span ℤ (Set.range basis43_vec) := by
  intro x hx
  rcases integral_basis43_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K43) = a • basis43_vec 0 := by
    simp [basis43_vec_zero]
  have hvb : (b : 𝓞 K43) * omega43_int = b • basis43_vec 1 := by
    simp [basis43_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b43 0 = 1, b43 1 = omega43_int -/
noncomputable def b43 : Module.Basis (Fin 2) ℤ (𝓞 K43) :=
  Module.Basis.mk basis43_linearIndependent basis43_span

lemma b43_apply_zero : b43 0 = (1 : 𝓞 K43) := by
  simpa [b43, basis43_vec_zero] using
    (Module.Basis.coe_mk basis43_linearIndependent basis43_span)

lemma b43_apply_one : b43 1 = omega43_int := by
  simpa [b43, basis43_vec_one] using
    (Module.Basis.coe_mk basis43_linearIndependent basis43_span)

-- =====================================================================
-- дискриминант: локализация ℤ-базиса и вычисление через следы
-- =====================================================================

/-- ℚ-базис K43 из ℤ-базиса 𝓞 (локализация) -/
noncomputable def b43Q : Module.Basis (Fin 2) ℚ K43 :=
  b43.localizationLocalization ℚ (nonZeroDivisors ℤ) K43

lemma b43Q_apply_zero : b43Q 0 = (1 : K43) := by
  rw [b43Q]
  simp [b43_apply_zero]

lemma b43Q_apply_one : b43Q 1 = omega43 := by
  rw [b43Q]
  simp [b43_apply_one]

/-- дискриминант ℚ-базиса b43Q равен -43 -/
lemma b43Q_discr : Algebra.discr ℚ b43Q = (-43 : ℚ) := by
  rw [Algebra.discr_def]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 0 0 = 2 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, trace43_one]
  have h01 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 0 1 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, b43Q_apply_one,
      omega43_trace]
  have h10 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 1 0 = 1 := by
    simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_zero, b43Q_apply_one,
      omega43_trace]
  have h11 : Algebra.traceMatrix ℚ (fun i : Fin 2 => b43Q i) 1 1 = (-21 : ℚ) := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, b43Q_apply_one]
    rw [← pow_two]
    exact omega43_sq_trace
  rw [h00, h11, h01, h10]
  norm_num

/-- дискриминант K43 равен -43 -/
lemma discr_K43 : NumberField.discr K43 = (-43 : ℤ) := by
  have hloc : (Algebra.discr ℤ b43 : ℚ) = Algebra.discr ℚ b43Q := by
    have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := K43)
      (M := nonZeroDivisors ℤ) b43
    simpa [b43Q] using h.symm
  have hcast : ((Algebra.discr ℤ b43) : ℚ) = (-43 : ℚ) := by
    rw [hloc]
    exact b43Q_discr
  have hdiscZ : Algebra.discr ℤ b43 = (-43 : ℤ) := by
    exact_mod_cast hcast
  have heq := NumberField.discr_eq_discr (K := K43) b43
  rw [← heq]
  exact hdiscZ

-- =====================================================================
-- ФИНАЛ (res-ζ3): classNumber K43 = 1 через Galois-версию Минковского.
-- |discr| = 43 > π², но M K43 = (2/π)·√43 < 3: проверить только p = 2;
-- 2 инертен (Kummer–Dedekind): minpoly ℤ ω = X²−X+11, mod 2 = X²+X+1
-- неприводим степени 2 над F₂ ⟹ единственный простой P над (2) имеет
-- inertiaDeg = 2 ⟹ ⌊M K43⌋₊ = 2 < 2² = 4 ⟹ 𝓞 K43 — PID.
-- =====================================================================

/-- X^2 - X + 11 как многочлен над ℤ -/
abbrev pZ43 : ℤ[X] := X ^ 2 - X + (11 : ℤ[X])

/-- X^2 + X + 1 над F₂ (константа в C-форме): (minpoly ℤ ω) mod 2 -/
abbrev q2 : (ZMod 2)[X] := X ^ 2 + X + C (1 : ZMod 2)

-- =====================================================================
-- ШАГ A: nrRealPlaces K43 = 0, nrComplexPlaces K43 = 1 (образец WitnessP7)
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast43 (ρ : K43 →+* ℝ) (n : ℤ) : ρ (n : K43) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K43)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K43: (2·ω−1)² = −43 -/
lemma no_real_embedding43 (φ : K43 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K43 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega43 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega43 - 1))
  have hneg : ρ ((2 * omega43 - 1) ^ 2) = (-43 : ℝ) := by
    rw [two_omega43_sub_one_sq]
    rw [show (-43 : K43) = ((-43 : ℤ) : K43) by norm_num]
    simpa using (ringHom_intCast43 ρ (-43 : ℤ))
  linarith

/-- вещественных комплексных вложений K43 нет -/
instance realEmbedding_empty43 : IsEmpty
    {φ : K43 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding43 φ hφ⟩

/-- у K43 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero43 : NumberField.InfinitePlace.nrRealPlaces K43 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K43)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one43 : NumberField.InfinitePlace.nrComplexPlaces K43 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K43
  rw [nrRealPlaces_zero43, finrank_K43] at h
  omega

-- =====================================================================
-- ШАГ B: граница Минковского M K43 = (2/π)·√43 < 3 ⟹ ⌊M K43⌋₊ ≤ 2
-- =====================================================================

/-- M K43: граница Минковского (r₂ = 1, n = 2, |discr| = 43) -/
abbrev minkowskiM43 : ℝ :=
  (4 / π) ^ NumberField.InfinitePlace.nrComplexPlaces K43 *
    ((Nat.factorial (Module.finrank ℚ K43) /
        (Module.finrank ℚ K43) ^ (Module.finrank ℚ K43)) *
      √|NumberField.discr K43|)

/-- M K43 = (2/π)·√43 -/
lemma minkowskiM43_eq : minkowskiM43 = (2 / π) * √(43 : ℝ) := by
  rw [minkowskiM43]
  rw [nrComplexPlaces_one43, finrank_K43, discr_K43]
  norm_num [Nat.factorial]
  ring_nf

/-- M K43 > 0 -/
lemma minkowskiM43_pos : 0 < minkowskiM43 := by
  rw [minkowskiM43_eq]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) ((Real.sqrt_pos).2 (by norm_num))

/-- 9 < π² -/
lemma nine_lt_pi_sq43 : (9 : ℝ) < π ^ 2 := by
  have hp : 0 < π - 3 := sub_pos.mpr Real.pi_gt_three
  have hq : 0 < π + 3 := by linarith
  have hprod : 0 < (π - 3) * (π + 3) := mul_pos hp hq
  nlinarith

/-- M K43 < 5 -/
lemma minkowskiM43_lt_bound : minkowskiM43 < (5 : ℝ) := by
  rw [minkowskiM43_eq]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (√(43 : ℝ)) ^ 2 < ((5 / 2 : ℝ) * π) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 43), mul_pow]
    nlinarith [nine_lt_pi_sq43]
  have hlt : √(43 : ℝ) < (5 / 2) * π := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_nonneg (le_of_lt ((Real.sqrt_pos).2 (by norm_num))),
      abs_of_nonneg (le_of_lt (mul_pos (by norm_num) hπ))] at h1
    exact h1
  have hlt' : 2 * √(43 : ℝ) < (5 : ℝ) * π := by nlinarith
  rw [show (2 : ℝ) / π * √(43 : ℝ) = (2 * √(43 : ℝ)) / π by ring]
  exact (div_lt_iff₀ hπ).2 hlt'

/-- ⌊M K43⌋₊ ≤ 4 -/
lemma minkowskiM43_floor_le_four : ⌊minkowskiM43⌋₊ ≤ 4 := by
  have hfl : ⌊minkowskiM43⌋₊ < 5 :=
    (Nat.floor_lt (le_of_lt minkowskiM43_pos)).2 minkowskiM43_lt_bound
  exact Nat.lt_succ_iff.mp hfl


-- =====================================================================
-- ШАГ C: K43/ℚ — Galois (поле разложения сепарабельного f43)
-- =====================================================================

/-- f43 сепарабелен (характеристика 0) -/
lemma f43_separable : f43.Separable := Irreducible.separable f43_irreducible

/-- aeval ω f43 = 0 -/
lemma aeval_omega43_f43 : Polynomial.aeval (omega43 : K43) f43 = 0 := by
  calc
    Polynomial.aeval (omega43 : K43) f43 = omega43 ^ 2 - omega43 + (11 : K43) := by
      simp [f43]
      norm_num [Polynomial.aeval_def]
    _ = 0 := omega43_sq_sub

/-- ω — корень f43 -/
lemma omega43_rootSet : omega43 ∈ f43.rootSet K43 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f43_ne_zero, aeval_omega43_f43⟩

/-- 1 − ω — корень f43 -/
lemma conj43_rootSet : (1 - omega43 : K43) ∈ f43.rootSet K43 := by
  rw [Polynomial.mem_rootSet]
  exact ⟨f43_ne_zero, by
    simpa [Polynomial.aeval_def] using
      (sigma43_root_condition : f43.eval₂ (algebraMap ℚ K43) (1 - omega43) = 0)⟩

/-- K43 = ℚ[ω] -/
lemma omega43_adjoin_top : Algebra.adjoin ℚ ({omega43} : Set K43) = ⊤ := by
  refine Algebra.eq_top_iff.2 ?_
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih p =>
      exact (Algebra.adjoin_singleton_eq_range_aeval ℚ omega43).symm ▸
        ⟨p, AdjoinRoot.aeval_eq (R := ℚ) (f := f43) p⟩

/-- разложение f43 над K43 -/
lemma f43_map_eq_prod :
    f43.map (algebraMap ℚ K43) = (X - C (omega43 : K43)) * (X - C (1 - omega43)) := by
  have hL : f43.map (algebraMap ℚ K43) = (X ^ 2 - X + (11 : K43[X])) := by
    simp [f43]
  rw [hL]
  rw [show (11 : K43[X]) = C (11 : K43) by
    rw [show (11 : K43) = ((11 : ℕ) : K43) by norm_num]
    rw [show (11 : K43[X]) = ((11 : ℕ) : K43[X]) by norm_num]
    exact (Polynomial.C_eq_natCast (R := K43) (n := 11)).symm]
  have hsum : ((1 - omega43) + omega43 : K43) = 1 := by ring
  have hfac : (X - C (omega43 : K43)) * (X - C (1 - omega43)) = X ^ 2 - X + C (11 : K43) := by
    rw [show (X - C (omega43 : K43)) * (X - C (1 - omega43)) =
        X * X - X * (C ((1 - omega43) : K43) + C (omega43 : K43)) +
          C (omega43 : K43) * C ((1 - omega43) : K43) by ring]
    rw [← Polynomial.C_add]
    rw [← Polynomial.C_mul]
    rw [hsum, omega43_mul_conj]
    simp
    ring
  exact hfac.symm

/-- f43 — расщепляющий многочлен для K43/ℚ -/
instance f43_IsSplittingField : f43.IsSplittingField ℚ K43 := by
  refine ⟨?_, ?_⟩
  · rw [f43_map_eq_prod]
    exact (Splits.X_sub_C (omega43 : K43)).mul (Splits.X_sub_C (1 - omega43))
  · apply le_antisymm
    · exact le_top
    · have hmono : Algebra.adjoin ℚ ({omega43} : Set K43) ≤ Algebra.adjoin ℚ (f43.rootSet K43) := by
        exact Algebra.adjoin_mono (by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          exact omega43_rootSet)
      rw [← omega43_adjoin_top]
      exact hmono

/-- K43/ℚ — Galois -/
instance : IsGalois ℚ K43 :=
  IsGalois.of_separable_splitting_field (F := ℚ) (E := K43) (p := f43) f43_separable

-- =====================================================================
-- ШАГ D: minpoly ℤ (omega43_int) = pZ43
-- =====================================================================

/-- minpoly ℚ ω = f43 -/
lemma minpolyQ_omega43 : minpoly ℚ (omega43 : K43) = f43 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K43) (x := omega43) (p := f43)
    f43_irreducible aeval_omega43_f43 f43_monic).symm

/-- aeval θ pZ43 = 0 в кольце целых -/
lemma aeval_theta_pZ43 : Polynomial.aeval (omega43_int : 𝓞 K43) pZ43 = 0 := by
  have hsub : (omega43_int : 𝓞 K43) ^ 2 - omega43_int + (11 : 𝓞 K43) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega43_sq_sub
  simpa [pZ43, Polynomial.aeval_def] using hsub

lemma pZ43_natDegree : pZ43.natDegree = 2 := by
  unfold pZ43
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (11 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (11 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (11 : ℤ[X]) = X ^ 2 + (-X + (11 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (11 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ43_monic : pZ43.Monic := by
  unfold Monic leadingCoeff
  rw [pZ43_natDegree]
  norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]

/-- θ = omega43_int цел над ℤ -/
lemma isIntegral_theta : IsIntegral ℤ (omega43_int : 𝓞 K43) := by
  exact ⟨pZ43, pZ43_monic, aeval_theta_pZ43⟩

/-- minpoly ℤ omega43_int = pZ43 (целозамкнутость ℤ: minpoly ℚ = map minpoly ℤ) -/
lemma minpolyZ_omega43 : minpoly ℤ (omega43_int : 𝓞 K43) = pZ43 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K43) ℚ K43
    (s := omega43_int) isIntegral_theta
  have hmap : (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = f43 := by
    simpa [minpolyQ_omega43] using hfl.symm
  have hpZmap : pZ43.map (algebraMap ℤ ℚ) = f43 := by
    simp [pZ43, f43]
  have hmapeq : (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = pZ43.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega43_int : 𝓞 K43)).map (algebraMap ℤ ℚ) = f43 := hmap
      _ = pZ43.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ E: exponent(ω) = 1 (𝓞 K43 = ℤ[ω]), см. integral_basis43_internal
-- =====================================================================

/-- ℤ[omega43_int] = ⊤ -/
lemma adjoinZ_top_theta : Algebra.adjoin ℤ ({omega43_int} : Set (𝓞 K43)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis43_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K43) := Algebra.adjoin ℤ ({omega43_int} : Set (𝓞 K43))
  have hSt : omega43_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega43_int)
  have hScalar (k : ℤ) : (k : 𝓞 K43) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega43_one : RingOfIntegers.exponent (omega43_int : 𝓞 K43) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega43_int)).mpr adjoinZ_top_theta

-- =====================================================================
-- ШАГ F: q2 = X²+X+1 неприводим над F₂; pZ43 mod 2 = q2
-- =====================================================================

lemma q2_natDegree : q2.natDegree = 2 := by
  unfold q2
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  have hdeglin : (X + C (1 : ZMod 2)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (1 : ZMod 2))]
    · simp
    · simp
  rw [show X ^ 2 + X + C (1 : ZMod 2) = X ^ 2 + (X + C (1 : ZMod 2)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X + C (1 : ZMod 2))]
  · exact hdegX2
  · rw [hdeglin]
    norm_num

lemma q2_coeff0 : q2.coeff 0 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff1 : q2.coeff 1 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_coeff2 : q2.coeff 2 = (1 : ZMod 2) := by
  rw [show q2 = X ^ 2 + X + C (1 : ZMod 2) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q2_monic : q2.Monic := by
  unfold Monic leadingCoeff
  rw [q2_natDegree]
  rw [q2_coeff2]

lemma q2_ne_zero : q2 ≠ 0 := q2_monic.ne_zero

/-- q2 не имеет корней в F₂ -/
lemma q2_no_root (x : ZMod 2) : q2.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 2) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 2 := ZMod.val_lt x
  interval_cases x.val <;> simp [q2] <;> try decide

lemma q2_irreducible : Irreducible (q2 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q2_natDegree]
    norm_num
  · intro x hx
    exact q2_no_root x (IsRoot.def.mp hx)

/-- pZ43 mod 2 = q2 -/
lemma pZ43_mod2 : map (Int.castRingHom (ZMod 2)) pZ43 = q2 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q2_coeff0]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q2_coeff1]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q2_coeff2]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ43.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ43_natDegree]; omega)
    have hz2 : q2.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2 ∈ monicFactorsMod ω 2 -/
lemma q2_mem_monicFactors : q2 ∈ RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 2 := by
  change q2 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega43_int : 𝓞 K43)))).toFinset
  rw [minpolyZ_omega43]
  rw [pZ43_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q2_ne_zero]
  exact ⟨q2_irreducible, q2_monic, dvd_rfl⟩

-- =====================================================================
-- ШАГ F3: q3 = (minpoly ℤ θ) mod 3 = X²−X+2 неприводим над F₃
-- =====================================================================

/-- X^2 - X + 2 над F₃: (minpoly ℤ θ) mod 3 (θ-корень X²−X+11) -/
abbrev q3 : (ZMod 3)[X] := X ^ 2 - X + C (2 : ZMod 3)

lemma q3_natDegree : q3.natDegree = 2 := by
  unfold q3
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  have hdeglin : (-X + C (2 : ZMod 3)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (2 : ZMod 3))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + C (2 : ZMod 3) = X ^ 2 + (-X + C (2 : ZMod 3)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C (2 : ZMod 3))]
  · exact hdegX2
  · omega

lemma q3_coeff0 : q3.coeff 0 = (2 : ZMod 3) := by
  rw [show q3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q3_coeff1 : q3.coeff 1 = (-1 : ZMod 3) := by
  rw [show q3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q3_coeff2 : q3.coeff 2 = (1 : ZMod 3) := by
  rw [show q3 = X ^ 2 - X + C (2 : ZMod 3) by rfl]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  simp

lemma q3_monic : q3.Monic := by
  unfold Monic leadingCoeff
  rw [q3_natDegree]
  rw [q3_coeff2]

lemma q3_ne_zero : q3 ≠ 0 := q3_monic.ne_zero

/-- q3 не имеет корней в F₃ -/
lemma q3_no_root (x : ZMod 3) : q3.eval x ≠ 0 := by
  have hx : x = (x.val : ZMod 3) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  have hv : x.val < 3 := ZMod.val_lt x
  interval_cases x.val <;> simp [q3] <;> try decide

lemma q3_irreducible : Irreducible (q3 : (ZMod 3)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [q3_natDegree]
    norm_num
  · intro x hx
    exact q3_no_root x (IsRoot.def.mp hx)

/-- pZ43 mod 3 = q3 -/
lemma pZ43_mod3 : map (Int.castRingHom (ZMod 3)) pZ43 = q3 := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [q3_coeff0]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn1 : n = 1
  · subst n
    rw [q3_coeff1]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
    try decide
  by_cases hn2 : n = 2
  · subst n
    rw [q3_coeff2]
    norm_num [pZ43, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ43.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ43_natDegree]; omega)
    have hz2 : q3.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [q3_natDegree]; omega)
    simp [hz1, hz2]

/-- q3 ∈ monicFactorsMod ω 3 -/
lemma q3_mem_monicFactors : q3 ∈ RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 3 := by
  change q3 ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega43_int : 𝓞 K43)))).toFinset
  rw [minpolyZ_omega43]
  rw [pZ43_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff q3_ne_zero]
  exact ⟨q3_irreducible, q3_monic, dvd_rfl⟩

-- =====================================================================
-- ШАГ G (W43): Galois-Минковский. M K43 < 5 ⟹ p ∈ {2, 3}:
-- p = 2: Kummer P₂ = (2, pZ43(θ)) = (2) — главный;
-- p = 3: Kummer: 3 инертен, P₃ с inertiaDeg = 2, 4 < 3² = 9.
-- =====================================================================

/-- 𝓞 K43 — кольцо главных идеалов -/
lemma ringOfIntegers_PID_galois : IsPrincipalIdealRing (𝓞 K43) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K43) ?_
  intro p hp hpprime
  have hpIcc := Finset.mem_Icc.mp hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hfloor_le4 : ⌊minkowskiM43⌋₊ ≤ 4 := minkowskiM43_floor_le_four
  have hp_le_floor : p ≤ ⌊minkowskiM43⌋₊ := by
    simpa [minkowskiM43] using hpIcc.2
  have hp_le4 : p ≤ 4 := le_trans hp_le_floor hfloor_le4
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: Kummer–Dedekind даёт P₂ = (2, pZ43(θ)); но θ корень
    -- pZ43 (в 𝓞), значит P₂ = (2) — главный идеал.
    have hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega43_int : 𝓞 K43) := by
      rw [exponent_omega43_one]
      norm_num
    have hQ2 : (map (Int.castRingHom (ZMod 2)) pZ43) ∈
        RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 2 := by
      rw [pZ43_mod2]
      exact q2_mem_monicFactors
    let P0 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K43) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K43) (θ := omega43_int) hp2).symm
        ⟨map (Int.castRingHom (ZMod 2)) pZ43, hQ2⟩
    refine ⟨(P0 : Ideal (𝓞 K43)), P0.2, ?_⟩
    right
    have hspan : (P0 : Ideal (𝓞 K43)) = Ideal.span
        ({(2 : 𝓞 K43), Polynomial.aeval (omega43_int : 𝓞 K43) pZ43} : Set (𝓞 K43)) := by
      simpa [P0] using (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
        (K := K43) (θ := omega43_int) hp2 (Q := pZ43) hQ2)
    have hspan2 : (P0 : Ideal (𝓞 K43)) = Ideal.span ({(2 : 𝓞 K43)} : Set (𝓞 K43)) := by
      rw [hspan]
      simp [aeval_theta_pZ43]
    exact ⟨(2 : 𝓞 K43), hspan2⟩
  · -- p = 3: Kummer–Dedekind даёт P₃ над (3) с inertiaDeg = 2
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hp3 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega43_int : 𝓞 K43) := by
      rw [exponent_omega43_one]
      norm_num
    have hQmem3 : q3 ∈ RingOfIntegers.monicFactorsMod (omega43_int : 𝓞 K43) 3 := q3_mem_monicFactors
    let P3 : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K43) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K43) (θ := omega43_int) hp3).symm
        ⟨q3, hQmem3⟩
    refine ⟨(P3 : Ideal (𝓞 K43)), P3.2, ?_⟩
    left
    have hfd : ((P3 : Ideal (𝓞 K43)).inertiaDeg ℤ) = 2 := by
      have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
        (K := K43) (θ := omega43_int) hp3 (Q := q3) hQmem3
      rw [q3_natDegree] at h'
      simpa [P3] using h'
    rw [hfd]
    norm_num
    exact lt_of_le_of_lt hfloor_le4 (by norm_num : (4 : ℕ) < 9)
  · -- p = 4: 4 не простое
    have hnp4 : ¬ Nat.Prime 4 := by norm_num
    exact (hnp4 hpprime).elim

/-- classNumber K43 = 1 -/
theorem witness_classNumber_one : NumberField.classNumber K43 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K43)).mpr ringOfIntegers_PID_galois

end W43
-- =====================================================================
-- X-свидетели: знакопеременные суммы цифр периодов 1/11 (база 2) и 1/43 (база 3)
-- =====================================================================

-- wm_sgn: определён в основной секции (наш), здесь не дублируем
/-- Цифры периода 1/11 в базе 2: 0.(0001011101)₂, T = 10 -/
def wm_d11_2 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | _ => 0

/-- X_{T/2}(1/11, b=2) = Σ_{i<10} d_i·(−1)^i = −3 -/
theorem wm_X11_2 :
    (∑ i ∈ Finset.range 10, (wm_d11_2 i : ℤ) * wm_sgn i) = -3 := by
  norm_num [Finset.sum_range_succ, wm_d11_2, wm_sgn]

/-- classNumber K11 = 1 -/
theorem wm11_classNumber_one : NumberField.classNumber W11.K11 = 1 :=
  W11.witness11_classNumber_one

/-- X-лемма p = 11: X_{T/2} = −(2+1)·classNumber K11 -/
theorem wm_x11 :
    (∑ i ∈ Finset.range 10, (wm_d11_2 i : ℤ) * wm_sgn i) =
      -(((2 : ℕ) + 1) : ℤ) * (NumberField.classNumber W11.K11) := by
  rw [wm_X11_2, wm11_classNumber_one]
  norm_num

/-- Цифры периода 1/43 в базе 3: T = 42 -/
def wm_d43_3 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 2
  | 10 => 0
  | 11 => 2
  | 12 => 0
  | 13 => 0
  | 14 => 2
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 2
  | 19 => 1
  | 20 => 0
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 0
  | 26 => 1
  | 27 => 0
  | 28 => 0
  | 29 => 1
  | 30 => 0
  | 31 => 2
  | 32 => 0
  | 33 => 2
  | 34 => 2
  | 35 => 0
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 0
  | 40 => 1
  | 41 => 2
  | _ => 0

/-- X_{T/2}(1/43, b=3) = Σ_{i<42} d_i·(−1)^i = −4 -/
theorem wm_X43_3 :
    (∑ i ∈ Finset.range 42, (wm_d43_3 i : ℤ) * wm_sgn i) = -4 := by
  norm_num [Finset.sum_range_succ, wm_d43_3, wm_sgn]

/-- classNumber K43 = 1 -/
theorem wm43_classNumber_one : NumberField.classNumber W43.K43 = 1 :=
  W43.witness_classNumber_one

/-- X-лемма p = 43: X_{T/2} = −(3+1)·classNumber K43 -/
theorem wm_x43 :
    (∑ i ∈ Finset.range 42, (wm_d43_3 i : ℤ) * wm_sgn i) =
      -(((3 : ℕ) + 1) : ℤ) * (NumberField.classNumber W43.K43) := by
  rw [wm_X43_3, wm43_classNumber_one]
  norm_num

end WitnessMore