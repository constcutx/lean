import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

open scoped Polynomial NumberField Matrix
open Polynomial

noncomputable section

namespace WitnessP23

/-- f23 = X^2 - X + 6 : минимальный многочлен omega = (1+sqrt(-23))/2 -/
abbrev f23 : ℚ[X] := X ^ 2 - X + 6

lemma f23_natDegree : f23.natDegree = 2 := by
  unfold f23
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + (6 : ℚ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (6 : ℚ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (6 : ℚ[X]) = X ^ 2 + (-X + (6 : ℚ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (6 : ℚ[X]))]
  · exact hdegX2
  · omega

lemma f23_eval_ne_zero (x : ℚ) : f23.eval x ≠ 0 := by
  intro h
  simp [f23] at h
  nlinarith [sq_nonneg (2 * x - 1)]

lemma f23_ne_zero : f23 ≠ 0 := by
  intro h
  have hnd := f23_natDegree
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma f23_irreducible : Irreducible f23 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f23_natDegree]
    norm_num
  · intro x hx
    exact f23_eval_ne_zero x (IsRoot.def.mp hx)

instance : Fact (Irreducible f23) := ⟨f23_irreducible⟩

/-- K23 = Q(omega23), omega23 = (1+sqrt(-23))/2 -/
abbrev K23 : Type := AdjoinRoot f23

/-- omega23 : корень f23 в K23 -/
abbrev omega23 : K23 := AdjoinRoot.root f23

lemma omega23_sq_sub : omega23 ^ 2 - omega23 + (6 : K23) = 0 := by
  have h := AdjoinRoot.eval₂_root f23
  simpa [f23, omega23] using h

lemma omega23_isIntegral : IsIntegral ℤ (omega23 : K23) := by
  refine ⟨X ^ 2 - X + (6 : ℤ[X]), ?_, ?_⟩
  · -- Monic (X^2 - X + 6 : ℤ[X])
    have hnd : (X ^ 2 - X + (6 : ℤ[X])).natDegree = 2 := by
      have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
        simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
      have hdeglin : (-X + (6 : ℤ[X])).natDegree = 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (6 : ℤ[X]))]
        · simp [Polynomial.natDegree_neg]
        · simp
      rw [show X ^ 2 - X + (6 : ℤ[X]) = X ^ 2 + (-X + (6 : ℤ[X])) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (6 : ℤ[X]))]
      · exact hdegX2
      · omega
    unfold Monic leadingCoeff
    rw [hnd]
    norm_num [coeff_X_pow, coeff_X]
  · -- aeval omega23 (X^2 - X + 6 : ℤ[X]) = 0
    change eval₂ (algebraMap ℤ K23) omega23 (X ^ 2 - X + (6 : ℤ[X])) = 0
    simp [omega23_sq_sub]

/-- omega23 как элемент кольца целых -/
def omega23_int : 𝓞 K23 := ⟨omega23, omega23_isIntegral⟩

@[simp] lemma coe_omega23_int : (omega23_int : K23) = omega23 := rfl

lemma finrank_K23 : Module.finrank ℚ K23 = 2 := by
  change Module.finrank ℚ (AdjoinRoot f23) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero)]
  rw [AdjoinRoot.powerBasis_dim]
  exact f23_natDegree

-- =====================================================================
-- Шаг: (1, omega23) — ℤ-базис 𝓞 K23. Подготовительные леммы.
-- =====================================================================

lemma f23_monic : f23.Monic := by
  unfold f23 Monic leadingCoeff
  rw [f23_natDegree]
  norm_num [coeff_X_pow, coeff_X]

lemma f23_nextCoeff : f23.nextCoeff = (-1 : ℚ) := by
  unfold f23 Polynomial.nextCoeff
  rw [f23_natDegree]
  norm_num [coeff_X_pow, coeff_X]

/-- omega23^2 = omega23 - 6 -/
lemma omega23_sq : omega23 ^ 2 = omega23 - (6 : K23) := by
  apply eq_sub_of_add_eq
  calc
    omega23 ^ 2 + 6 = (omega23 ^ 2 - omega23 + 6) + omega23 := by ring
    _ = omega23 := by rw [omega23_sq_sub, zero_add]

/-- 1 - omega23 — второй корень f23 -/
lemma conj23_root : (1 - omega23) ^ 2 - (1 - omega23) + (6 : K23) = 0 := by
  calc
    (1 - omega23) ^ 2 - (1 - omega23) + 6 = omega23 ^ 2 - omega23 + 6 := by ring
    _ = 0 := omega23_sq_sub

/-- (2*omega23 - 1)^2 = -23 -/
lemma two_omega23_sub_one_sq : (2 * omega23 - 1) ^ 2 = (-23 : K23) := by
  calc
    (2 * omega23 - 1) ^ 2 = 4 * omega23 ^ 2 - 4 * omega23 + 1 := by ring
    _ = 4 * (omega23 - 6) - 4 * omega23 + 1 := by rw [omega23_sq]
    _ = -23 := by ring

/-- след 1 равен 2 (размерность) -/
lemma trace23_one : Algebra.trace ℚ K23 (1 : K23) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K23) (x := (1 : ℚ))
  rw [show algebraMap ℚ K23 (1 : ℚ) = (1 : K23) by simp] at h
  rw [finrank_K23] at h
  norm_num at h
  exact h

/-- 1 - omega23 — корень f23 (условие для подъёма sigma23) -/
lemma sigma23_root_condition : f23.eval₂ (algebraMap ℚ K23) (1 - omega23) = 0 := by
  rw [← Polynomial.aeval_def]
  calc
    aeval (1 - omega23) f23 = (1 - omega23) ^ 2 - (1 - omega23) + (6 : K23) := by
      simp [f23]
      norm_num [Polynomial.aeval_def]
    _ = 0 := conj23_root

/-- нетривиальный автоморфизм колец K23: sigma23(omega23) = 1 - omega23 -/
noncomputable def sigma23 : K23 →+* K23 :=
  AdjoinRoot.lift (algebraMap ℚ K23) (1 - omega23) sigma23_root_condition

@[simp] lemma sigma23_omega : sigma23 omega23 = 1 - omega23 := by
  simp [sigma23, omega23]

lemma sigma23_sq_omega : sigma23 (sigma23 omega23) = omega23 := by
  calc
    sigma23 (sigma23 omega23) = sigma23 (1 - omega23) := by rw [sigma23_omega]
    _ = 1 - (1 - omega23) := by simp [sigma23_omega]
    _ = omega23 := by ring

/-- произведение сопряжённых: omega23·(1-omega23) = 6 (норма omega23) -/
lemma omega23_mul_conj : omega23 * (1 - omega23) = (6 : K23) := by
  calc
    omega23 * (1 - omega23) = omega23 - omega23 ^ 2 := by ring
    _ = omega23 - (omega23 - 6) := by rw [omega23_sq]
    _ = 6 := by ring

/-- след omega23 равен 1: minpoly omega23 = X^2 - X + 6, nextCoeff = -1 -/
lemma omega23_trace : Algebra.trace ℚ K23 omega23 = 1 := by
  have hmp0 := AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f23) f23_monic
  rw [AdjoinRoot.powerBasis_gen] at hmp0
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K23)
    (AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero)
  rw [AdjoinRoot.powerBasis_gen] at ht
  rw [hmp0, f23_nextCoeff] at ht
  norm_num at ht
  exact ht

-- =====================================================================
-- След, сигма, координаты: машинерия (порт witness_p7, p=7 → p=23).
-- =====================================================================

/-- след аддитивен -/
lemma trace_add (x y : K23) :
    Algebra.trace ℚ K23 (x + y) = Algebra.trace ℚ K23 x + Algebra.trace ℚ K23 y := by
  exact map_add (Algebra.trace ℚ K23) x y

/-- след однороден по ℚ-скалярам -/
lemma trace_smul (q : ℚ) (x : K23) :
    Algebra.trace ℚ K23 (q • x) = q • Algebra.trace ℚ K23 x := by
  exact map_smul (Algebra.trace ℚ K23) q x

/-- tr(q·1) = 2q -/
lemma trace_smul_one (q : ℚ) : Algebra.trace ℚ K23 (q • (1 : K23)) = 2 * q := by
  have hq : q • (1 : K23) = algebraMap ℚ K23 q := by
    rw [Algebra.smul_def]
    simp
  rw [hq]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K23) (x := q)
  rw [finrank_K23] at h
  norm_num at h
  exact h

/-- tr(u·1 + v·ω) = 2u + v -/
lemma trace_coord (u v : ℚ) :
    Algebra.trace ℚ K23 (u • (1 : K23) + v • omega23) = 2 * u + v := by
  rw [trace_add, trace_smul_one]
  rw [trace_smul, omega23_trace]
  simp [smul_eq_mul]

/-- (целое) как элемент K23: algebraMap(z:ℚ) = (z : K23) -/
lemma alg_rat_int (z : ℤ) : algebraMap ℚ K23 (z : ℚ) = (z : K23) := by
  have hT : (algebraMap ℚ K23).comp (algebraMap ℤ ℚ) = algebraMap ℤ K23 := by
    apply RingHom.ext_int
  simpa using congrFun hT z

/-- sigma фиксирует ℚ -/
lemma sigma23_algebraMap (q : ℚ) :
    sigma23 (algebraMap ℚ K23 q) = algebraMap ℚ K23 q := by
  simpa [sigma23] using
    (AdjoinRoot.lift_of (f := f23) (i := algebraMap ℚ K23) (a := 1 - omega23)
      (h := sigma23_root_condition) (x := q))

/-- sigma коммутирует с ℚ-скалярами -/
lemma sigma23_smul (q : ℚ) (x : K23) : sigma23 (q • x) = q • sigma23 x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K23 => t * sigma23 x) (sigma23_algebraMap q)

/-- sigma координатной записи -/
lemma sigma23_coord (u v : ℚ) :
    sigma23 (u • (1 : K23) + v • omega23) = u • (1 : K23) + v • (1 - omega23) := by
  rw [map_add, sigma23_smul, sigma23_smul]
  rw [map_one, sigma23_omega]

/-- образ элемента кольца целых под sigma снова цел -/
def sigma23_int (y : 𝓞 K23) : 𝓞 K23 :=
  ⟨sigma23 (y : K23), map_isIntegral_int (f := sigma23) y.2⟩

@[simp] lemma coe_sigma23_int (y : 𝓞 K23) : (sigma23_int y : K23) = sigma23 (y : K23) := rfl

/-- представление любого элемента K23 в базисе (1, ω23) -/
lemma coord_two (z : K23) : ∃ u v : ℚ, z = u • (1 : K23) + v • omega23 := by
  let pb : PowerBasis ℚ K23 := AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero).dim = 2
    rw [AdjoinRoot.powerBasis_dim, f23_natDegree]
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ K23 := pb.basis.reindex e
  have hb0 : b 0 = (1 : K23) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omega23 := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root f23 = omega23
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc
    z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K23) + b.repr z 1 • omega23 := by rw [hb0, hb1]

/-- координатная запись через алгебраическое умножение -/
lemma smul_coord_alg (u v : ℚ) :
    u • (1 : K23) + v • omega23 = algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23 := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K23 в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K23 x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ K23) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ K23 (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K23) = 0 := by
      have h1 := congrArg (algebraMap ℚ K23) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨p, hp, h0⟩
  refine ⟨p, hp, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ K23).comp (algebraMap ℤ ℚ) = algebraMap ℤ K23 := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ K23 (eval₂ (algebraMap ℤ ℚ) x p) =
      eval₂ (algebraMap ℤ K23) (algebraMap ℚ K23 x) p := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K23, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ K23 x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (k : ℤ) : 𝓞 K23 :=
  ⟨algebraMap ℚ K23 (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ K23) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem k : K23) = algebraMap ℚ K23 (k : ℚ) := rfl

/-- 23v и 23v² целые ⇒ v целое (аналог леммы для p=7 с 23 вместо 7) -/
lemma int_of_mul_sq_23 {v : ℚ} (h23v : ∃ m : ℤ, (m : ℚ) = 23 * v)
    (h23v2 : ∃ n : ℤ, (n : ℚ) = 23 * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h23v with ⟨m, hm⟩
  rcases h23v2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((23 * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = (23 * v) ^ 2 := by rw [hm]
      _ = (23 : ℚ) * (23 * v ^ 2) := by ring
      _ = (23 : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((23 * n : ℤ) : ℚ) := by norm_num
  have hmz : m ^ 2 = 23 * n := Rat.intCast_injective hqq
  have h23div : (23 : ℤ) ∣ m ^ 2 := ⟨n, hmz⟩
  have hp23 : Nat.Prime 23 := by
    rw [Nat.prime_def_lt]
    constructor
    · norm_num
    · intro d hd hdiv
      interval_cases d <;> simp at hdiv ⊢
  have hdivnat : 23 ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp23 m h23div
  have hdivz : (23 : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq : (23 : ℚ) * (k : ℚ) = 23 * v := by
    have hkq' : ((23 * k : ℤ) : ℚ) = 23 * v := by
      rw [← hk]
      exact hm
    simpa using hkq'
  exact mul_left_cancel₀ (by norm_num : (23 : ℚ) ≠ 0) hkq

/-- (v·δ)^2 = -23v², где δ = 2ω23−1 -/
lemma coord_sq_23 (v : ℚ) :
    (v • (2 * omega23 - 1)) ^ 2 = algebraMap ℚ K23 (-23 * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K23 v * (2 * omega23 - 1)) ^ 2 =
        algebraMap ℚ K23 v ^ 2 * (2 * omega23 - 1) ^ 2 := by ring
    _ = algebraMap ℚ K23 (v ^ 2) * (2 * omega23 - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ K23 (v ^ 2) * (-23 : K23) := by rw [two_omega23_sub_one_sq]
    _ = algebraMap ℚ K23 (v ^ 2) * algebraMap ℚ K23 (-23 : ℚ) := by
      rw [show (-23 : K23) = algebraMap ℚ K23 (-23 : ℚ) by
        norm_num]
    _ = algebraMap ℚ K23 (v ^ 2 * -23) := by rw [← map_mul]
    _ = algebraMap ℚ K23 (-23 * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = -23v -/
lemma coord_mul_delta_23 (v : ℚ) :
    (v • (2 * omega23 - 1)) * (2 * omega23 - 1) = algebraMap ℚ K23 (-23 * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ K23 v * (2 * omega23 - 1)) * (2 * omega23 - 1) =
        algebraMap ℚ K23 v * ((2 * omega23 - 1) * (2 * omega23 - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ K23 v * (2 * omega23 - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ K23 v * (-23 : K23) := by rw [two_omega23_sub_one_sq]
    _ = algebraMap ℚ K23 v * algebraMap ℚ K23 (-23 : ℚ) := by
      rw [show (-23 : K23) = algebraMap ℚ K23 (-23 : ℚ) by norm_num]
    _ = algebraMap ℚ K23 (-23 * v) := by
      rw [mul_comm, ← map_mul]

/-- x − σ(x) = v·(2ω23−1) для x = u + vω23 -/
lemma sigma_sub_coord (u v : ℚ) :
    (u • (1 : K23) + v • omega23) - sigma23 (u • (1 : K23) + v • omega23) =
      v • (2 * omega23 - 1) := by
  rw [sigma23_coord]
  calc
    (u • (1 : K23) + v • omega23) - (u • (1 : K23) + v • (1 - omega23)) =
        v • omega23 - v • (1 - omega23) := by abel
    _ = v • (omega23 - (1 - omega23)) := by rw [← smul_sub]
    _ = v • (2 * omega23 - 1) := by congr 1; ring

/-- если x = u + vω23 ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral23 {x0 : 𝓞 K23} {u v : ℚ}
    (hz : (x0 : K23) = u • (1 : K23) + v • omega23) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 K23 := x0 - sigma23_int x0
  let d0 : 𝓞 K23 := (2 : 𝓞 K23) * omega23_int - 1
  have hy : (y0 : K23) = v • (2 * omega23 - 1) := by
    change (x0 : K23) - (sigma23_int x0 : K23) = v • (2 * omega23 - 1)
    change (x0 : K23) - sigma23 (x0 : K23) = v • (2 * omega23 - 1)
    rw [hz, sigma_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 K23) : K23) = algebraMap ℚ K23 (-23 * v ^ 2) := by
    change (y0 : K23) * (y0 : K23) = algebraMap ℚ K23 (-23 * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_23 v
  have hint1 : IsIntegral ℤ (algebraMap ℚ K23 (-23 * v ^ 2)) := by
    rw [← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-23 * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = 23 * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 K23) : K23) = algebraMap ℚ K23 (-23 * v) := by
    change (y0 : K23) * (2 * omega23 - 1) = algebraMap ℚ K23 (-23 * v)
    rw [hy]
    exact coord_mul_delta_23 v
  have hint2 : IsIntegral ℤ (algebraMap ℚ K23 (-23 * v)) := by
    rw [← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-23 * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = 23 * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_mul_sq_23 h2 h1

/-- если x = u + vω23 ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral23 {x0 : 𝓞 K23} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K23) = u • (1 : K23) + v • omega23) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 K23 := x0 - int_elem k * omega23_int
  have ht : (t0 : K23) = algebraMap ℚ K23 u := by
    change (x0 : K23) - algebraMap ℚ K23 (k : ℚ) * omega23 = algebraMap ℚ K23 u
    rw [hz, smul_coord_alg]
    have hkv : algebraMap ℚ K23 v = algebraMap ℚ K23 (k : ℚ) :=
      (congrArg (algebraMap ℚ K23) hv).symm
    rw [hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ K23 u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, omega23) — ℤ-порождающая 𝓞 K23: каждый x = a + b·omega23, a,b ∈ ℤ -/
lemma integral_basis23 (x0 : 𝓞 K23) : ∃ a b : ℤ,
    (x0 : K23) = algebraMap ℚ K23 (a : ℚ) + algebraMap ℚ K23 (b : ℚ) * omega23 := by
  rcases coord_two (x0 : K23) with ⟨u, v, hz⟩
  rcases v_integer_of_integral23 (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral23 (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz, smul_coord_alg]
  rw [← ha, ← hb]

-- =====================================================================
-- Дискриминант: discr K23 = -23.
-- =====================================================================

/-- след omega23^2 = tr(omega23 - 6) = 1 - 12 = -11 -/
lemma trace23_six : Algebra.trace ℚ K23 (6 : K23) = 12 := by
  rw [show (6 : K23) = algebraMap ℚ K23 (6 : ℚ) by norm_num]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K23) (x := (6 : ℚ))
  rw [finrank_K23] at h
  norm_num at h
  exact h

lemma omega23_sq_trace : Algebra.trace ℚ K23 (omega23 ^ 2) = -11 := by
  rw [omega23_sq]
  rw [map_sub]
  rw [omega23_trace, trace23_six]
  norm_num

/-- PowerBasis K23 над ℚ -/
def pb23 : PowerBasis ℚ K23 := AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero

lemma pb23_dim : pb23.dim = 2 := by
  change (AdjoinRoot.powerBasis (K := ℚ) (f := f23) f23_ne_zero).dim = 2
  rw [AdjoinRoot.powerBasis_dim, f23_natDegree]

/-- ℚ-базис (1, omega23) поля K23 -/
noncomputable def basis_K23 : Module.Basis (Fin 2) ℚ K23 :=
  pb23.basis.reindex (finCongr pb23_dim)

lemma basis_K23_0 : basis_K23 0 = (1 : K23) := by
  unfold basis_K23
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb23_dim).symm (0 : Fin 2) = ⟨0, by rw [pb23_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb23.basis_eq_pow]
  simp

lemma basis_K23_1 : basis_K23 1 = omega23 := by
  unfold basis_K23
  rw [Module.Basis.reindex_apply]
  have he : (finCongr pb23_dim).symm (1 : Fin 2) = ⟨1, by rw [pb23_dim]; norm_num⟩ := by
    rw [finCongr_symm_apply]
    ext <;> simp
  rw [he, pb23.basis_eq_pow, pow_one]
  change AdjoinRoot.root f23 = omega23
  rfl

/-- матрица следов базиса (1, omega23): [[2,1],[1,-11]] -/
lemma traceMatrix_basis_K23 :
    Algebra.traceMatrix ℚ (fun i : Fin 2 => basis_K23 i) =
      !![(2 : ℚ), 1; 1, -11] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K23_0, trace23_one]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K23_0, basis_K23_1,
      omega23_trace]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K23_0, basis_K23_1,
      omega23_trace]
  · simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basis_K23_1]
    rw [← pow_two, omega23_sq_trace]

/-- discr ℚ (1, omega23) = -23 -/
lemma discr_basis_K23 : Algebra.discr ℚ (fun i : Fin 2 => basis_K23 i) = (-23 : ℚ) := by
  rw [Algebra.discr_def]
  rw [traceMatrix_basis_K23]
  norm_num [Matrix.det_fin_two]

/-- координаты элементов 𝓞 K23 в ℚ-базисе (1, omega23) — целые -/
lemma basis_K23_repr_coord {z : K23} {u v : ℚ}
    (hz : z = u • (1 : K23) + v • omega23) :
    basis_K23.repr z 0 = u ∧ basis_K23.repr z 1 = v := by
  let c : Fin 2 →₀ ℚ := Finsupp.single 0 u + Finsupp.single 1 v
  have hrepr : basis_K23.repr z = c := by
    calc
      basis_K23.repr z = basis_K23.repr (u • (1 : K23) + v • omega23) := by rw [hz]
      _ = u • basis_K23.repr (1 : K23) + v • basis_K23.repr omega23 := by
        rw [map_add]
        rw [map_smul]
        rw [map_smul]
      _ = u • Finsupp.single 0 (1 : ℚ) + v • Finsupp.single 1 (1 : ℚ) := by
        rw [show basis_K23.repr (1 : K23) = Finsupp.single 0 (1 : ℚ) by
          rw [← basis_K23_0]
          exact basis_K23.repr_self 0]
        rw [show basis_K23.repr omega23 = Finsupp.single 1 (1 : ℚ) by
          rw [← basis_K23_1]
          exact basis_K23.repr_self 1]
      _ = c := by
        rw [Finsupp.smul_single, Finsupp.smul_single]
        simp [c, smul_eq_mul]
  constructor
  · rw [hrepr]
    simp [c]
  · rw [hrepr]
    simp [c]

/-- для целого x координаты в базисе (1, omega23) целые -/
lemma repr_integral23 (x0 : 𝓞 K23) : ∀ i : Fin 2,
    IsIntegral ℤ (basis_K23.repr (algebraMap (𝓞 K23) K23 x0) i) := by
  rcases integral_basis23 x0 with ⟨a, b, hab⟩
  have hsmul : algebraMap (𝓞 K23) K23 x0 =
      (a : ℚ) • (1 : K23) + (b : ℚ) • omega23 := by
    calc
      algebraMap (𝓞 K23) K23 x0 = (x0 : K23) := rfl
      _ = algebraMap ℚ K23 (a : ℚ) + algebraMap ℚ K23 (b : ℚ) * omega23 := hab
      _ = (a : ℚ) • (1 : K23) + (b : ℚ) • omega23 := (smul_coord_alg (a : ℚ) (b : ℚ)).symm
  intro i
  rcases basis_K23_repr_coord hsmul with ⟨h0, h1⟩
  fin_cases i
  · change IsIntegral ℤ (basis_K23.repr (algebraMap (𝓞 K23) K23 x0) 0)
    rw [h0]
    exact isIntegral_int_rat a
  · change IsIntegral ℤ (basis_K23.repr (algebraMap (𝓞 K23) K23 x0) 1)
    rw [h1]
    exact isIntegral_int_rat b

/-- discr K23 = -23 -/
theorem discr_K23 : NumberField.discr K23 = -23 := by
  classical
  apply Rat.intCast_injective
  rw [NumberField.coe_discr K23]
  have h : ∀ i : Fin 2, ∀ j : Module.Free.ChooseBasisIndex ℤ (𝓞 K23),
      IsIntegral ℤ ((basis_K23.toMatrix (NumberField.integralBasis K23)) i j) := by
    intro i j
    change IsIntegral ℤ (basis_K23.repr (NumberField.integralBasis K23 j) i)
    rw [NumberField.integralBasis_apply]
    exact repr_integral23 (NumberField.RingOfIntegers.basis K23 j) i
  have h' : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K23), ∀ j : Fin 2,
      IsIntegral ℤ (((NumberField.integralBasis K23).toMatrix basis_K23) i j) := by
    intro i j
    change IsIntegral ℤ ((NumberField.integralBasis K23).repr (basis_K23 j) i)
    fin_cases j
    · change IsIntegral ℤ ((NumberField.integralBasis K23).repr (basis_K23 0) i)
      rw [basis_K23_0]
      change IsIntegral ℤ ((NumberField.integralBasis K23).repr (1 : K23) i)
      rw [show (1 : K23) = algebraMap (𝓞 K23) K23 (1 : 𝓞 K23) by simp]
      rw [NumberField.integralBasis_repr_apply]
      exact isIntegral_int_rat ((NumberField.RingOfIntegers.basis K23).repr (1 : 𝓞 K23) i)
    · change IsIntegral ℤ ((NumberField.integralBasis K23).repr (basis_K23 1) i)
      rw [basis_K23_1]
      change IsIntegral ℤ ((NumberField.integralBasis K23).repr omega23 i)
      rw [show omega23 = algebraMap (𝓞 K23) K23 omega23_int by simp]
      rw [NumberField.integralBasis_repr_apply]
      exact isIntegral_int_rat ((NumberField.RingOfIntegers.basis K23).repr omega23_int i)
  have heq := Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral (K := K23)
    (b := basis_K23) (b' := NumberField.integralBasis K23) h h'
  rw [← heq]
  simpa using discr_basis_K23

-- =====================================================================
-- ══ СЕКЦИЯ C: ℤ-базис (1, omega23) кольца 𝓞 K23 (порт witness_p19) ══
-- =====================================================================

/-- ((k : 𝓞 K23) : K23) = (k : K23) -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K23) : K23) = (k : K23) := by
  rfl

/-- (int_elem k : 𝓞 K23) = (k : 𝓞 K23) -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K23) := by
  apply Subtype.ext
  change algebraMap ℚ K23 (k : ℚ) = ((k : 𝓞 K23) : K23)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

/-- представление целого в 𝓞-терминах -/
lemma integral_basis23_internal (x0 : 𝓞 K23) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega23_int := by
  rcases integral_basis23 x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K23) = (int_elem a : K23) + (int_elem b : K23) * omega23
  rw [hx]
  simp

/-- вектор базиса: i=0 → 1, i=1 → omega23_int -/
def basis23_vec (i : Fin 2) : 𝓞 K23 := if i = 0 then (1 : 𝓞 K23) else omega23_int

@[simp] lemma basis23_vec_zero : basis23_vec 0 = (1 : 𝓞 K23) := by
  simp [basis23_vec]

@[simp] lemma basis23_vec_one : basis23_vec 1 = omega23_int := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [basis23_vec, h]

/-- ℚ-независимость (1, ω) в K23 -/
lemma one_omega_indep_rat (a b : ℚ)
    (h : algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23 = 0) : a = 0 ∧ b = 0 := by
  let g : Fin 2 → ℚ := fun i => if i = 0 then a else b
  have hg : (∑ i : Fin 2, g i • basis_K23 i) = 0 := by
    rw [Fin.sum_univ_two]
    simp [g, Algebra.smul_def, basis_K23_0, basis_K23_1]
    exact h
  have hlin := (Fintype.linearIndependent_iff.mp basis_K23.linearIndependent) g hg
  refine ⟨?_, ?_⟩
  · simpa [g] using hlin 0
  · simpa [g] using hlin 1

/-- линейная независимость (1, ω) над ℤ в 𝓞 -/
lemma basis23_linearIndependent : LinearIndependent ℤ basis23_vec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hz : (g 0 : 𝓞 K23) + (g 1 : 𝓞 K23) * omega23_int = 0 := by
    simpa [basis23_vec_zero, basis23_vec_one] using hg
  have hzK : ((g 0 : ℤ) : K23) + ((g 1 : ℤ) : K23) * omega23 = 0 := by
    have hzv := congrArg (fun t : 𝓞 K23 => (t : K23)) hz
    simpa [coe_intCast_ringOfIntegers] using hzv
  have hzKq : algebraMap ℚ K23 ((g 0 : ℤ) : ℚ) +
      algebraMap ℚ K23 ((g 1 : ℤ) : ℚ) * omega23 = 0 := by
    rw [← alg_rat_int (g 0), ← alg_rat_int (g 1)] at hzK
    exact hzK
  have hind := one_omega_indep_rat ((g 0 : ℤ) : ℚ) ((g 1 : ℤ) : ℚ) hzKq
  rcases hind with ⟨hga, hgb⟩
  have hg0 : g 0 = 0 := by exact_mod_cast hga
  have hg1 : g 1 = 0 := by exact_mod_cast hgb
  fin_cases i <;> assumption

/-- (1, omega23) порождает 𝓞 K23 как ℤ-модуль -/
lemma basis23_span : ⊤ ≤ Submodule.span ℤ (Set.range basis23_vec) := by
  intro x hx
  rcases integral_basis23_internal x with ⟨a, b, hxab⟩
  rw [hxab]
  rw [int_elem_eq_intCast a, int_elem_eq_intCast b]
  have hva : (a : 𝓞 K23) = a • basis23_vec 0 := by
    simp [basis23_vec_zero]
  have hvb : (b : 𝓞 K23) * omega23_int = b • basis23_vec 1 := by
    simp [basis23_vec_one]
  rw [hva, hvb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
    (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))

/-- ℤ-базис кольца целых: b23 0 = 1, b23 1 = omega23_int -/
noncomputable def b23 : Module.Basis (Fin 2) ℤ (𝓞 K23) :=
  Module.Basis.mk basis23_linearIndependent basis23_span

lemma b23_apply_zero : b23 0 = (1 : 𝓞 K23) := by
  simpa [b23, basis23_vec_zero] using
    (Module.Basis.coe_mk basis23_linearIndependent basis23_span)

lemma b23_apply_one : b23 1 = omega23_int := by
  simpa [b23, basis23_vec_one] using
    (Module.Basis.coe_mk basis23_linearIndependent basis23_span)

/-- ранг 𝓞 K23 над ℤ равен 2 -/
lemma finrankZ_ringOfIntegers : Module.finrank ℤ (𝓞 K23) = 2 := by
  rw [Module.finrank_eq_card_basis b23]
  norm_num

-- =====================================================================
-- ══ СЕКЦИЯ D: K23 мнимое квадратичное: места, M-граница ══
-- =====================================================================

/-- гомоморфизм в ℝ сохраняет целые числа -/
lemma ringHom_intCast (ρ : K23 →+* ℝ) (n : ℤ) : ρ (n : K23) = (n : ℝ) := by
  simpa using congrArg (fun f : ℤ →+* ℝ => f n)
    (RingHom.ext_int (ρ.comp (Int.castRingHom K23)) (Int.castRingHom ℝ))

/-- не существует вещественного вложения K23 (так как (2ω−1)² = −23) -/
lemma no_real_embedding (φ : K23 →+* ℂ) (hφ : NumberField.ComplexEmbedding.IsReal φ) : False := by
  let ρ : K23 →+* ℝ := hφ.embedding
  have hpos : 0 ≤ ρ ((2 * omega23 - 1) ^ 2) := by
    rw [map_pow]
    exact sq_nonneg (ρ (2 * omega23 - 1))
  have hneg : ρ ((2 * omega23 - 1) ^ 2) = (-23 : ℝ) := by
    rw [two_omega23_sub_one_sq]
    rw [show (-23 : K23) = ((-23 : ℤ) : K23) by norm_num]
    simpa using (ringHom_intCast ρ (-23 : ℤ))
  linarith

/-- вещественных комплексных вложений нет -/
instance realEmbedding_empty : IsEmpty
    {φ : K23 →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
  ⟨fun ⟨φ, hφ⟩ => no_real_embedding φ hφ⟩

/-- у K23 нет вещественных бесконечных мест -/
lemma nrRealPlaces_zero : NumberField.InfinitePlace.nrRealPlaces K23 = 0 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings (K := K23)]
  rw [Fintype.card_eq_zero_iff]
  infer_instance

/-- ровно одно комплексное место -/
lemma nrComplexPlaces_one : NumberField.InfinitePlace.nrComplexPlaces K23 = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K23
  rw [nrRealPlaces_zero, finrank_K23] at h
  omega

/-- M-граница Минковского для K23 (та же формула, что в ClassNumber.lean) -/
noncomputable def M23 : ℝ :=
  (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K23 *
    (((Nat.factorial (Module.finrank ℚ K23)) : ℝ) /
        (Module.finrank ℚ K23 : ℝ) ^ Module.finrank ℚ K23 *
      Real.sqrt |(NumberField.discr K23 : ℝ)|)

/-- M K23 = (2/π)·√23 -/
lemma M23_reduce : M23 = (2 / Real.pi) * Real.sqrt (23 : ℝ) := by
  unfold M23
  rw [nrComplexPlaces_one, finrank_K23, discr_K23]
  norm_num [Nat.factorial]
  ring

/-- √23 < 2π -/
lemma sqrt23_lt_two_pi : Real.sqrt (23 : ℝ) < 2 * Real.pi := by
  rw [Real.sqrt_lt' (by exact mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
  nlinarith [Real.pi_gt_three]

/-- M K23 < 4 (достаточно для классификации идеалов нормы ≤ M) -/
lemma M23_lt_four : M23 < 4 := by
  rw [M23_reduce]
  have hcpos : 0 < (2 : ℝ) / Real.pi := div_pos (by norm_num) Real.pi_pos
  calc
    (2 / Real.pi) * Real.sqrt (23 : ℝ) < (2 / Real.pi) * (2 * Real.pi) := by
      exact mul_lt_mul_of_pos_left sqrt23_lt_two_pi hcpos
    _ = 4 := by
      field_simp [ne_of_gt Real.pi_pos]
      ring

/-- M K23 > 0 -/
lemma M23_pos : 0 < M23 := by
  rw [M23_reduce]
  positivity

-- =====================================================================
-- ══ СЕКЦИЯ E: координатное умножение и σ-норма в K23 ══
-- =====================================================================

/-- aeval ω23 f23 = 0 -/
lemma aeval_omega23_f23 : aeval omega23 f23 = 0 := by
  change (X ^ 2 - X + (6 : ℚ[X])).eval₂ (algebraMap ℚ K23) omega23 = 0
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X]
  have h6 : (6 : ℚ[X]).eval₂ (algebraMap ℚ K23) omega23 = (6 : K23) := by
    simpa using (Polynomial.eval₂_natCast (R := ℚ) (S := K23)
      (f := (algebraMap ℚ K23 : ℚ →+* K23)) (x := omega23) (n := 6))
  rw [h6]
  exact omega23_sq_sub

/-- произведение линейных комбинаций в базисе (1, ω) -/
lemma mul_linear (a b c d : ℚ) :
    (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) *
        (algebraMap ℚ K23 c + algebraMap ℚ K23 d * omega23) =
      algebraMap ℚ K23 (a * c - 6 * b * d) +
        algebraMap ℚ K23 (a * d + b * c + b * d) * omega23 := by
  have hz0 : f23.eval₂ (algebraMap ℚ K23) omega23 = 0 := by
    simpa [Polynomial.aeval_def] using aeval_omega23_f23
  have hz : (X ^ 2 - X + C (6 : ℚ)).eval₂ (algebraMap ℚ K23) omega23 = 0 := by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    simpa using omega23_sq_sub
  have hmod : (C a + C b * X) * (C c + C d * X) =
      C (a * c - 6 * b * d) + C (a * d + b * c + b * d) * X +
        C (b * d) * (X ^ 2 - X + C (6 : ℚ)) := by
    simp only [map_sub, map_add, map_mul]
    ring
  have hT : ((C (b * d)) * (X ^ 2 - X + C (6 : ℚ))).eval₂ (algebraMap ℚ K23)
      omega23 = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hz]
    simp
  calc
    (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) *
        (algebraMap ℚ K23 c + algebraMap ℚ K23 d * omega23)
        = ((C a + C b * X) * (C c + C d * X)).eval₂ (algebraMap ℚ K23) omega23 := by
          simp [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_C,
            Polynomial.eval₂_X]
    _ = (C (a * c - 6 * b * d) + C (a * d + b * c + b * d) * X).eval₂
          (algebraMap ℚ K23) omega23 := by
          rw [hmod]
          rw [Polynomial.eval₂_add, hT]
          simp
    _ = algebraMap ℚ K23 (a * c - 6 * b * d) +
        algebraMap ℚ K23 (a * d + b * c + b * d) * omega23 := by
          simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X]

/-- σ-координаты: σ(u + vω) = (u+v) + (−v)·ω -/
lemma sigma23_alg_coord (u v : ℚ) :
    sigma23 (algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23) =
      algebraMap ℚ K23 (u + v) + algebraMap ℚ K23 (-v) * omega23 := by
  simp only [map_add, map_mul, sigma23_algebraMap, sigma23_omega]
  rw [mul_sub, mul_one, ← add_sub_assoc, ← map_add, map_neg]
  ring

/-- σ-норма: (u+vω)·σ(u+vω) = u²+uv+6v² -/
lemma sigma_mul_self (u v : ℚ) :
    (algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23) *
        sigma23 (algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23) =
      algebraMap ℚ K23 (u ^ 2 + u * v + 6 * v ^ 2) := by
  rw [sigma23_alg_coord]
  rw [mul_linear u v (u + v) (-v)]
  have hω : u * (-v) + v * (u + v) + v * (-v) = 0 := by ring
  rw [hω]
  simp only [map_zero, zero_mul, add_zero]
  congr 1
  ring

-- =====================================================================
-- ══ СЕКЦИЯ F: classNumber K23 = 3 (P2 = (2,ω) неглавный, порядок 3) ══
-- =====================================================================

/-- идеал P2 = (2, ω) в 𝓞 K23 -/
noncomputable def P2 : Ideal (𝓞 K23) :=
  Ideal.span ({(2 : 𝓞 K23), omega23_int} : Set (𝓞 K23))

/-- сопряжённый идеал P̄2 = (2, 1 - ω) = σ(P2) -/
noncomputable def Pbar2 : Ideal (𝓞 K23) :=
  Ideal.span ({(2 : 𝓞 K23), (1 : 𝓞 K23) - omega23_int} : Set (𝓞 K23))

/-- тождества кастов ℤ→ℚ для координатного умножения -/
lemma int_cast_prod_sub (a b c d : ℤ) :
    ((a : ℚ) * (c : ℚ) - 6 * ((b : ℚ) * (d : ℚ))) = (((a * c - 6 * b * d : ℤ) : ℚ)) := by
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul]
  norm_num
  ring

lemma int_cast_prod_sum (a b c d : ℤ) :
    ((a : ℚ) * (d : ℚ) + (b : ℚ) * (c : ℚ) + (b : ℚ) * (d : ℚ)) =
      (((a * d + b * c + b * d : ℤ) : ℚ)) := by
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul]

/-- равенство алг-линейных форм по (1, ω) ⟺ равенство коэффициентов -/
lemma alg_lin_eq_iff {u v u' v' : ℚ} :
    algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23 =
        algebraMap ℚ K23 u' + algebraMap ℚ K23 v' * omega23 ↔
      u = u' ∧ v = v' := by
  constructor
  · intro h
    have hdiff : algebraMap ℚ K23 (u - u') + algebraMap ℚ K23 (v - v') * omega23 = 0 := by
      rw [map_sub, map_sub]
      have h0 : (algebraMap ℚ K23 u - algebraMap ℚ K23 u') +
          (algebraMap ℚ K23 v - algebraMap ℚ K23 v') * omega23 = 0 := by
        have hz : algebraMap ℚ K23 u + algebraMap ℚ K23 v * omega23 -
            (algebraMap ℚ K23 u' + algebraMap ℚ K23 v' * omega23) = 0 := by
          rw [h]
          ring
        convert hz using 1 <;> ring
      exact h0
    rcases one_omega_indep_rat (u - u') (v - v') hdiff with ⟨hu, hv⟩
    constructor
    · linarith
    · linarith
  · rintro ⟨hu, hv⟩
    rw [hu, hv]

/-- умножение координат в 𝓞 = ℤ[ω]: (a+bω)(c+dω) = (ac-6bd)+(ad+bc+bd)ω -/
lemma coord_mul_int (a b c d : ℤ) :
    (int_elem a + int_elem b * omega23_int) * (int_elem c + int_elem d * omega23_int) =
      int_elem (a * c - 6 * b * d) +
        int_elem (a * d + b * c + b * d) * omega23_int := by
  apply Subtype.ext
  change ((int_elem a + int_elem b * omega23_int) : K23) *
      ((int_elem c + int_elem d * omega23_int) : K23) =
    ((int_elem (a * c - 6 * b * d) +
        int_elem (a * d + b * c + b * d) * omega23_int) : K23)
  simp only [coe_int_elem, coe_omega23_int]
  rw [mul_linear (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ)]
  apply alg_lin_eq_iff.mpr
  constructor
  · rw [← int_cast_prod_sub a b c d]
    ring
  · rw [← int_cast_prod_sum a b c d]

/-- int_elem 0 = 0 -/
@[simp] lemma int_elem_zero : int_elem 0 = (0 : 𝓞 K23) := by
  apply Subtype.ext
  change algebraMap ℚ K23 (0 : ℚ) = (0 : K23)
  simp

/-- int_elem 1 = 1 -/
@[simp] lemma int_elem_one : int_elem 1 = (1 : 𝓞 K23) := by
  apply Subtype.ext
  change algebraMap ℚ K23 (1 : ℚ) = (1 : K23)
  simp

/-- int_elem мультипликативен: int_elem a · int_elem b = int_elem (a·b) -/
lemma int_elem_mul (a b : ℤ) :
    int_elem a * int_elem b = int_elem (a * b) := by
  have hc := coord_mul_int a 0 b 0
  simpa using hc

/-- умножение на (2) в координатах: 2·(a+bω) = (2a)+(2b)ω -/
lemma mul_two_int (a b : ℤ) :
    int_elem 2 * (int_elem a + int_elem b * omega23_int) =
      int_elem (2 * a) + int_elem (2 * b) * omega23_int := by
  simpa using coord_mul_int 2 0 a b

/-- умножение на ω в координатах: (a+bω)·ω = (-6b)+(a+b)ω -/
lemma mul_omega_int (a b : ℤ) :
    (int_elem a + int_elem b * omega23_int) * omega23_int =
      int_elem (-6 * b) + int_elem (a + b) * omega23_int := by
  simpa using coord_mul_int a b 0 1

/-- элемент x = a + bω ∈ 𝓞 (целые координаты) однозначен -/
lemma integral_basis23_unique (x : 𝓞 K23) {a b a' b' : ℤ}
    (hx : (x : K23) = algebraMap ℚ K23 (a : ℚ) + algebraMap ℚ K23 (b : ℚ) * omega23)
    (hx' : (x : K23) = algebraMap ℚ K23 (a' : ℚ) + algebraMap ℚ K23 (b' : ℚ) * omega23) :
    a = a' ∧ b = b' := by
  have hxK := hx.symm.trans hx'
  have h' : algebraMap ℚ K23 ((a : ℚ) - (a' : ℚ)) +
      algebraMap ℚ K23 ((b : ℚ) - (b' : ℚ)) * omega23 = 0 := by
    rw [map_sub, map_sub]
    have h0 : (algebraMap ℚ K23 (a : ℚ) - algebraMap ℚ K23 (a' : ℚ)) +
        (algebraMap ℚ K23 (b : ℚ) - algebraMap ℚ K23 (b' : ℚ)) * omega23 = 0 := by
      have hz : algebraMap ℚ K23 (a : ℚ) + algebraMap ℚ K23 (b : ℚ) * omega23 -
          (algebraMap ℚ K23 (a' : ℚ) + algebraMap ℚ K23 (b' : ℚ) * omega23) = 0 := by
        rw [hxK]
        ring
      convert hz using 1 <;> ring
    exact h0
  rcases one_omega_indep_rat ((a : ℚ) - (a' : ℚ)) ((b : ℚ) - (b' : ℚ)) h' with ⟨hu, hv⟩
  constructor
  · exact_mod_cast (sub_eq_zero.mp hu)
  · exact_mod_cast (sub_eq_zero.mp hv)

/-- каст-хелперы ℤ→ℚ -/
lemma q_twoa_sub_sixb (a b : ℤ) :
    (((2 * a - 6 * b : ℤ) : ℚ)) = 2 * (a : ℚ) - 6 * (b : ℚ) := by
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
  ring

lemma q_2b_add_a_c (a b c : ℤ) :
    (((2 * b + a + c : ℤ) : ℚ)) = 2 * (b : ℚ) + (a : ℚ) + (c : ℚ) := by
  rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat]

/-- (алг a + алг b·ω)·2 = алг(2a) + алг(2b)·ω (в K23) -/
lemma alg_mul_two (a b : ℚ) :
    (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) * algebraMap ℚ K23 (2 : ℚ) =
      algebraMap ℚ K23 (2 * a) + algebraMap ℚ K23 (2 * b) * omega23 := by
  rw [show algebraMap ℚ K23 (2 : ℚ) = algebraMap ℚ K23 (2 : ℚ) +
      algebraMap ℚ K23 (0 : ℚ) * omega23 by simp]
  rw [mul_linear a b 2 0]
  apply alg_lin_eq_iff.mpr
  constructor <;> ring

/-- сумма двух алг-форм: (алг p + алг q·ω) + (алг r + алг s·ω) = алг(p+r) + алг(q+s)·ω -/
lemma alg_add2 (p q r s : ℚ) :
    (algebraMap ℚ K23 p + algebraMap ℚ K23 q * omega23) +
        (algebraMap ℚ K23 r + algebraMap ℚ K23 s * omega23) =
      algebraMap ℚ K23 (p + r) + algebraMap ℚ K23 (q + s) * omega23 := by
  rw [show ((algebraMap ℚ K23 p + algebraMap ℚ K23 q * omega23) +
        (algebraMap ℚ K23 r + algebraMap ℚ K23 s * omega23)) =
      (algebraMap ℚ K23 p + algebraMap ℚ K23 r) +
        (algebraMap ℚ K23 q + algebraMap ℚ K23 s) * omega23 by ring]
  rw [← map_add, ← map_add]

/-- (алг a + алг b·ω)·ω = алг(-6b) + алг(a+b)·ω (в K23) -/
lemma alg_mul_omega (a b : ℚ) :
    (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) * omega23 =
      algebraMap ℚ K23 (-6 * b) + algebraMap ℚ K23 (a + b) * omega23 := by
  calc
    (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) * omega23
        = (algebraMap ℚ K23 a + algebraMap ℚ K23 b * omega23) *
            (algebraMap ℚ K23 (0 : ℚ) + algebraMap ℚ K23 (1 : ℚ) * omega23) := by
            rw [map_zero, map_one]
            ring
    _ = algebraMap ℚ K23 (a * 0 - 6 * b * 1) +
        algebraMap ℚ K23 (a * 1 + b * 0 + b * 1) * omega23 := by
            rw [mul_linear a b 0 1]
    _ = algebraMap ℚ K23 (-6 * b) + algebraMap ℚ K23 (a + b) * omega23 := by
            apply alg_lin_eq_iff.mpr
            constructor <;> ring

/-- x ∈ P2 = (2, ω) ⟺ первая ℤ-координата x = a + bω чётна -/
lemma mem_P2_iff {x : 𝓞 K23} :
    x ∈ P2 ↔ ∃ u v : ℤ, 2 ∣ u ∧
      (x : K23) = algebraMap ℚ K23 (u : ℚ) + algebraMap ℚ K23 (v : ℚ) * omega23 := by
  constructor
  · intro hx
    rcases (Ideal.mem_span_pair.mp hx) with ⟨r, s, hrs⟩
    rcases integral_basis23_internal r with ⟨a1, b1, hr⟩
    rcases integral_basis23_internal s with ⟨a2, b2, hs⟩
    refine ⟨2 * a1 - 6 * b2, 2 * b1 + a2 + b2, ?_, ?_⟩
    · refine ⟨a1 - 3 * b2, ?_⟩
      ring
    · have hxK : (x : K23) =
          ((r : K23) * ((2 : 𝓞 K23) : K23) +
            (s : K23) * (omega23_int : K23)) := by
        exact congrArg (fun t : 𝓞 K23 => (t : K23)) hrs.symm
      have h2v : ((int_elem 2 : 𝓞 K23) : K23) = ((2 : 𝓞 K23) : K23) := by
        exact congrArg (fun t : 𝓞 K23 => (t : K23)) (int_elem_eq_intCast 2)
      have hrK : (r : K23) =
          algebraMap ℚ K23 (a1 : ℚ) + algebraMap ℚ K23 (b1 : ℚ) * omega23 := by
        simpa [coe_int_elem] using congrArg (fun t : 𝓞 K23 => (t : K23)) hr
      have hsK : (s : K23) =
          algebraMap ℚ K23 (a2 : ℚ) + algebraMap ℚ K23 (b2 : ℚ) * omega23 := by
        simpa [coe_int_elem] using congrArg (fun t : 𝓞 K23 => (t : K23)) hs
      calc
        (x : K23)
            = (r : K23) * ((int_elem 2 : 𝓞 K23) : K23) + (s : K23) * omega23 := by
                rw [← h2v] at hxK
                simpa [coe_omega23_int] using hxK
        _ = (algebraMap ℚ K23 (a1 : ℚ) + algebraMap ℚ K23 (b1 : ℚ) * omega23) *
              algebraMap ℚ K23 (2 : ℚ) +
            (algebraMap ℚ K23 (a2 : ℚ) + algebraMap ℚ K23 (b2 : ℚ) * omega23) *
              omega23 := by rw [hrK, hsK]; simp [coe_int_elem]
        _ = algebraMap ℚ K23 (((2 * a1 - 6 * b2 : ℤ) : ℚ)) +
            algebraMap ℚ K23 (((2 * b1 + a2 + b2 : ℤ) : ℚ)) * omega23 := by
              rw [alg_mul_two (a1 : ℚ) (b1 : ℚ)]
              rw [alg_mul_omega (a2 : ℚ) (b2 : ℚ)]
              rw [alg_add2 (2 * (a1 : ℚ)) (2 * (b1 : ℚ)) (-6 * (b2 : ℚ))
                ((a2 : ℚ) + (b2 : ℚ))]
              apply alg_lin_eq_iff.mpr
              constructor
              · rw [q_twoa_sub_sixb]
                ring
              · rw [q_2b_add_a_c]
                ring
  · rintro ⟨u, v, hu, hx⟩
    rcases hu with ⟨k, hk⟩
    have hxint : x = int_elem u + int_elem v * omega23_int := by
      apply Subtype.ext
      change (x : K23) = ((int_elem u + int_elem v * omega23_int) : K23)
      rw [hx]
      simp [coe_int_elem]
    have hku1 : int_elem u = int_elem k * int_elem 2 := by
      rw [int_elem_mul k 2]
      congr 1
      rw [hk]
      ring
    have hku : int_elem u = int_elem k * ((2 : ℤ) : 𝓞 K23) := by
      rw [← int_elem_eq_intCast 2]
      exact hku1
    -- x = k·2 + v·ω ∈ span {2, ω}
    rw [hxint, hku]
    rw [show ((2 : ℤ) : 𝓞 K23) = (2 : 𝓞 K23) by norm_num]
    refine (Ideal.mem_span_pair.mpr ?_)
    exact ⟨int_elem k, int_elem v, rfl⟩

-- =====================================================================
-- СЕКЦИЯ F2: σ-норма в координатах; неглавность P2

/-- квадратичная форма нормы в координатах -/
def Q (u v : ℤ) : ℤ := u ^ 2 + u * v + 6 * v ^ 2

/-- x = u + vω ∈ 𝓞: x·σ(x) = алг(Q u v) -/
lemma sigma_coord_form (u v : ℤ) :
    ((int_elem u + int_elem v * omega23_int) : K23) *
        sigma23 ((int_elem u + int_elem v * omega23_int) : K23) =
      algebraMap ℚ K23 (((Q u v : ℤ) : ℚ)) := by
  change ((int_elem u : K23) + (int_elem v : K23) * omega23) *
      sigma23 ((int_elem u : K23) + (int_elem v : K23) * omega23) =
    algebraMap ℚ K23 ((Q u v : ℤ) : ℚ)
  simp only [coe_int_elem]
  rw [sigma_mul_self (u : ℚ) (v : ℚ)]
  congr 1
  simp [Q]

/-- 4·Q = (2u+v)² + 23v² -/
lemma Q_four_sq (u v : ℤ) : 4 * Q u v = (2 * u + v) ^ 2 + 23 * v ^ 2 := by
  simp [Q]
  ring

/-- Q ≥ 0 -/
lemma Q_nonneg (u v : ℤ) : 0 ≤ Q u v := by
  have h := Q_four_sq u v
  have h4 : (0 : ℤ) < 4 := by norm_num
  nlinarith [sq_nonneg (2 * u + v), sq_nonneg v]

/-- Q мультипликативна по умножению координат -/
lemma Q_mul (u v u' v' : ℤ) :
    Q (u * u' - 6 * v * v') (u * v' + v * u' + v * v') = Q u v * Q u' v' := by
  simp [Q]
  ring

/-- 1 ∉ P2 (первая координата 1 нечётна) -/
lemma one_not_mem_P2 : (1 : 𝓞 K23) ∉ P2 := by
  intro h
  rcases (mem_P2_iff.mp h) with ⟨u, v, hu, hx⟩
  have h1 : (1 : K23) = algebraMap ℚ K23 (1 : ℚ) + algebraMap ℚ K23 (0 : ℚ) * omega23 := by
    simp
  have hEqL : algebraMap ℚ K23 (u : ℚ) + algebraMap ℚ K23 (v : ℚ) * omega23 =
      algebraMap ℚ K23 (1 : ℚ) + algebraMap ℚ K23 (0 : ℚ) * omega23 :=
    hx.symm.trans h1
  rcases (alg_lin_eq_iff.mp hEqL) with ⟨hu1q, _⟩
  have hu1 : u = 1 := by exact_mod_cast hu1q
  rcases hu with ⟨k, hk⟩
  omega

/-- 2 ∈ P2 -/
lemma two_mem_P2 : (2 : 𝓞 K23) ∈ P2 := by
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨1, 0, by simp⟩

/-- ω ∈ P2 -/
lemma omega_mem_P2 : omega23_int ∈ P2 := by
  refine (Ideal.mem_span_pair.mpr ?_)
  exact ⟨0, 1, by simp⟩

/-- (2) ⊆ P2·P̄2: 2 = (2-2ω) + 2ω -/
lemma two_mem_mul : (2 : 𝓞 K23) ∈ P2 * Pbar2 := by
  have h1 : (2 : 𝓞 K23) * ((1 : 𝓞 K23) - omega23_int) ∈ P2 * Pbar2 :=
    Ideal.mul_mem_mul two_mem_P2 (by
      refine (Ideal.mem_span_pair.mpr ?_)
      exact ⟨0, 1, by simp⟩)
  have h2 : omega23_int * (2 : 𝓞 K23) ∈ P2 * Pbar2 :=
    Ideal.mul_mem_mul omega_mem_P2 (by
      refine (Ideal.mem_span_pair.mpr ?_)
      exact ⟨1, 0, by simp⟩)
  -- (2-2ω) + 2ω = 2
  have hsum : (2 : 𝓞 K23) * ((1 : 𝓞 K23) - omega23_int) +
      omega23_int * (2 : 𝓞 K23) = (2 : 𝓞 K23) := by
    ring
  rw [← hsum]
  exact Ideal.add_mem _ h1 h2

/-- (2) = P2·P̄2 (включение ⊇) -/
lemma span_two_le_mul : Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) ≤ P2 * Pbar2 := by
  rw [Ideal.span_le]
  intro x hx
  have hx2 : x = (2 : 𝓞 K23) := by simpa using hx
  rw [hx2]
  exact two_mem_mul

/-- ω·(1-ω) = 6 в 𝓞 -/
lemma omega_mul_one_sub_omega : omega23_int * ((1 : 𝓞 K23) - omega23_int) = (6 : 𝓞 K23) := by
  apply Subtype.ext
  change omega23 * (1 - omega23) = (6 : K23)
  exact omega23_mul_conj

/-- произведение генераторов P2·P̄2 ⊆ (2) -/
lemma mul_le_span_two : P2 * Pbar2 ≤ Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rcases (Ideal.mem_span_pair.mp hx) with ⟨a, b, hxy⟩
  rcases (Ideal.mem_span_pair.mp hy) with ⟨c, d, hyz⟩
  -- x = a·2 + b·ω: xy = (a·2)·y + (b·ω)·y
  have h1 : (a * (2 : 𝓞 K23)) * y ∈ Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨a * y, by ring⟩
  have hωy : omega23_int * y ∈ Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) := by
    rw [← hyz]
    rw [mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [Ideal.mem_span_singleton]
      refine ⟨c * omega23_int, ?_⟩
      ring
    · have hωd : omega23_int * (d * ((1 : 𝓞 K23) - omega23_int)) =
          d * (6 : 𝓞 K23) := by
        calc
          omega23_int * (d * ((1 : 𝓞 K23) - omega23_int))
              = d * (omega23_int * ((1 : 𝓞 K23) - omega23_int)) := by ring
          _ = d * (6 : 𝓞 K23) := by rw [omega_mul_one_sub_omega]
      rw [hωd]
      rw [Ideal.mem_span_singleton]
      refine ⟨3 * d, ?_⟩
      ring
  have h2 : (b * omega23_int) * y ∈ Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) := by
    rw [mul_assoc]
    rcases (Ideal.mem_span_singleton.mp hωy) with ⟨t, ht⟩
    rw [ht]
    rw [Ideal.mem_span_singleton]
    exact ⟨b * t, by ring⟩
  have hxy' : x * y = (a * (2 : 𝓞 K23)) * y + (b * omega23_int) * y := by
    rw [← hxy]
    ring
  rw [hxy']
  exact Ideal.add_mem _ h1 h2

/-- (2) = P2·P̄2 -/
lemma span_two_eq_mul : Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) = P2 * Pbar2 :=
  le_antisymm span_two_le_mul mul_le_span_two

/-- ω ∉ (2): 2 не делит ω (нормированное доказательство: 4·Q=6 невозможно) -/
lemma not_two_dvd_omega : ¬ (2 : 𝓞 K23) ∣ omega23_int := by
  intro h
  rcases h with ⟨y, hy⟩
  rcases integral_basis23_internal y with ⟨u, v, hyv⟩
  -- σ-нормы: N(ω) = N(2)·N(y): ω·σω = 6, (2·y)·σ(2·y) = 4·(y·σy)
  have hval : omega23 = ((2 : 𝓞 K23) : K23) * (y : K23) := by
    exact congrArg (fun t : 𝓞 K23 => (t : K23)) hy
  have hleft : omega23 * sigma23 omega23 = algebraMap ℚ K23 (6 : ℚ) := by
    rw [sigma23_omega]
    exact omega23_mul_conj
  have htwo2 : ((2 : 𝓞 K23) : K23) * sigma23 (((2 : 𝓞 K23) : K23)) =
      algebraMap ℚ K23 (4 : ℚ) := by
    rw [show ((2 : 𝓞 K23) : K23) = ((int_elem 2 : 𝓞 K23) : K23) by
      simpa using congrArg (fun t : 𝓞 K23 => (t : K23)) (int_elem_eq_intCast 2).symm]
    rw [coe_int_elem]
    rw [sigma23_algebraMap]
    rw [← map_mul]
    congr 1
    norm_num
  have hyy : (y : K23) * sigma23 (y : K23) = algebraMap ℚ K23 ((Q u v : ℤ) : ℚ) := by
    have hyvK : (y : K23) = ((int_elem u + int_elem v * omega23_int : 𝓞 K23) : K23) := by
      simpa using congrArg (fun t : 𝓞 K23 => (t : K23)) hyv
    rw [hyvK]
    exact sigma_coord_form u v
  have hright : ((2 : 𝓞 K23) : K23) * (y : K23) * sigma23 (((2 : 𝓞 K23) : K23) * (y : K23)) =
      algebraMap ℚ K23 ((4 * Q u v : ℤ) : ℚ) := by
    calc
      ((2 : 𝓞 K23) : K23) * (y : K23) * sigma23 (((2 : 𝓞 K23) : K23) * (y : K23))
          = ((2 : 𝓞 K23) : K23) * (y : K23) *
              (sigma23 ((2 : 𝓞 K23) : K23) * sigma23 (y : K23)) := by
              rw [map_mul]
      _ = (((2 : 𝓞 K23) : K23) * sigma23 ((2 : 𝓞 K23) : K23)) *
          ((y : K23) * sigma23 (y : K23)) := by ring
      _ = algebraMap ℚ K23 ((4 * Q u v : ℤ) : ℚ) := by
              rw [htwo2, hyy]
              rw [← map_mul]
              congr 1
              norm_num
  -- собираем: 6 = 4·Q u v
  have hEq : algebraMap ℚ K23 ((4 * Q u v : ℤ) : ℚ) = algebraMap ℚ K23 (6 : ℚ) := by
    calc
      algebraMap ℚ K23 ((4 * Q u v : ℤ) : ℚ)
          = ((2 : 𝓞 K23) : K23) * (y : K23) * sigma23 (((2 : 𝓞 K23) : K23) * (y : K23)) := hright.symm
      _ = omega23 * sigma23 omega23 := by
              rw [hval]
      _ = algebraMap ℚ K23 (6 : ℚ) := hleft
  have h46 : (4 * Q u v : ℤ) = 6 := by
    exact_mod_cast hEq
  omega
/-- x = алг-форма u+vω (u v целые) → x = int_elem-форма -/
lemma int_elem_repr_of_alg (x : 𝓞 K23) {u v : ℤ}
    (h : (x : K23) = algebraMap ℚ K23 (u : ℚ) + algebraMap ℚ K23 (v : ℚ) * omega23) :
    x = int_elem u + int_elem v * omega23_int := by
  apply Subtype.ext
  change (x : K23) = ((int_elem u + int_elem v * omega23_int : 𝓞 K23) : K23)
  rw [h]
  simp [coe_int_elem]

/-- σ-норма мультипликативна: (xy)·σ(xy) = (x·σx)·(y·σy) -/
lemma sigma_mul_prod (x y : K23) :
    (x * y) * sigma23 (x * y) = (x * sigma23 x) * (y * sigma23 y) := by
  rw [map_mul]
  ring

/-- N(2) = 4 -/
lemma sigma_two : ((2 : 𝓞 K23) : K23) * sigma23 (((2 : 𝓞 K23) : K23)) =
    algebraMap ℚ K23 (4 : ℚ) := by
  rw [show ((2 : 𝓞 K23) : K23) = ((int_elem 2 : 𝓞 K23) : K23) by
    simpa using congrArg (fun t : 𝓞 K23 => (t : K23)) (int_elem_eq_intCast 2).symm]
  rw [coe_int_elem]
  rw [sigma23_algebraMap]
  rw [← map_mul]
  congr 1
  norm_num

/-- x = int_elem u + int_elem v·ω: x·σx = алг(Q u v) -/
lemma sigma_coord (x : 𝓞 K23) {u v : ℤ}
    (hx : x = int_elem u + int_elem v * omega23_int) :
    (x : K23) * sigma23 (x : K23) = algebraMap ℚ K23 ((Q u v : ℤ) : ℚ) := by
  rw [hx]
  exact sigma_coord_form u v

/-- 1 ≤ v² при v ≠ 0 (ℤ) -/
lemma zsq_ge_one_of_ne_zero (v : ℤ) (hv : v ≠ 0) : 1 ≤ v ^ 2 := by
  have hpos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  exact (by simpa using (Int.add_one_le_iff (a := 0) (b := v ^ 2)).mpr hpos)

/-- Q(u,v) чётна при чётном u -/
lemma Q_even_of_even_u {u v k : ℤ} (hu : u = 2 * k) : ∃ t : ℤ, Q u v = 2 * t := by
  refine ⟨2 * k ^ 2 + k * v + 3 * v ^ 2, ?_⟩
  rw [hu]
  simp [Q]
  ring

/-- P2 = (2, ω) не главный -/
lemma P2_not_principal : ¬ Submodule.IsPrincipal (P2 : Ideal (𝓞 K23)) := by
  rintro ⟨a, ha⟩
  have haP2 : a ∈ P2 := by
    rw [ha]
    exact Ideal.mem_span_singleton_self a
  rcases (mem_P2_iff.mp haP2) with ⟨u, v, hu, haform⟩
  rcases hu with ⟨k, hk⟩
  have haIE : a = int_elem u + int_elem v * omega23_int := int_elem_repr_of_alg a haform
  have h2a : (2 : 𝓞 K23) ∈ Ideal.span ({a} : Set (𝓞 K23)) := by
    simpa [ha] using two_mem_P2
  have hωa : omega23_int ∈ Ideal.span ({a} : Set (𝓞 K23)) := by
    simpa [ha] using omega_mem_P2
  rcases (Ideal.mem_span_singleton'.mp h2a) with ⟨r, hr2⟩
  rcases (Ideal.mem_span_singleton'.mp hωa) with ⟨s, hsω⟩
  rcases integral_basis23_internal r with ⟨u1, v1, hr⟩
  rcases integral_basis23_internal s with ⟨u2, v2, hs⟩
  have hσa : (a : K23) * sigma23 (a : K23) = algebraMap ℚ K23 ((Q u v : ℤ) : ℚ) := sigma_coord a haIE
  have hσr : (r : K23) * sigma23 (r : K23) = algebraMap ℚ K23 ((Q u1 v1 : ℤ) : ℚ) := sigma_coord r hr
  have hσs : (s : K23) * sigma23 (s : K23) = algebraMap ℚ K23 ((Q u2 v2 : ℤ) : ℚ) := sigma_coord s hs
  -- 4 = Q(u1,v1)·Q(u,v)
  have hQA : Q u1 v1 * Q u v = (4 : ℤ) := by
    apply (by
      have hEq : algebraMap ℚ K23 (((Q u1 v1 * Q u v : ℤ) : ℚ)) = algebraMap ℚ K23 (4 : ℚ) := by
        calc
          algebraMap ℚ K23 (((Q u1 v1 * Q u v : ℤ) : ℚ))
              = (r : K23) * sigma23 (r : K23) * ((a : K23) * sigma23 (a : K23)) := by
                  rw [hσr, hσa]
                  rw [← map_mul]
                  congr 1
                  rw [← Int.cast_mul]
          _ = ((r : K23) * (a : K23)) * sigma23 ((r : K23) * (a : K23)) := by
                  rw [sigma_mul_prod]
          _ = ((2 : 𝓞 K23) : K23) * sigma23 (((2 : 𝓞 K23) : K23)) := by
                  have hv : (r : K23) * (a : K23) = ((2 : 𝓞 K23) : K23) := by
                    exact congrArg (fun t : 𝓞 K23 => (t : K23)) hr2
                  rw [hv]
          _ = algebraMap ℚ K23 (4 : ℚ) := sigma_two
      exact_mod_cast hEq)
  -- 6 = Q(u2,v2)·Q(u,v)
  have hQB : Q u2 v2 * Q u v = (6 : ℤ) := by
    apply (by
      have hEq : algebraMap ℚ K23 (((Q u2 v2 * Q u v : ℤ) : ℚ)) = algebraMap ℚ K23 (6 : ℚ) := by
        calc
          algebraMap ℚ K23 (((Q u2 v2 * Q u v : ℤ) : ℚ))
              = (s : K23) * sigma23 (s : K23) * ((a : K23) * sigma23 (a : K23)) := by
                  rw [hσs, hσa]
                  rw [← map_mul]
                  congr 1
                  rw [← Int.cast_mul]
          _ = ((s : K23) * (a : K23)) * sigma23 ((s : K23) * (a : K23)) := by
                  rw [sigma_mul_prod]
          _ = omega23 * sigma23 omega23 := by
                  have hv : (s : K23) * (a : K23) = omega23 := by
                    exact congrArg (fun t : 𝓞 K23 => (t : K23)) hsω
                  rw [hv]
          _ = algebraMap ℚ K23 (6 : ℚ) := by
                  rw [sigma23_omega]
                  exact omega23_mul_conj
      exact_mod_cast hEq)
  -- Q|4, Q|6, Q>0 → Q ∈ {1,2}, оба невозможны
  have hQge : 0 ≤ Q u v := Q_nonneg u v
  have hQne : Q u v ≠ 0 := by
    intro hz
    rw [hz] at hQA
    norm_num at hQA
  have hQd4 : Q u v ∣ 4 := by
    refine ⟨Q u1 v1, ?_⟩
    rw [mul_comm, hQA]
  have hQd6 : Q u v ∣ 6 := by
    refine ⟨Q u2 v2, ?_⟩
    rw [mul_comm, hQB]
  rcases hQd4 with ⟨m, hm⟩
  rcases hQd6 with ⟨n, hn⟩
  have hQd2 : Q u v ∣ 2 := by
    refine ⟨n - m, ?_⟩
    have hsub : Q u v * (n - m) = (2 : ℤ) := by
      calc
        Q u v * (n - m) = Q u v * n - Q u v * m := by ring
        _ = 2 := by
          have hn' : Q u v * n = 6 := hn.symm
          have hm' : Q u v * m = 4 := hm.symm
          rw [hn', hm']
          norm_num
    exact hsub.symm
  rcases hQd2 with ⟨t, ht⟩
  have hQpos : 0 < Q u v := lt_of_le_of_ne hQge (Ne.symm hQne)
  have htpos : 0 < t := by
    by_contra hnot
    have htle : t ≤ 0 := le_of_not_gt hnot
    nlinarith
  have htge : 1 ≤ t := by
    exact (by simpa using (Int.add_one_le_iff (a := 0) (b := t)).mpr htpos)
  have hQle2 : Q u v ≤ 2 := by
    nlinarith
  have hQcases : Q u v = 1 ∨ Q u v = 2 := by
    have hQge1 : 1 ≤ Q u v := by
      exact (by simpa using (Int.add_one_le_iff (a := 0) (b := Q u v)).mpr hQpos)
    omega
  rcases hQcases with hQ1 | hQ2
  · -- Q = 1: противоречие с чётностью
    rcases (Q_even_of_even_u (u := u) (v := v) (k := k) hk) with ⟨t2, hpar⟩
    rw [hQ1] at hpar
    have hdvd : (2 : ℤ) ∣ (1 : ℤ) := by
      refine ⟨t2, ?_⟩
      exact hpar
    norm_num at hdvd
  · -- Q = 2: (2u+v)² + 23v² = 8
    have h8 : (2 * u + v) ^ 2 + 23 * v ^ 2 = 8 := by
      have hf := Q_four_sq u v
      rw [hQ2] at hf
      norm_num at hf
      exact hf.symm
    by_cases hv : v = 0
    · -- v = 0: Q = u² = (2k)² = 2: 2k² = 1
      subst v
      have hk2 : 2 * k ^ 2 = 1 := by
        have hQ2' : Q u 0 = 2 := hQ2
        rw [hk] at hQ2'
        simp [Q] at hQ2'
        nlinarith
      have hdvd : (2 : ℤ) ∣ (1 : ℤ) := by
        refine ⟨k ^ 2, ?_⟩
        simpa [mul_comm] using hk2.symm
      norm_num at hdvd
    · -- v ≠ 0: 23v² ≥ 23 > 8
      have hvge : 1 ≤ v ^ 2 := zsq_ge_one_of_ne_zero v hv
      nlinarith [h8, sq_nonneg (2 * u + v), hvge]

/-- P2 ≠ ⊥ -/
lemma P2_ne_bot : P2 ≠ ⊥ := by
  intro hbot
  have h2 : (2 : 𝓞 K23) ∈ (⊥ : Ideal (𝓞 K23)) := by
    rw [← hbot]
    exact two_mem_P2
  simp at h2

/-- P2 ≠ ⊤ -/
lemma P2_ne_top : P2 ≠ ⊤ := by
  intro htop
  have h1 : (1 : 𝓞 K23) ∈ P2 := by
    rw [htop]
    simp
  exact one_not_mem_P2 h1

/-- 1 - ω ∉ P2 (первая координата 1) -/
lemma one_sub_omega_not_mem_P2 : (1 : 𝓞 K23) - omega23_int ∉ P2 := by
  intro h
  rcases (mem_P2_iff.mp h) with ⟨u, v, hu, hx⟩
  have h1 : ((1 : 𝓞 K23) - omega23_int : K23) =
      algebraMap ℚ K23 (1 : ℚ) + algebraMap ℚ K23 (-1 : ℚ) * omega23 := by
    change (1 : K23) - omega23 = algebraMap ℚ K23 (1 : ℚ) + algebraMap ℚ K23 (-1 : ℚ) * omega23
    rw [map_one, map_neg, map_one]
    ring
  have hEqL : algebraMap ℚ K23 (u : ℚ) + algebraMap ℚ K23 (v : ℚ) * omega23 =
      algebraMap ℚ K23 (1 : ℚ) + algebraMap ℚ K23 (-1 : ℚ) * omega23 :=
    hx.symm.trans h1
  rcases (alg_lin_eq_iff.mp hEqL) with ⟨hu1q, _⟩
  have hu1 : u = 1 := by exact_mod_cast hu1q
  rcases hu with ⟨k, hk⟩
  omega
/-- P2 ≠ P̄2 -/
lemma P2_ne_Pbar2 : P2 ≠ Pbar2 := by
  intro h
  have hgen : (1 : 𝓞 K23) - omega23_int ∈ Pbar2 := by
    refine (Ideal.mem_span_pair.mpr ?_)
    exact ⟨0, 1, by simp⟩
  have hmem : (1 : 𝓞 K23) - omega23_int ∈ P2 := by
    rw [← h] at hgen
    exact hgen
  exact one_sub_omega_not_mem_P2 hmem

-- ВЛИТО из kd23_tmp.lean (Kummer-Dedekind часть, субагент 1788860966_a893a8)
-- =====================================================================
-- =====================================================================
-- ШАГ KD-1: minpoly ℤ (omega23_int) = pZ23 = X² - X + 6
-- =====================================================================

/-- целая версия минимального многочлена omega23 -/
abbrev pZ23 : ℤ[X] := X ^ 2 - X + (6 : ℤ[X])

lemma pZ23_natDegree : pZ23.natDegree = 2 := by
  unfold pZ23
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + (6 : ℤ[X])).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (6 : ℤ[X]))]
    · simp [Polynomial.natDegree_neg]
    · simp
  rw [show X ^ 2 - X + (6 : ℤ[X]) = X ^ 2 + (-X + (6 : ℤ[X])) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + (6 : ℤ[X]))]
  · exact hdegX2
  · omega

lemma pZ23_monic : pZ23.Monic := by
  unfold Monic leadingCoeff
  rw [pZ23_natDegree]
  norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]

/-- aeval θ pZ23 = 0 в кольце целых -/
lemma aeval_theta_pZ23 : Polynomial.aeval (omega23_int : 𝓞 K23) pZ23 = 0 := by
  have hsub : (omega23_int : 𝓞 K23) ^ 2 - omega23_int + (6 : 𝓞 K23) = 0 := by
    apply Subtype.ext
    norm_cast
    exact omega23_sq_sub
  simpa [pZ23, Polynomial.aeval_def] using hsub

/-- θ = omega23_int цел над ℤ -/
lemma isIntegral_theta23 : IsIntegral ℤ (omega23_int : 𝓞 K23) := by
  exact ⟨pZ23, pZ23_monic, aeval_theta_pZ23⟩

/-- minpoly ℚ ω = f23 -/
lemma minpolyQ_omega23 : minpoly ℚ (omega23 : K23) = f23 := by
  exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (B := K23) (x := omega23) (p := f23)
    f23_irreducible aeval_omega23_f23 f23_monic).symm

/-- minpoly ℤ omega23_int = pZ23 -/
lemma minpolyZ_omega23 : minpoly ℤ (omega23_int : 𝓞 K23) = pZ23 := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K23) ℚ K23
    (s := omega23_int) isIntegral_theta23
  have hmap : (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) = f23 := by
    simpa [minpolyQ_omega23] using hfl.symm
  have hpZmap : pZ23.map (algebraMap ℤ ℚ) = f23 := by
    simp [pZ23, f23]
  have hmapeq : (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) =
      pZ23.map (algebraMap ℤ ℚ) := by
    calc
      (minpoly ℤ (omega23_int : 𝓞 K23)).map (algebraMap ℤ ℚ) = f23 := hmap
      _ = pZ23.map (algebraMap ℤ ℚ) := hpZmap.symm
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

-- =====================================================================
-- ШАГ KD-2: exponent(ω) = 1 (𝓞 K23 = ℤ[ω]), 2 ∤ exponent, 3 ∤ exponent
-- =====================================================================

/-- ℤ[omega23_int] = ⊤ -/
lemma adjoinZ_top_theta23 : Algebra.adjoin ℤ ({omega23_int} : Set (𝓞 K23)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis23_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K23) := Algebra.adjoin ℤ ({omega23_int} : Set (𝓞 K23))
  have hSt : omega23_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega23_int)
  have hScalar (k : ℤ) : (k : 𝓞 K23) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent ω = 1 -/
lemma exponent_omega23_one : RingOfIntegers.exponent (omega23_int : 𝓞 K23) = 1 := by
  exact (RingOfIntegers.exponent_eq_one_iff (θ := omega23_int)).mpr adjoinZ_top_theta23

/-- 2 не делит exponent ω -/
lemma hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

/-- 3 не делит exponent ω -/
lemma hp3 : ¬ (3 : ℕ) ∣ RingOfIntegers.exponent (omega23_int : 𝓞 K23) := by
  rw [exponent_omega23_one]
  norm_num

-- =====================================================================
-- ШАГ KD-3: факторизация pZ23 mod 2 = X·(X+1) в (ZMod 2)[X]
-- =====================================================================

/-- первый линейный фактор mod 2 -/
abbrev q2a : (ZMod 2)[X] := X

/-- второй линейный фактор mod 2 -/
abbrev q2b : (ZMod 2)[X] := X + 1

lemma q2a_natDegree : q2a.natDegree = 1 := by
  rw [q2a]
  exact Polynomial.natDegree_X

lemma q2b_natDegree : q2b.natDegree = 1 := by
  rw [q2b]
  exact Polynomial.natDegree_X_add_C (1 : ZMod 2)

lemma q2a_monic : q2a.Monic := by
  rw [q2a]
  exact Polynomial.monic_X

lemma q2b_monic : q2b.Monic := by
  rw [q2b]
  exact Polynomial.monic_X_add_C (1 : ZMod 2)

lemma q2a_ne_zero : q2a ≠ 0 := q2a_monic.ne_zero

lemma q2b_ne_zero : q2b ≠ 0 := q2b_monic.ne_zero

lemma q2a_irreducible : Irreducible (q2a : (ZMod 2)[X]) := by
  rw [q2a]
  exact Polynomial.irreducible_X

/-- X + 1 = X - C (-1) — линейный множитель mod 2 -/
lemma q2b_eq_sub : (q2b : (ZMod 2)[X]) = X - C (-1 : ZMod 2) := by
  rw [q2b]
  rw [sub_eq_add_neg]
  congr 1
  rw [Polynomial.C_neg, neg_neg]
  rw [Polynomial.C_1]

lemma q2b_irreducible : Irreducible (q2b : (ZMod 2)[X]) := by
  rw [q2b_eq_sub]
  exact Polynomial.irreducible_X_sub_C (-1 : ZMod 2)

lemma rhs2_coeff0 : (X ^ 2 + X : (ZMod 2)[X]).coeff 0 = 0 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_coeff1 : (X ^ 2 + X : (ZMod 2)[X]).coeff 1 = 1 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_coeff2 : (X ^ 2 + X : (ZMod 2)[X]).coeff 2 = 1 := by
  rw [Polynomial.coeff_add, coeff_X_pow, coeff_X]
  simp

lemma rhs2_natDegree : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 2)))
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := X)]
  · exact hdegX2
  · rw [Polynomial.natDegree_X]
    norm_num

/-- pZ23 mod 2 = X·(X+1) -/
lemma pZ23_mod2 : map (Int.castRingHom (ZMod 2)) pZ23 = q2a * q2b := by
  have hmul : q2a * q2b = X ^ 2 + X := by
    rw [q2a, q2b]
    ring
  rw [hmul]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [rhs2_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [rhs2_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn2 : n = 2
  · subst n
    rw [rhs2_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : (X ^ 2 + X : (ZMod 2)[X]).coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rhs2_natDegree]; omega)
    simp [hz1, hz2]

/-- q2a ∈ monicFactorsMod ω 2 -/
lemma q2a_mem_monicFactors : q2a ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
  change q2a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q2a_ne_zero q2b_ne_zero)]
  exact ⟨q2a_irreducible, q2a_monic, ⟨q2b, rfl⟩⟩

/-- q2b ∈ monicFactorsMod ω 2 -/
lemma q2b_mem_monicFactors : q2b ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
  change q2b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 2)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod2]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q2a_ne_zero q2b_ne_zero)]
  exact ⟨q2b_irreducible, q2b_monic, ⟨q2a, by rw [mul_comm]⟩⟩

-- =====================================================================
-- ШАГ KD-4: факторизация pZ23 mod 3 = X·(X-1) в (ZMod 3)[X]
-- =====================================================================

/-- первый линейный фактор mod 3 -/
abbrev q3a : (ZMod 3)[X] := X

/-- второй линейный фактор mod 3 -/
abbrev q3b : (ZMod 3)[X] := X - 1

lemma q3a_natDegree : q3a.natDegree = 1 := by
  rw [q3a]
  exact Polynomial.natDegree_X

lemma q3b_natDegree : q3b.natDegree = 1 := by
  rw [q3b]
  exact Polynomial.natDegree_X_sub_C (1 : ZMod 3)

lemma q3a_monic : q3a.Monic := by
  rw [q3a]
  exact Polynomial.monic_X

lemma q3b_monic : q3b.Monic := by
  rw [q3b]
  exact Polynomial.monic_X_sub_C (1 : ZMod 3)

lemma q3a_ne_zero : q3a ≠ 0 := q3a_monic.ne_zero

lemma q3b_ne_zero : q3b ≠ 0 := q3b_monic.ne_zero

lemma q3a_irreducible : Irreducible (q3a : (ZMod 3)[X]) := by
  rw [q3a]
  exact Polynomial.irreducible_X

lemma q3b_irreducible : Irreducible (q3b : (ZMod 3)[X]) := by
  rw [q3b]
  exact Polynomial.irreducible_X_sub_C (1 : ZMod 3)

lemma rhs3_coeff0 : (X ^ 2 - X : (ZMod 3)[X]).coeff 0 = 0 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff1 : (X ^ 2 - X : (ZMod 3)[X]).coeff 1 = -1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_coeff2 : (X ^ 2 - X : (ZMod 3)[X]).coeff 2 = 1 := by
  rw [Polynomial.coeff_sub, coeff_X_pow, coeff_X]
  simp

lemma rhs3_natDegree : (X ^ 2 - X : (ZMod 3)[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : (ZMod 3)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod 3)))
  rw [show X ^ 2 - X = X ^ 2 + (-X : (ZMod 3)[X]) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X : (ZMod 3)[X]))]
  · exact hdegX2
  · rw [hdegX2, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    norm_num

/-- pZ23 mod 3 = X·(X-1) -/
lemma pZ23_mod3 : map (Int.castRingHom (ZMod 3)) pZ23 = q3a * q3b := by
  have hmul : q3a * q3b = X ^ 2 - X := by
    rw [q3a, q3b]
    ring
  rw [hmul]
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map]
  by_cases hn0 : n = 0
  · subst n
    rw [rhs3_coeff0]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
    decide
  by_cases hn1 : n = 1
  · subst n
    rw [rhs3_coeff1]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  by_cases hn2 : n = 2
  · subst n
    rw [rhs3_coeff2]
    norm_num [pZ23, coeff_X_pow, coeff_X, coeff_C]
  · have hn : 3 ≤ n := by omega
    have hz1 : pZ23.coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [pZ23_natDegree]; omega)
    have hz2 : (X ^ 2 - X : (ZMod 3)[X]).coeff n = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [rhs3_natDegree]; omega)
    simp [hz1, hz2]

/-- q3a ∈ monicFactorsMod ω 3 -/
lemma q3a_mem_monicFactors : q3a ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
  change q3a ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3a_irreducible, q3a_monic, ⟨q3b, rfl⟩⟩

/-- q3b ∈ monicFactorsMod ω 3 -/
lemma q3b_mem_monicFactors : q3b ∈ RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 3 := by
  change q3b ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 3)) (minpoly ℤ (omega23_int : 𝓞 K23)))).toFinset
  rw [minpolyZ_omega23]
  rw [pZ23_mod3]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (mul_ne_zero q3a_ne_zero q3b_ne_zero)]
  exact ⟨q3b_irreducible, q3b_monic, ⟨q3a, by rw [mul_comm]⟩⟩

-- =====================================================================
-- ШАГ KD-5: простые идеалы над (2): P2KD (фактор X) и Pbar2KD (X+1)
-- =====================================================================

/-- простой идеал над (2), отвечающий фактору X (Kummer-Dedekind) -/
def P2KD : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 2) hp2).symm
    ⟨q2a, q2a_mem_monicFactors⟩

/-- простой идеал над (2), отвечающий фактору X+1 (Kummer-Dedekind) -/
def Pbar2KD : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 2) hp2).symm
    ⟨q2b, q2b_mem_monicFactors⟩

lemma P2KD_isPrime : ((P2KD : Ideal (𝓞 K23)).IsPrime) := P2KD.2.1

lemma Pbar2KD_isPrime : ((Pbar2KD : Ideal (𝓞 K23)).IsPrime) := Pbar2KD.2.1

lemma P2KD_inertia : ((P2KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := q2a) q2a_mem_monicFactors
  rw [q2a_natDegree] at h'
  simpa [P2KD] using h'

lemma Pbar2KD_inertia : ((Pbar2KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := q2b) q2b_mem_monicFactors
  rw [q2b_natDegree] at h'
  simpa [Pbar2KD] using h'

lemma P2KD_norm : Ideal.absNorm ((P2KD : Ideal (𝓞 K23))) = 2 := by
  rw [← Ideal.pow_inertiaDeg (p := 2) (P := (P2KD : Ideal (𝓞 K23)))]
  rw [P2KD_inertia]
  norm_num

lemma Pbar2KD_norm : Ideal.absNorm ((Pbar2KD : Ideal (𝓞 K23))) = 2 := by
  rw [← Ideal.pow_inertiaDeg (p := 2) (P := (Pbar2KD : Ideal (𝓞 K23)))]
  rw [Pbar2KD_inertia]
  norm_num

-- =====================================================================
-- ШАГ KD-6: простые идеалы над (3): Q3KD (фактор X) и Q3bKD (X-1)
-- =====================================================================

/-- простой идеал над (3), отвечающий фактору X -/
def Q3KD : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 3) hp3).symm
    ⟨q3a, q3a_mem_monicFactors⟩

/-- простой идеал над (3), отвечающий фактору X-1 -/
def Q3bKD : (Ideal.span {(3 : ℤ)}).primesOver (𝓞 K23) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23) (θ := omega23_int) (p := 3) hp3).symm
    ⟨q3b, q3b_mem_monicFactors⟩

lemma Q3KD_isPrime : ((Q3KD : Ideal (𝓞 K23)).IsPrime) := Q3KD.2.1

lemma Q3bKD_isPrime : ((Q3bKD : Ideal (𝓞 K23)).IsPrime) := Q3bKD.2.1

lemma Q3KD_inertia : ((Q3KD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := q3a) q3a_mem_monicFactors
  rw [q3a_natDegree] at h'
  simpa [Q3KD] using h'

lemma Q3bKD_inertia : ((Q3bKD : Ideal (𝓞 K23)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K23) (θ := omega23_int) (p := 3) hp3 (Q := q3b) q3b_mem_monicFactors
  rw [q3b_natDegree] at h'
  simpa [Q3bKD] using h'

lemma Q3KD_norm : Ideal.absNorm ((Q3KD : Ideal (𝓞 K23))) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (Q3KD : Ideal (𝓞 K23)))]
  rw [Q3KD_inertia]
  norm_num

lemma Q3bKD_norm : Ideal.absNorm ((Q3bKD : Ideal (𝓞 K23))) = 3 := by
  rw [← Ideal.pow_inertiaDeg (p := 3) (P := (Q3bKD : Ideal (𝓞 K23)))]
  rw [Q3bKD_inertia]
  norm_num

-- =====================================================================
-- ШАГ KD-7: равенства с «ручными» идеалами P2, Pbar2 из witness_p23
-- =====================================================================

/-- KD-идеал над (2) для фактора X равен span {(2 : 𝓞 K23), omega23_int} = P2 -/
lemma P2KD_eq_P2 : (P2KD : Ideal (𝓞 K23)) = P2 := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 2)) (X : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
    simpa [q2a, Polynomial.map_X] using q2a_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := (X : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X : ℤ[X]) = omega23_int := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm ⟨q2a, q2a_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) (X : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q2a, Polynomial.map_X]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 2) hp2).symm ⟨q2a, q2a_mem_monicFactors⟩ : Ideal (𝓞 K23)) = P2
  rw [hpair, hspan, haeval]
  rfl

/-- равенство span {(2), ω + 1} = Pbar2 -/
lemma span_two_omega_add_one_eq_Pbar2 :
    Ideal.span ({(2 : 𝓞 K23), omega23_int + 1} : Set (𝓞 K23)) = Pbar2 := by
  unfold Pbar2
  ext x
  constructor
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r + s, -s, ?_⟩
    rw [← hrx]
    ring
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨r, s, hrx⟩
    refine Ideal.mem_span_pair.mpr ⟨r + s, -s, ?_⟩
    rw [← hrx]
    ring

/-- KD-идеал над (2) для фактора X+1 равен span {(2), 1 - ω} = Pbar2 -/
lemma Pbar2KD_eq_Pbar2 : (Pbar2KD : Ideal (𝓞 K23)) = Pbar2 := by
  have hmem : (Polynomial.map (Int.castRingHom (ZMod 2)) (X + 1 : ℤ[X])) ∈
      RingOfIntegers.monicFactorsMod (omega23_int : 𝓞 K23) 2 := by
    simpa [q2b, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] using q2b_mem_monicFactors
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    (K := K23) (θ := omega23_int) (p := 2) hp2 (Q := (X + 1 : ℤ[X])) hmem
  have haeval : Polynomial.aeval (omega23_int : 𝓞 K23) (X + 1 : ℤ[X]) = omega23_int + 1 := by
    rw [Polynomial.aeval_def]
    simp
  have hpair : (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm ⟨q2b, q2b_mem_monicFactors⟩ =
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
        (θ := omega23_int) (p := 2) hp2).symm
        ⟨Polynomial.map (Int.castRingHom (ZMod 2)) (X + 1 : ℤ[X]), hmem⟩ := by
    congr 1
    apply Subtype.ext
    simp [q2b, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K23)
      (θ := omega23_int) (p := 2) hp2).symm ⟨q2b, q2b_mem_monicFactors⟩ : Ideal (𝓞 K23)) = Pbar2
  rw [hpair, hspan, haeval]
  exact span_two_omega_add_one_eq_Pbar2

-- =====================================================================
-- ШАГ KD-8: перенос фактов на «ручные» идеалы P2, Pbar2
-- =====================================================================

/-- P2 = (2, ω) прост -/
lemma P2_isPrime : (P2 : Ideal (𝓞 K23)).IsPrime := by
  rw [← P2KD_eq_P2]
  exact P2KD.2.1

/-- P̄2 = (2, 1 - ω) прост -/
lemma Pbar2_isPrime : (Pbar2 : Ideal (𝓞 K23)).IsPrime := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD.2.1

/-- P2 лежит над (2) -/
lemma P2_liesOver_two : (P2 : Ideal (𝓞 K23)).LiesOver (Ideal.span {(2 : ℤ)}) := by
  rw [← P2KD_eq_P2]
  exact P2KD.2.2

/-- P̄2 лежит над (2) -/
lemma Pbar2_liesOver_two : (Pbar2 : Ideal (𝓞 K23)).LiesOver (Ideal.span {(2 : ℤ)}) := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD.2.2

/-- absNorm P2 = 2 -/
lemma P2_absNorm_two : Ideal.absNorm P2 = 2 := by
  rw [← P2KD_eq_P2]
  exact P2KD_norm

/-- absNorm P̄2 = 2 -/
lemma Pbar2_absNorm_two : Ideal.absNorm Pbar2 = 2 := by
  rw [← Pbar2KD_eq_Pbar2]
  exact Pbar2KD_norm

/-- P2 ∈ простые над (2) -/
lemma P2_mem_primesOver_two : P2 ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) := by
  exact ⟨P2_isPrime, P2_liesOver_two⟩

/-- P̄2 ∈ простые над (2) -/
lemma Pbar2_mem_primesOver_two : Pbar2 ∈ (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K23) := by
  exact ⟨Pbar2_isPrime, Pbar2_liesOver_two⟩
-- =====================================================================
-- СЕКЦИЯ F4: классы идеалов (ClassGroup): P2 неединичный, [P2][P̄2]=1
-- =====================================================================

/-- P2 ненулевой как элемент моноида ненулевых идеалов -/
lemma P2_mem_nonZeroDivisors : P2 ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [P2_absNorm_two]
  norm_num

/-- P̄2 ненулевой -/
lemma Pbar2_mem_nonZeroDivisors : Pbar2 ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
  rw [Pbar2_absNorm_two]
  norm_num

/-- (2) ненулевой (как элемент моноида: (2) = P2·P̄2, произведение ненулевых) -/
lemma span_two_mem_nonZeroDivisors :
    Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)) ∈ nonZeroDivisors (Ideal (𝓞 K23)) := by
  rw [span_two_eq_mul]
  exact mul_mem P2_mem_nonZeroDivisors Pbar2_mem_nonZeroDivisors

/-- класс [P2] ≠ 1 (P2 неглавный) -/
lemma mk0_P2_ne_one : ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ ≠ 1 := by
  intro h
  exact P2_not_principal ((ClassGroup.mk0_eq_one_iff (hI := P2_mem_nonZeroDivisors)).mp h)

/-- произведение P2·P̄2 = (2) (как элементы моноида) -/
lemma P2_mul_Pbar2_eq :
    (⟨P2, P2_mem_nonZeroDivisors⟩ : nonZeroDivisors (Ideal (𝓞 K23))) *
        ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩ =
      ⟨Ideal.span ({(2 : 𝓞 K23)} : Set (𝓞 K23)), span_two_mem_nonZeroDivisors⟩ := by
  apply Subtype.ext
  exact span_two_eq_mul.symm

/-- [P2]·[P̄2] = 1 в группе классов (так как (2) главный) -/
lemma mk0_P2_mul_Pbar2 : ClassGroup.mk0 ⟨P2, P2_mem_nonZeroDivisors⟩ *
    ClassGroup.mk0 ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩ = 1 := by
  rw [← map_mul, P2_mul_Pbar2_eq]
  -- mk0 (span {2}) = 1: (2) главный
  rw [ClassGroup.mk0_eq_one_iff (hI := span_two_mem_nonZeroDivisors)]
  exact ⟨(2 : 𝓞 K23), rfl⟩

/-- класс [P̄2] ≠ 1 (следует из [P2][P̄2]=1 и [P2]≠1) -/
lemma mk0_Pbar2_ne_one : ClassGroup.mk0 ⟨Pbar2, Pbar2_mem_nonZeroDivisors⟩ ≠ 1 := by
  intro h
  apply mk0_P2_ne_one
  have hm := mk0_P2_mul_Pbar2
  rw [h, mul_one] at hm
  exact hm

-- =====================================================================
end WitnessP23
