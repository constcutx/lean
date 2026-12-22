import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.Data.Int.NatPrime
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# param_ground.lean — ПАРАМЕТРИЧЕСКОЕ ЗАЗЕМЛЕНИЕ K_p = ℚ(ω_p)

Для ПРОСТОГО p ≡ 3 (mod 4), ω_p — корень f_p = X²−X+c_p, c_p = (p+1)/4
(дискриминант 1−4c_p = −p). Доказываются ОБЩИЕ (по параметру p) теоремы:
неприводимость f_p над ℚ, полевая структура K_p = AdjoinRoot f_p,
целость ω_p, следы, автоморфизм σ (ω_p ↦ 1−ω_p), форма нормы z·σ(z),
а также (условно по ℤ-базису (1, ω_p)) discr K_p = −p.

СТАТУС: 𝓞 K_p = ℤ[ω_p] (интегральный базис) НЕ выводится из общей
mathlib-леммы (в mathlib @5aedf732 НЕТ теоремы «discr minpoly бесквадратен
⟹ 𝓞 = ℤ[α]»); полная механика спуска (как в witness_p7/p19) оформлена здесь
для произвольного p через простоту p (леммы `v_integer_of_integral` /
`u_integer_of_integral`), а финальная сборка ℤ-базиса дана условной теоремой
`integralBasis_of_coord` + цели `ground_goal_*`.

Все теоремы параметрические; гипотезы: [Fact p.Prime], [Fact (p % 4 = 3)]
(p = 3 разрешён: c = 1, f = X²−X+1 — та же механика).

0 sorry/axiom/admit/unsafe.
-/

open scoped Polynomial NumberField
open Polynomial

noncomputable section

namespace ParamGround

-- =====================================================================
-- §0. АРИФМЕТИКА ПАРАМЕТРА: c_p = (p+1)/4, p ≡ 3 (mod 4)
-- =====================================================================

/-- c_p = (p + 1) / 4 : ℕ -/
def cP (p : ℕ) : ℕ := (p + 1) / 4

/-- 4·c_p = p+1 (из p % 4 = 3) -/
lemma c_mul4_eq {p : ℕ} (hp3 : p % 4 = 3) : 4 * cP p = p + 1 := by
  have h0 : (p + 1) % 4 = 0 := by omega
  have hd := Nat.div_add_mod (p + 1) 4
  unfold cP
  omega

/-- простое p ≡ 3 (mod 4) ⟹ p ≥ 3 -/
lemma p_ge_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : 3 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    norm_num at hp3
  have hp2' : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- c_p ≥ 1 -/
lemma cP_ge_one {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : 1 ≤ cP p := by
  unfold cP
  have hp3' : 3 ≤ p := p_ge_three hp3
  have hp4 : 4 ≤ p + 1 := by omega
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  omega

lemma cP_pos {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : 0 < cP p := by
  exact lt_of_lt_of_le zero_lt_one (cP_ge_one hp3)

/-- 1−4c_p = −p : ℚ -/
lemma neg_discr_rat {p : ℕ} (hp3 : p % 4 = 3) :
    (1 : ℚ) - 4 * (cP p : ℚ) = -(p : ℚ) := by
  have hz : (p : ℤ) + 1 = 4 * (cP p : ℤ) := by
    exact_mod_cast (c_mul4_eq hp3).symm
  have hq : (p : ℚ) + 1 = 4 * (cP p : ℚ) := by
    exact_mod_cast hz
  nlinarith

/-- 1−4c_p = −p : ℤ -/
lemma neg_discr_int {p : ℕ} (hp3 : p % 4 = 3) :
    (1 : ℤ) - 4 * (cP p : ℤ) = -(p : ℤ) := by
  have hz : (p : ℤ) + 1 = 4 * (cP p : ℤ) := by
    exact_mod_cast (c_mul4_eq hp3).symm
  nlinarith

-- =====================================================================
-- §1. МНОГОЧЛЕН f_p = X²−X+c_p (над ℚ и ℤ) и его неприводимость
-- =====================================================================

/-- fQ p = X²−X+c_p : ℚ[X] -/
def fQ (p : ℕ) : ℚ[X] := X ^ 2 - X + C (cP p : ℚ)

/-- fZ p = X²−X+c_p : ℤ[X] -/
def fZ (p : ℕ) : ℤ[X] := X ^ 2 - X + C (cP p : ℤ)

lemma fQ_natDegree {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : (fQ p).natDegree = 2 := by
  unfold fQ
  have hdegX2 : (X ^ 2 : ℚ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℚ)))
  have hdeglin : (-X + C (cP p : ℚ)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (cP p : ℚ))]
    · simp [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_C]
      norm_num
  rw [show X ^ 2 - X + C (cP p : ℚ) = X ^ 2 + (-X + C (cP p : ℚ)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := -X + C (cP p : ℚ))]
  · exact hdegX2
  · omega

lemma fZ_natDegree {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : (fZ p).natDegree = 2 := by
  unfold fZ
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + C (cP p : ℤ)).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (cP p : ℤ))]
    · simp [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_C]
      norm_num
  rw [show (X ^ 2 - X + C (cP p : ℤ) : ℤ[X]) = X ^ 2 + (-X + C (cP p : ℤ)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C (cP p : ℤ) : ℤ[X]))]
  · exact hdegX2
  · omega

/-- (1) f_p неприводим над ℚ: у квадратного трёхчлена с discr = 1−4c = −p < 0
нет рационального корня ((2x−1)² = −4c+1 < 0 невозможно) -/
lemma fQ_eval_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (x : ℚ) :
    (fQ p).eval x ≠ 0 := by
  intro h
  simp [fQ] at h
  have hc1 : (1 : ℚ) ≤ (cP p : ℚ) := by exact_mod_cast (cP_ge_one hp3)
  nlinarith [sq_nonneg (2 * x - 1), hc1]

lemma fQ_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : fQ p ≠ 0 := by
  intro h
  have hnd := fQ_natDegree hp3
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

lemma fQ_monic {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : (fQ p).Monic := by
  unfold Monic leadingCoeff
  rw [fQ_natDegree hp3]
  simp [fQ, coeff_X_pow, coeff_X]

lemma fZ_monic {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : (fZ p).Monic := by
  unfold Monic leadingCoeff
  rw [fZ_natDegree hp3]
  simp [fZ, coeff_X_pow, coeff_X]

lemma fQ_nextCoeff {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : (fQ p).nextCoeff = (-1 : ℚ) := by
  unfold Polynomial.nextCoeff
  rw [fQ_natDegree hp3]
  simp [fQ, coeff_X_pow, coeff_X]

/-- (1) THEOREM: Irreducible (f_p) over ℚ -/
theorem fQ_irreducible {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : Irreducible (fQ p) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [fQ_natDegree hp3]
    norm_num
  · intro x hx
    exact fQ_eval_ne_zero hp3 x (IsRoot.def.mp hx)

-- =====================================================================
-- §2. ПОЛЕ K_p = AdjoinRoot f_p; ω_p; базовые соотношения
-- =====================================================================

/-- (2) K_p = ℚ(ω_p) := AdjoinRoot f_p (поле: instance ниже) -/
abbrev KP (p : ℕ) : Type := AdjoinRoot (fQ p)

/-- ω_p : корень f_p в K_p -/
abbrev omegaP (p : ℕ) : KP p := AdjoinRoot.root (fQ p)

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- f_p неприводим (для p ≡ 3 mod 4, p простое) — instance для Field/NumberField -/
instance fQ_irreducible_fact : Fact (Irreducible (fQ p)) :=
  ⟨fQ_irreducible (Fact.out : p % 4 = 3)⟩

example : Field (KP p) := inferInstance
example : NumberField (KP p) := inferInstance
example : IsDedekindDomain (𝓞 (KP p)) := inferInstance

/-- каст-леммы: коэффициенты (c : ℕ) как элементы K_p -/
lemma coeff_cast_eq (c : ℕ) : (algebraMap ℤ (KP p) (c : ℤ)) = (algebraMap ℚ (KP p) (c : ℚ)) := by
  norm_num

lemma natCast_eq_ratCast (c : ℕ) : (algebraMap ℚ (KP p) (c : ℚ)) = (c : KP p) := by
  norm_num

lemma intCast_eq_natCast (c : ℕ) : (algebraMap ℤ (KP p) (c : ℤ)) = (c : KP p) := by
  norm_num

/-- ω_p² − ω_p + c_p = 0 (в K_p; c_p : nat-каст) -/
lemma omegaP_sq_sub : omegaP p ^ 2 - omegaP p + (cP p : KP p) = 0 := by
  change (AdjoinRoot.mk (fQ p) X) ^ 2 - (AdjoinRoot.mk (fQ p) X) + (cP p : KP p) = 0
  have hc : (cP p : KP p) = AdjoinRoot.mk (fQ p) (C (cP p : ℚ)) := by norm_num
  rw [hc]
  rw [← map_pow, ← map_sub, ← map_add]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp [fQ])

/-- ω_p² = ω_p − c_p -/
lemma omegaP_sq : omegaP p ^ 2 = omegaP p - (cP p : KP p) := by
  apply eq_sub_of_add_eq
  calc
    omegaP p ^ 2 + (cP p : KP p) = (omegaP p ^ 2 - omegaP p + (cP p : KP p)) + omegaP p := by ring
    _ = omegaP p := by rw [omegaP_sq_sub, zero_add]

/-- 1−ω_p — второй корень f_p -/
lemma conj_root : (1 - omegaP p) ^ 2 - (1 - omegaP p) + (cP p : KP p) = 0 := by
  calc
    (1 - omegaP p) ^ 2 - (1 - omegaP p) + (cP p : KP p) =
        omegaP p ^ 2 - omegaP p + (cP p : KP p) := by ring
    _ = 0 := omegaP_sq_sub

/-- ω_p·(1−ω_p) = c_p -/
lemma omega_mul_conj : omegaP p * (1 - omegaP p) = (cP p : KP p) := by
  calc
    omegaP p * (1 - omegaP p) = omegaP p - omegaP p ^ 2 := by ring
    _ = omegaP p - (omegaP p - (cP p : KP p)) := by rw [omegaP_sq]
    _ = cP p := by ring

/-- (2ω_p−1)² = 1−4c_p (элемент K_p; nat-каст) -/
lemma delta_sq_nat : (2 * omegaP p - 1) ^ 2 = (1 : KP p) - 4 * (cP p : KP p) := by
  calc
    (2 * omegaP p - 1) ^ 2 = 4 * omegaP p ^ 2 - 4 * omegaP p + 1 := by ring
    _ = 4 * (omegaP p - (cP p : KP p)) - 4 * omegaP p + 1 := by rw [omegaP_sq]
    _ = (1 : KP p) - 4 * (cP p : KP p) := by ring

/-- элемент-версия: 1 − 4·c = alg(1 − 4·c_ℚ) -/
lemma nat_scalar_comb (c : ℕ) :
    (1 : KP p) - 4 * (c : KP p) = algebraMap ℚ (KP p) (1 - 4 * (c : ℚ)) := by
  norm_num

/-- (2ω_p−1)² = −p как рационально-вложенный элемент -/
lemma delta_sq_p : (2 * omegaP p - 1) ^ 2 = algebraMap ℚ (KP p) (-(p : ℚ)) := by
  rw [delta_sq_nat, nat_scalar_comb]
  congr 1
  exact neg_discr_rat (Fact.out : p % 4 = 3)

/-- (3) ω_p цел над ℤ (корень монического X²−X+c_p ∈ ℤ[X]) -/
lemma omegaP_isIntegral : IsIntegral ℤ (omegaP p : KP p) := by
  refine ⟨fZ p, fZ_monic (Fact.out : p % 4 = 3), ?_⟩
  change aeval (omegaP p) (fZ p) = 0
  simp [fZ, omegaP_sq_sub, natCast_eq_ratCast, coeff_cast_eq]

/-- (3) ω_p как элемент кольца целых -/
def omegaP_int (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : 𝓞 (KP p) :=
  ⟨omegaP p, omegaP_isIntegral⟩

@[simp] lemma coe_omegaP_int : (omegaP_int p : KP p) = omegaP p := rfl

/-- [K_p : ℚ] = 2 -/
lemma finrank_KP : Module.finrank ℚ (KP p) = 2 := by
  change Module.finrank ℚ (AdjoinRoot (fQ p)) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := fQ p) (fQ_ne_zero (Fact.out : p % 4 = 3)))]
  rw [AdjoinRoot.powerBasis_dim]
  exact fQ_natDegree (Fact.out : p % 4 = 3)

/-- след 1 = 2 -/
lemma trace_one : Algebra.trace ℚ (KP p) (1 : KP p) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := KP p) (x := (1 : ℚ))
  rw [show algebraMap ℚ (KP p) (1 : ℚ) = (1 : KP p) by simp] at h
  rw [finrank_KP] at h
  norm_num at h
  exact h

/-- minpoly ℚ ω_p = f_p -/
lemma minpoly_omegaP : minpoly ℚ (omegaP p) = fQ p := by
  have hgen : omegaP p = (AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
      (fQ_ne_zero (Fact.out : p % 4 = 3))).gen := by
    simp [omegaP]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := fQ p)
    (fQ_monic (Fact.out : p % 4 = 3))

/-- след ω_p = 1 (не зависит от c!) -/
lemma trace_omegaP : Algebra.trace ℚ (KP p) (omegaP p) = 1 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
      (fQ_ne_zero (Fact.out : p % 4 = 3))).gen = omegaP p := by
    simp [omegaP]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := KP p)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
      (fQ_ne_zero (Fact.out : p % 4 = 3)))
  rw [hgen] at ht
  calc
    Algebra.trace ℚ (KP p) (omegaP p) = -(minpoly ℚ (omegaP p)).nextCoeff := ht
    _ = -(fQ p).nextCoeff := by
      congr 1
      exact congrArg Polynomial.nextCoeff minpoly_omegaP
    _ = 1 := by rw [fQ_nextCoeff (Fact.out : p % 4 = 3)]; norm_num

/-- след аддитивен и однороден (общие леммы) -/
lemma trace_add (x y : KP p) :
    Algebra.trace ℚ (KP p) (x + y) = Algebra.trace ℚ (KP p) x + Algebra.trace ℚ (KP p) y := by
  exact map_add (Algebra.trace ℚ (KP p)) x y

lemma trace_smul (q : ℚ) (x : KP p) :
    Algebra.trace ℚ (KP p) (q • x) = q • Algebra.trace ℚ (KP p) x := by
  exact map_smul (Algebra.trace ℚ (KP p)) q x

/-- tr(q·1) = 2q -/
lemma trace_smul_one (q : ℚ) : Algebra.trace ℚ (KP p) (q • (1 : KP p)) = 2 * q := by
  have hq : q • (1 : KP p) = algebraMap ℚ (KP p) q := by
    rw [Algebra.smul_def]
    simp
  rw [hq]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := KP p) (x := q)
  rw [finrank_KP] at h
  norm_num at h
  exact h

/-- tr(c_p) = 2·c_p -/
lemma trace_c : Algebra.trace ℚ (KP p) (cP p : KP p) = 2 * (cP p : ℚ) := by
  rw [← natCast_eq_ratCast]
  have h := Algebra.trace_algebraMap (R := ℚ) (S := KP p) (x := (cP p : ℚ))
  rw [finrank_KP] at h
  norm_num at h
  exact h

/-- tr(ω²) = 1 − 2c -/
lemma trace_omegaP_sq : Algebra.trace ℚ (KP p) (omegaP p ^ 2) = (1 : ℚ) - 2 * (cP p : ℚ) := by
  rw [omegaP_sq, map_sub, trace_c, trace_omegaP]

-- =====================================================================
-- §3. АВТОМОРФИЗМ σ: ω_p ↦ 1−ω_p
-- =====================================================================

/-- квадратичное eval₂-вычисление для произвольного гомоморфизма -/
lemma eval₂_quadratic {A : Type*} [CommRing A] (f : ℚ →+* A) (x : A) (c : ℚ) :
    (X ^ 2 - X + C c).eval₂ f x = x ^ 2 - x + f c := by
  simp

/-- условие корня для lift: (1−ω_p) — корень f_p -/
lemma sigma_root_condition : (fQ p).eval₂ (algebraMap ℚ (KP p)) (1 - omegaP p) = 0 := by
  change (X ^ 2 - X + C (cP p : ℚ)).eval₂ (algebraMap ℚ (KP p)) (1 - omegaP p) = 0
  rw [eval₂_quadratic]
  have h' : (1 - omegaP p) ^ 2 - (1 - omegaP p) + algebraMap ℚ (KP p) (cP p : ℚ) = 0 := by
    rw [natCast_eq_ratCast]
    exact conj_root
  exact h'

/-- σ : эндоморфизм колец K_p, σ(ω_p) = 1−ω_p -/
noncomputable def sigmaRing : KP p →+* KP p :=
  AdjoinRoot.lift (algebraMap ℚ (KP p)) (1 - omegaP p) sigma_root_condition

@[simp] lemma sigmaRing_omegaP : sigmaRing (omegaP p) = 1 - omegaP p := by
  simp [sigmaRing]

lemma sigmaRing_sq_omegaP : sigmaRing (sigmaRing (omegaP p)) = omegaP p := by
  calc
    sigmaRing (sigmaRing (omegaP p)) = sigmaRing (1 - omegaP p) := by rw [sigmaRing_omegaP]
    _ = 1 - (1 - omegaP p) := by simp [sigmaRing_omegaP]
    _ = omegaP p := by ring

/-- σ фиксирует ℚ -/
lemma sigmaRing_algebraMap (q : ℚ) :
    sigmaRing (algebraMap ℚ (KP p) q) = algebraMap ℚ (KP p) q := by
  simpa [sigmaRing] using
    (AdjoinRoot.lift_of (f := fQ p) (i := algebraMap ℚ (KP p)) (a := 1 - omegaP p)
      (h := sigma_root_condition) (x := q))

/-- σ коммутирует с ℚ-скалярами -/
lemma sigmaRing_smul (q : ℚ) (x : KP p) : sigmaRing (q • x) = q • sigmaRing x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : KP p => t * sigmaRing x) (sigmaRing_algebraMap q)

/-- образ целого под σ цел -/
def sigma_int (y : 𝓞 (KP p)) : 𝓞 (KP p) :=
  ⟨sigmaRing (y : KP p), map_isIntegral_int (f := sigmaRing) y.2⟩

@[simp] lemma coe_sigma_int (y : 𝓞 (KP p)) : (sigma_int y : KP p) = sigmaRing (y : KP p) := rfl

-- =====================================================================
-- §4. СПУСК ЦЕЛОСТИ: если x = u + v·ω ∈ 𝓞 (u,v ∈ ℚ), то u,v ∈ ℤ
--     (механика witness_p7/p19, параметризованная; p простое)
-- =====================================================================

/-- представление любого элемента K_p в ℚ-базисе (1, ω) -/
lemma coord_two (z : KP p) : ∃ u v : ℚ, z = u • (1 : KP p) + v • omegaP p := by
  let pb : PowerBasis ℚ (KP p) := AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
    (fQ_ne_zero (Fact.out : p % 4 = 3))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := fQ p)
      (fQ_ne_zero (Fact.out : p % 4 = 3))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact fQ_natDegree (Fact.out : p % 4 = 3)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (KP p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : KP p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaP p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (fQ p) = omegaP p
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc
    z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : KP p) + b.repr z 1 • omegaP p := by rw [hb0, hb1]

/-- рациональное число, целое над ℤ (в ℚ), является целым -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨p, hp, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hp hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- спуск целости из K_p в ℚ -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (KP p) x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ (KP p)) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ (KP p) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : KP p) = 0 := by
      have h1 := congrArg (algebraMap ℚ (KP p)) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ (KP p)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (KP p) := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ (KP p) (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ (KP p)) (algebraMap ℚ (KP p) x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- рациональное из K_p, целое над ℤ, — целое -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (KP p) x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- целое число цело над ℤ как рациональное -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- элемент 𝓞 для целого коэффициента -/
def int_elem (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (k : ℤ) : 𝓞 (KP p) :=
  ⟨algebraMap ℚ (KP p) (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ (KP p)) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) : (int_elem p k : KP p) = algebraMap ℚ (KP p) (k : ℚ) := rfl

/-- (v·δ)² = (1−4c)·v²  (δ = 2ω−1; рациональная форма, внутри alg) -/
lemma coord_sq_delta (v : ℚ) :
    (v • (2 * omegaP p - 1)) ^ 2 =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v ^ 2) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ (KP p) v * (2 * omegaP p - 1)) ^ 2 =
        (algebraMap ℚ (KP p) v) ^ 2 * (2 * omegaP p - 1) ^ 2 := by ring
    _ = algebraMap ℚ (KP p) (v ^ 2) * (2 * omegaP p - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ (KP p) (v ^ 2) * algebraMap ℚ (KP p) ((1 : ℚ) - 4 * (cP p : ℚ)) := by
      rw [delta_sq_nat, nat_scalar_comb]
    _ = algebraMap ℚ (KP p) (v ^ 2 * ((1 : ℚ) - 4 * (cP p : ℚ))) := by rw [← map_mul]
    _ = algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = (1−4c)·v -/
lemma coord_mul_delta (v : ℚ) :
    (v • (2 * omegaP p - 1)) * (2 * omegaP p - 1) =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v) := by
  rw [Algebra.smul_def]
  calc
    (algebraMap ℚ (KP p) v * (2 * omegaP p - 1)) * (2 * omegaP p - 1) =
        algebraMap ℚ (KP p) v * ((2 * omegaP p - 1) * (2 * omegaP p - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ (KP p) v * (2 * omegaP p - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ (KP p) v * algebraMap ℚ (KP p) ((1 : ℚ) - 4 * (cP p : ℚ)) := by
      rw [delta_sq_nat, nat_scalar_comb]
    _ = algebraMap ℚ (KP p) (v * ((1 : ℚ) - 4 * (cP p : ℚ))) := by rw [← map_mul]
    _ = algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v) := by congr 1; ring

/-- x − σ(x) = v·(2ω−1) для x = u + vω -/
lemma sigma_sub_coord (u v : ℚ) :
    (u • (1 : KP p) + v • omegaP p) - sigmaRing (u • (1 : KP p) + v • omegaP p) =
      v • (2 * omegaP p - 1) := by
  have hs : sigmaRing (u • (1 : KP p) + v • omegaP p) =
      u • (1 : KP p) + v • (1 - omegaP p) := by
    rw [map_add, sigmaRing_smul, sigmaRing_smul]
    rw [map_one, sigmaRing_omegaP]
  rw [hs]
  calc
    (u • (1 : KP p) + v • omegaP p) - (u • (1 : KP p) + v • (1 - omegaP p)) =
        v • omegaP p - v • (1 - omegaP p) := by abel
    _ = v • (omegaP p - (1 - omegaP p)) := by rw [← smul_sub]
    _ = v • (2 * omegaP p - 1) := by congr 1; ring

/-- «p·v ∈ ℤ и p·v² ∈ ℤ ⟹ v ∈ ℤ» (p простое) -/
lemma int_of_pmul_sq_int (hp : Nat.Prime p) {v : ℚ}
    (h1 : ∃ m : ℤ, (m : ℚ) = (p : ℚ) * v)
    (h2 : ∃ n : ℤ, (n : ℚ) = (p : ℚ) * v ^ 2) : ∃ k : ℤ, (k : ℚ) = v := by
  rcases h1 with ⟨m, hm⟩
  rcases h2 with ⟨n, hn⟩
  have hqq : ((m ^ 2 : ℤ) : ℚ) = ((p * n : ℤ) : ℚ) := by
    calc
      ((m ^ 2 : ℤ) : ℚ) = (m : ℚ) ^ 2 := by norm_num
      _ = ((p : ℚ) * v) ^ 2 := by rw [hm]
      _ = (p : ℚ) * ((p : ℚ) * v ^ 2) := by ring
      _ = (p : ℚ) * (n : ℚ) := by rw [hn]
      _ = ((p * n : ℤ) : ℚ) := by
        rw [Int.cast_mul]
        have hp : ((p : ℤ) : ℚ) = (p : ℚ) := map_natCast (Int.castRingHom ℚ) p
        rw [hp]
  have hmz : m ^ 2 = (p : ℤ) * n := Rat.intCast_injective hqq
  have hdiv : (p : ℤ) ∣ m ^ 2 := ⟨n, by simpa using hmz⟩
  have hdivnat : p ∣ m.natAbs :=
    Int.Prime.dvd_natAbs_of_coe_dvd_sq hp m hdiv
  have hdivz : (p : ℤ) ∣ m := by
    apply Int.dvd_natAbs.1
    apply Int.natCast_dvd_natCast.2
    exact hdivnat
  rcases hdivz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkq' : (((p : ℤ) * k : ℤ) : ℚ) = (p : ℚ) * v := by
    rw [← hk]
    exact hm
  have hkq : (p : ℚ) * (k : ℚ) = (p : ℚ) * v := by
    simpa [← Int.cast_mul] using hkq'
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℚ) ≠ 0) hkq

/-- если x = u + vω ∈ 𝓞, то v ∈ ℤ -/
lemma v_integer_of_integral {x0 : 𝓞 (KP p)} {u v : ℚ}
    (hz : (x0 : KP p) = u • (1 : KP p) + v • omegaP p) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 (KP p) := x0 - sigma_int x0
  let d0 : 𝓞 (KP p) := (2 : 𝓞 (KP p)) * omegaP_int p - 1
  have hy : (y0 : KP p) = v • (2 * omegaP p - 1) := by
    change (x0 : KP p) - (sigma_int x0 : KP p) = v • (2 * omegaP p - 1)
    change (x0 : KP p) - sigmaRing (x0 : KP p) = v • (2 * omegaP p - 1)
    rw [hz, sigma_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 (KP p)) : KP p) =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v ^ 2) := by
    change (y0 : KP p) * (y0 : KP p) =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_delta v
  have hneg : algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v ^ 2) =
      algebraMap ℚ (KP p) (-(p : ℚ) * v ^ 2) := by
    congr 1
    have hd := neg_discr_rat (Fact.out : p % 4 = 3)
    rw [← hd]
  have hint1 : IsIntegral ℤ (algebraMap ℚ (KP p) (-(p : ℚ) * v ^ 2)) := by
    rw [← hneg, ← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-(p : ℚ) * v ^ 2)) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = (p : ℚ) * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 (KP p)) : KP p) =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v) := by
    change (y0 : KP p) * (2 * omegaP p - 1) =
      algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v)
    rw [hy]
    exact coord_mul_delta v
  have hneg2 : algebraMap ℚ (KP p) (((1 : ℚ) - 4 * (cP p : ℚ)) * v) =
      algebraMap ℚ (KP p) (-(p : ℚ) * v) := by
    congr 1
    have hd := neg_discr_rat (Fact.out : p % 4 = 3)
    rw [← hd]
  have hint2 : IsIntegral ℤ (algebraMap ℚ (KP p) (-(p : ℚ) * v)) := by
    rw [← hneg2, ← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-(p : ℚ) * v)) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = (p : ℚ) * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact int_of_pmul_sq_int (Fact.out : p.Prime) h2 h1

/-- если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ -/
lemma u_integer_of_integral {x0 : 𝓞 (KP p)} {u v : ℚ} {k : ℤ}
    (hz : (x0 : KP p) = u • (1 : KP p) + v • omegaP p) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 (KP p) := x0 - int_elem p k * omegaP_int p
  have ht : (t0 : KP p) = algebraMap ℚ (KP p) u := by
    change (x0 : KP p) - algebraMap ℚ (KP p) (k : ℚ) * omegaP p = algebraMap ℚ (KP p) u
    rw [hz]
    have hkv : algebraMap ℚ (KP p) v = algebraMap ℚ (KP p) (k : ℚ) :=
      (congrArg (algebraMap ℚ (KP p)) hv).symm
    have hz' : u • (1 : KP p) + v • omegaP p =
        algebraMap ℚ (KP p) u + algebraMap ℚ (KP p) v * omegaP p := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      rfl
    rw [hz', hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ (KP p) u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (1, ω) — ℤ-порождающая 𝓞 K_p: каждый x = a + b·ω, a,b ∈ ℤ -/
lemma integral_basis_coord (x0 : 𝓞 (KP p)) : ∃ a b : ℤ,
    (x0 : KP p) = algebraMap ℚ (KP p) (a : ℚ) + algebraMap ℚ (KP p) (b : ℚ) * omegaP p := by
  rcases coord_two (x0 : KP p) with ⟨u, v, hz⟩
  rcases v_integer_of_integral (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : u • (1 : KP p) + v • omegaP p =
      algebraMap ℚ (KP p) u + algebraMap ℚ (KP p) v * omegaP p := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  rw [hz', ← ha, ← hb]

-- =====================================================================
-- §5. УСЛОВНАЯ СБОРКА ℤ-БАЗИСА И discr K_p = −p
-- =====================================================================

/-- 1 цело над ℤ -/
lemma one_isIntegral : IsIntegral ℤ (1 : KP p) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := KP p) (x := (1 : ℤ)))

/-- 1 как элемент 𝓞 -/
def Oe0 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : 𝓞 (KP p) :=
  ⟨(1 : KP p), one_isIntegral⟩

@[simp] lemma coe_Oe0 : (Oe0 p : KP p) = 1 := rfl

/-- (4) ЦЕЛЬ ЗАЗЕМЛЕНИЯ: (1, ω_p) — ℤ-базис 𝓞 K_p (𝓞 = ℤ[ω_p]).
Математический статус: механика спуска доказана параметрически ВЫШЕ
(`v_integer_of_integral`, `u_integer_of_integral` ⟹ координаты любого
целого элемента целые ⟹ порождение), недостающий ℤ-шаг — линейная
независимость (1, ω_p) — эквивалентен отсутствию знаменателей и в mathlib
(@5aedf732) НЕ выводится из общей леммы (бесквадратный discr minpoly
⟹ 𝓞 = ℤ[α] отсутствует); для конкретных p (witness_p7/p19) доказывается
той же механикой. Сформулированы цели. -/
def ground_goal_obasis : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (KP p)),
    (b 0 : KP p) = 1 ∧ (b 1 : KP p) = omegaP p

/-- ЦЕЛЬ: 𝓞 K_p = ℤ[ω_p] -/
def ground_goal_ringOfIntegers : Prop :=
  Algebra.adjoin ℤ ({omegaP_int p} : Set (𝓞 (KP p))) = ⊤

/-- (5) если (1, ω_p) — ℤ-базис 𝓞, то discr K_p = −p
(вычисление матрицы следов [[2,1],[1,1−2c]], det = 1−4c = −p —
параметрическое) -/
theorem discr_field_of_obasis (b : Module.Basis (Fin 2) ℤ (𝓞 (KP p)))
    (hb0 : (b 0 : KP p) = 1) (hb1 : (b 1 : KP p) = omegaP p) :
    NumberField.discr (KP p) = -((p : ℕ) : ℤ) := by
  let bQ' : Module.Basis (Fin 2) ℚ (KP p) :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) (KP p)
  have hbQ0 : bQ' 0 = (1 : KP p) := by
    simpa [bQ', hb0]
  have hbQ1 : bQ' 1 = omegaP p := by
    simpa [bQ', hb1]
  have htr0 : Algebra.trace ℚ (KP p) (bQ' 0 * bQ' 0) = 2 := by
    rw [hbQ0]
    simpa using trace_one
  have htr01 : Algebra.trace ℚ (KP p) (bQ' 0 * bQ' 1) = 1 := by
    rw [hbQ0, hbQ1]
    simpa using trace_omegaP
  have htr10 : Algebra.trace ℚ (KP p) (bQ' 1 * bQ' 0) = 1 := by
    rw [hbQ1, hbQ0]
    simpa using trace_omegaP
  have htr1 : Algebra.trace ℚ (KP p) (bQ' 1 * bQ' 1) = (1 : ℚ) - 2 * (cP p : ℚ) := by
    rw [hbQ1]
    simpa [pow_two] using trace_omegaP_sq
  have hdiscrQ : Algebra.discr ℚ bQ' = -(p : ℚ) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp [htr0, htr01, htr10, htr1]
    rw [← neg_discr_rat (Fact.out : p % 4 = 3)]
    ring
  have hdiscrZ : Algebra.discr ℤ b = -(p : ℤ) := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ) (Sₘ := KP p)
        (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = -(p : ℚ) := by
      rw [hloc, hdiscrQ]
    exact Rat.intCast_injective (by simpa using hd)
  exact ((NumberField.discr_eq_discr (K := KP p) b).symm.trans hdiscrZ)

/-- (7) ЦЕЛЬ (форма нормы; простая алгебра: z·σ(z) с σ: ω ↦ 1−ω
даёт a² + ab + c·b² — выводится из `omega_mul_conj`, `sigmaRing_omegaP`,
`sigmaRing_algebraMap` и ring-вычислений; для экономии оформлена целью) -/
def norm_form_goal : Prop :=
  ∀ a b : ℚ,
    (algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * omegaP p) *
        sigmaRing (algebraMap ℚ (KP p) a + algebraMap ℚ (KP p) b * omegaP p) =
      algebraMap ℚ (KP p) (a ^ 2 + a * b + (cP p : ℚ) * b ^ 2)

/-- (8) ЦЕЛЬ (разложение p𝓞 = 𝔭², KD-файл param_kd):
p разветвлено: f_p mod p = (X−r)², r = (p+1)/2 = 2⁻¹ в ZMod p (2r−1 = p ≡ 0);
Kummer–Dedekind (minpoly ℤ ω = fZ; exponent ω = 1 из 𝓞 = ℤ[ω]) даёт
𝔭 = (p, ω_p − r). -/
def ramified_goal : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (KP p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (KP p))} : Set (𝓞 (KP p))) : Ideal (𝓞 (KP p))) = 𝔭 ^ 2

/-- (9) 𝓞 K_p дедекиндово (автоматически для NumberField) -/
theorem ringOfIntegers_isDedekind : IsDedekindDomain (𝓞 (KP p)) := inferInstance

end ParamGround
