import quad_generic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# k5p_ground.lean — ЗАЗЕМЛЕНИЕ K5p = ℚ(√−5p) (конвейер h(−5p); OCTAL_CONDUIT_PLAN.md §1.1, §2.2)

Первый файл K5p-конвейера: ИНСТАНЦИРУЕТ общие кирпичи `quad_generic.lean`
(`QuadField`, `fQ`, `omega`, `sigmaRing`, `norm_form`, `delta_sq`,
`discr_of_basis`, `discr_field_of_obasis`, `int_of_sqfree_mul_sq_int`) для параметра

  c5(p) = (5p+1)/4 ,   f5 = X² − X + c5 ,   K5p = ℚ(ω) ,   ω = (1+√−5p)/2 ,

при простом p ≡ 3 (mod 4). Тогда 5p ≡ 3 (mod 4), 5p+1 ≡ 0 (mod 4) ⟹ c5 ∈ ℕ,
и 5p бесквадратно (p ≠ 5, ибо p ≡ 3 mod 4; 5 и p простые).
Фундаментальный дискриминант: D = 1 − 4·c5 = −5p (ℚ и ℤ, §0); 𝓞 = ℤ[ω] (цель §3),
ω = (1+√−5p)/2, σ: ω ↦ 1−ω, N(a+bω) = a² + ab + c5·b², 4N = (2a+b)² + 5p·b².

Численные сверки (§4, витрины): p=3: c5=4, f5=X²−X+4, D=−15; p=7: c5=9, D=−35;
p=19: c5=24, D=−95. Значения h(−5p): h(−15)=2, h(−35)=2, h(−95)=8
(`girstmair_octal_check.md`; проверит k5p_full_close).

ЗАЗЕМЛЕНИЕ (доказано здесь):
  §0 `c5`, 4·c5 = 5p+1, 1−4·c5 = −5p (ℚ/ℤ), 5p бесквадратно, c5 ≥ 1;
  §1 f5 (через `QuadGeneric.fQ`), K5P (= `QuadGeneric.QuadField`), ω, НЕПРИВОДИМОСТЬ
     f5 (`f5_irreducible`, из `fQ_irreducible_of_one_le`), ω²−ω+c5 = 0, (2ω−1)² = −5p,
     σ: ω ↦ 1−ω, следы: tr 1 = 2, tr ω = 1, tr ω² = 1−2c5, форма нормы
     `norm_form_K5`, `four_norm_form`;
  §2 ЦЕЛОСТЬ: ω цел (`omegaK5_isIntegral`, монический `f5Z ∈ ℤ[X]`) и ПОЛНЫЙ СПУСК
     координат любого целого элемента в базисе (1, ω) до ℤ — `integral_basis_coord`
     (использует общий кирпич `QuadGeneric.int_of_sqfree_mul_sq_int` для КОМПОЗИТА 5p:
     в param-конвейере спуск использовал простоту p);
  §3 ЦЕЛИ/ТЕОРЕМЫ: `discr_of_basis` (ℚ-базис → 1−4c5 = −5p), условная ТЕОРЕМА
     `discr_field_of_obasis` (ℤ-базис (1, ω) ⟹ `NumberField.discr K5P = −5p`),
     цели `ground_goal_obasis`, `ground_goal_ringOfIntegers`, `ground_goal_discr`,
     цели следующих файлов: `ground_goal_qr` (k5p_qr), `ground_goal_ramified_five` /
     `ground_goal_ramified_p` (k5p_kd), χ_{−5p} = `chi5p` (k5p_identity),
     главная цель конвейера `main_goal` (k5p_full_close);
  §4 витрины p = 3, 7, 19 (численно) + Squarefree (5p) + χ_{−5p} численно.

СЛЕДУЮЩИЕ ФАЙЛЫ K5p-КОНВЕЙЕРА (OCTAL_CONDUIT_PLAN.md §2.2, §3):
  `k5p_qr` — критерий: root f5 mod q ⟺ χ_{−5p}(q) = 1, т.е. (q/5)(q/p) = 1
      (q = 2: p ≡ 3 mod 8; q = 5 и q = p — разветвление, двойной корень);
  `k5p_kd` — KD: 𝓞 = ℤ[ω], два разветвлённых простых (5: f5 mod 5 = (X−3)²,
      p: f5 mod p = (X−r)², r = 2⁻¹ = (p+1)/2 mod p), split/inert по χ_{−5p};
  `k5p_basis_close` — obasis, finrank = 2, |𝓞/q𝓞| = q², формы идеалов;
  `k5p_identity` — полная мультипликативность `chi5p`, coeff-identity;
  `k5p_final` — геометрия (residue = πh/√(5p), discr = −5p), hMinus5P,
      сборка `classNumber K5P = −S5/(5p)`;
  `glueM` / аналитика — L(1, χ_{−5p}) при составном модуле 5p (риск №2 плана §2.3;
      база: `QuadGeneric.gaussSum_crt_stdAddChar`, `psiCRTGen_eq_mulShift`);
  `k5p_full_close` — 🎯 `main_goal` безусловно + витрины (h(−15)=2, h(−35)=2, h(−95)=8).

0 sorry/axiom/admit/unsafe. Всё параметрическое по p; гипотезы [Fact p.Prime],
[Fact (p % 4 = 3)] (p = 3 разрешён: c5 = 4 ≥ 1).
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Polynomial NumberField
open Polynomial

namespace K5pGround

/-- Простота 5 — экземпляр для `legendreSym 5` (нужен целям χ_{−5p} в k5p_qr/identity). -/
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- χ_{−5p}(a) = (a/5)·(a/p) — характер Кронекера как произведение Лежандра
(план §1.4: χ_{−5p} = χ₅ ⊗ χ_{−p}; отождествление для всех a). Заготовка для
`k5p_identity` (мультипликативность) / `k5p_final`. -/
def chi5p (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  legendreSym 5 a * legendreSym p a

-- =====================================================================
-- §0. АРИФМЕТИКА ПАРАМЕТРА: c5 = (5p+1)/4 при p ≡ 3 (mod 4)
-- =====================================================================

/-- c5(p) = (5p+1)/4 : ℕ (целое: p ≡ 3 mod 4 ⟹ 5p ≡ 3 mod 4 ⟹ 5p+1 ≡ 0 mod 4). -/
def c5 (p : ℕ) : ℕ := (5 * p + 1) / 4

/-- 4·c5 = 5p+1 (из p % 4 = 3). -/
lemma c5_mul4_eq {p : ℕ} (hp3 : p % 4 = 3) : 4 * c5 p = 5 * p + 1 := by
  have h0 : (5 * p + 1) % 4 = 0 := by omega
  have hd := Nat.div_add_mod (5 * p + 1) 4
  unfold c5
  omega

/-- простое p ≡ 3 (mod 4) ⟹ p ≥ 3. -/
lemma p_ge_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : 3 ≤ p := by
  have hp2 : p ≠ 2 := by
    intro h
    subst h
    norm_num at hp3
  have hp2' : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- p ≠ 5 при p ≡ 3 (mod 4). -/
lemma p_ne_five {p : ℕ} (hp3 : p % 4 = 3) : p ≠ 5 := by
  intro h
  subst h
  norm_num at hp3

/-- 5 взаимно просто с p (p ≡ 3 mod 4 ⟹ p ≠ 5, оба простые). -/
lemma coprime_five_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : Nat.Coprime 5 p := by
  rw [(show Nat.Prime 5 by norm_num).coprime_iff_not_dvd]
  intro h5
  have hp5 : p = 5 := ((Fact.out : p.Prime).dvd_iff_eq (by norm_num : (5 : ℕ) ≠ 1)).mp h5
  rw [hp5] at hp3
  norm_num at hp3

/-- 5p БЕСКВАДРАТНО (5 и p — различные простые): вход общего кирпича спуска
`QuadGeneric.int_of_sqfree_mul_sq_int`. -/
lemma squarefree_five_mul_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    Squarefree (5 * p) :=
  (Nat.squarefree_mul (coprime_five_p hp3)).mpr
    ⟨(show Nat.Prime 5 by norm_num).squarefree, (Fact.out : p.Prime).squarefree⟩

/-- c5 ≥ 1 (на деле c5 ≥ 4 при p ≥ 3): условие неприводимости f5. -/
lemma c5_ge_one {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : 1 ≤ c5 p := by
  unfold c5
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- 1 − 4·c5 = −5p : ℚ (фундаментальный дискриминант поля K5p). -/
lemma neg_discr_rat {p : ℕ} (hp3 : p % 4 = 3) :
    (1 : ℚ) - 4 * (c5 p : ℚ) = -(((5 * p : ℕ)) : ℚ) := by
  have hq : 4 * (c5 p : ℚ) = (((5 * p : ℕ)) : ℚ) + 1 := by
    exact_mod_cast (c5_mul4_eq hp3)
  linarith

/-- 1 − 4·c5 = −5p : ℤ. -/
lemma neg_discr_int {p : ℕ} (hp3 : p % 4 = 3) :
    (1 : ℤ) - 4 * (c5 p : ℤ) = -(((5 * p : ℕ)) : ℤ) := by
  have hz : 4 * (c5 p : ℤ) = (((5 * p : ℕ)) : ℤ) + 1 := by
    exact_mod_cast (c5_mul4_eq hp3)
  linarith

-- =====================================================================
-- §1. f5 = X²−X+c5, ПОЛЕ K5P = ℚ(ω), ω, σ: ω ↦ 1−ω, СЛЕДЫ, НОРМА
-- =====================================================================

/-- f5Z = X² − X + c5 : ℤ[X] — монический целый многочлен (для целости ω). -/
def f5Z (p : ℕ) : ℤ[X] := X ^ 2 - X + C (c5 p : ℤ)

/-- natDegree(X²−X+c) = 2 над ℤ (c произвольно). -/
lemma natDegree_quadZ (c : ℤ) : (X ^ 2 - X + C c : ℤ[X]).natDegree = 2 := by
  have hdegX2 : (X ^ 2 : ℤ[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ℤ)))
  have hdeglin : (-X + C c : ℤ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
    · simp [Polynomial.natDegree_neg]
    · rw [Polynomial.natDegree_C]
      norm_num
  rw [show (X ^ 2 - X + C c : ℤ[X]) = X ^ 2 + (-X + C c) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := (-X + C c : ℤ[X]))]
  · exact hdegX2
  · omega

lemma f5Z_natDegree (p : ℕ) : (f5Z p).natDegree = 2 := by
  unfold f5Z
  exact natDegree_quadZ (c5 p : ℤ)

/-- f5Z моничен (старший коэффициент 1). -/
lemma f5Z_monic (p : ℕ) : (f5Z p).Monic := by
  unfold Monic leadingCoeff
  rw [f5Z_natDegree p]
  simp [f5Z, coeff_X_pow, coeff_X]

/-- K5P p = ℚ(ω) = `QuadGeneric.QuadField (c5 p)` = AdjoinRoot f5 = ℚ(√−5p). -/
abbrev K5P (p : ℕ) : Type := QuadGeneric.QuadField (c5 p : ℚ)

/-- ω = (1+√−5p)/2 — корень f5 в K5P (ω² = ω − c5, 2ω−1 = √−5p). -/
abbrev omegaK5 (p : ℕ) : K5P p := QuadGeneric.omega (c5 p : ℚ)

variable {p : ℕ} [Fact p.Prime] [Fact (p % 4 = 3)]

/-- 1 ≤ c5 — экземпляр, инстанцирующий общие кирпичи `QuadGeneric` для c = c5(p). -/
instance c5_fact : Fact ((1 : ℚ) ≤ (c5 p : ℚ)) :=
  ⟨by exact_mod_cast c5_ge_one (Fact.out : p % 4 = 3)⟩

example : Field (K5P p) := inferInstance
example : NumberField (K5P p) := inferInstance
example : IsDedekindDomain (𝓞 (K5P p)) := inferInstance

/-- КАСТ-леммы: коэффициенты (c : ℕ) как элементы K5P. -/
lemma coeff_cast_eq (c : ℕ) :
    (algebraMap ℤ (K5P p) (c : ℤ)) = (algebraMap ℚ (K5P p) (c : ℚ)) := by
  norm_num

lemma natCast_eq_ratCast (c : ℕ) : (algebraMap ℚ (K5P p) (c : ℚ)) = (c : K5P p) := by
  norm_num

/-- НЕПРИВОДИМОСТЬ f5 над ℚ (через общий кирпич `QuadGeneric.fQ_irreducible_of_one_le`:
корень x даёт (2x−1)² = 1−4·c5 = −5p < 0). -/
theorem f5_irreducible : Irreducible (QuadGeneric.fQ (c5 p : ℚ)) :=
  QuadGeneric.fQ_irreducible_of_one_le (Fact.out : (1 : ℚ) ≤ (c5 p : ℚ))

lemma f5Q_ne_zero : QuadGeneric.fQ (c5 p : ℚ) ≠ 0 := QuadGeneric.fQ_ne_zero _

lemma f5Q_monic : (QuadGeneric.fQ (c5 p : ℚ)).Monic := QuadGeneric.fQ_monic _

lemma f5Q_nextCoeff : (QuadGeneric.fQ (c5 p : ℚ)).nextCoeff = -1 :=
  QuadGeneric.fQ_nextCoeff _

/-- ω² − ω + c5 = 0 (в K5P; c5 — через `algebraMap ℚ`). -/
lemma omegaK5_sq_sub :
    omegaK5 p ^ 2 - omegaK5 p + algebraMap ℚ (K5P p) (c5 p : ℚ) = 0 :=
  QuadGeneric.omega_sq_sub (c5 p : ℚ)

/-- ω² − ω + c5 = 0 (нат-каст форма; для целости ω). -/
lemma omegaK5_sq_sub_nat : omegaK5 p ^ 2 - omegaK5 p + (c5 p : K5P p) = 0 := by
  rw [← natCast_eq_ratCast]
  exact QuadGeneric.omega_sq_sub (c5 p : ℚ)

/-- ω² = ω − c5. -/
lemma omegaK5_sq :
    omegaK5 p ^ 2 = omegaK5 p - algebraMap ℚ (K5P p) (c5 p : ℚ) :=
  QuadGeneric.omega_sq (c5 p : ℚ)

/-- (1−ω) — второй корень f5. -/
lemma conj_root_K5 :
    (1 - omegaK5 p) ^ 2 - (1 - omegaK5 p) + algebraMap ℚ (K5P p) (c5 p : ℚ) = 0 :=
  QuadGeneric.conj_root (c5 p : ℚ)

/-- ω·(1−ω) = c5. -/
lemma omegaK5_mul_conj :
    omegaK5 p * (1 - omegaK5 p) = algebraMap ℚ (K5P p) (c5 p : ℚ) :=
  QuadGeneric.omega_mul_conj (c5 p : ℚ)

/-- (2ω−1)² = 1−4·c5: «подкоренной дискриминант» √−5p = 2ω−1. -/
lemma deltaK5_sq :
    (2 * omegaK5 p - 1) ^ 2 = algebraMap ℚ (K5P p) (1 - 4 * (c5 p : ℚ)) :=
  QuadGeneric.delta_sq (c5 p : ℚ)

/-- (2ω−1)² = −5p. -/
lemma deltaK5_sq_neg :
    (2 * omegaK5 p - 1) ^ 2 = algebraMap ℚ (K5P p) (-(((5 * p : ℕ)) : ℚ)) := by
  rw [deltaK5_sq, neg_discr_rat (Fact.out : p % 4 = 3)]

/-- [K5P : ℚ] = 2. -/
lemma finrank_K5P : Module.finrank ℚ (K5P p) = 2 := QuadGeneric.finrank_QuadField

/-- minpoly ℚ ω = f5 (минимальный многочлен ω; общий кирпич). -/
lemma minpoly_omegaK5 : minpoly ℚ (omegaK5 p) = QuadGeneric.fQ (c5 p : ℚ) :=
  QuadGeneric.minpoly_omega

/-- tr 1 = 2. -/
lemma trace_one_K5 : Algebra.trace ℚ (K5P p) (1 : K5P p) = 2 := QuadGeneric.trace_one

/-- tr ω = 1 (не зависит от c). -/
lemma trace_omegaK5 : Algebra.trace ℚ (K5P p) (omegaK5 p) = 1 := QuadGeneric.trace_omega

/-- tr ω² = 1 − 2·c5. -/
lemma trace_omegaK5_sq : Algebra.trace ℚ (K5P p) (omegaK5 p ^ 2) = 1 - 2 * (c5 p : ℚ) :=
  QuadGeneric.trace_omega_sq

-- =====================================================================
-- §1b. σ: ω ↦ 1−ω (кирпич `QuadGeneric.sigmaRing`)
-- =====================================================================

/-- σ: ω ↦ 1−ω — нетривиальный автоморфизм K5P (комплексное сопряжение в ℚ(√−5p)). -/
abbrev sigmaK5 (p : ℕ) : K5P p →+* K5P p := QuadGeneric.sigmaRing (c5 p : ℚ)

@[simp] lemma sigmaK5_omega : sigmaK5 p (omegaK5 p) = 1 - omegaK5 p :=
  QuadGeneric.sigmaRing_omega (c5 p : ℚ)

/-- σ — инволюция на ω (σ(σ(ω)) = ω). -/
lemma sigmaK5_sq_omega : sigmaK5 p (sigmaK5 p (omegaK5 p)) = omegaK5 p :=
  QuadGeneric.sigmaRing_sq_omega (c5 p : ℚ)

/-- σ фиксирует ℚ. -/
@[simp] lemma sigmaK5_algebraMap (q : ℚ) :
    sigmaK5 p (algebraMap ℚ (K5P p) q) = algebraMap ℚ (K5P p) q :=
  QuadGeneric.sigmaRing_algebraMap (c5 p : ℚ) q

/-- σ ℚ-полулинеен (совместим с ℚ-скалярами). -/
lemma sigmaK5_smul (q : ℚ) (x : K5P p) : sigmaK5 p (q • x) = q • sigmaK5 p x := by
  simp only [Algebra.smul_def, map_mul]
  exact congrArg (fun t : K5P p => t * sigmaK5 p x) (sigmaK5_algebraMap q)

/-- Образ целого под σ цел. -/
def sigmaK5_int (y : 𝓞 (K5P p)) : 𝓞 (K5P p) :=
  ⟨sigmaK5 p (y : K5P p), map_isIntegral_int (f := sigmaK5 p) y.2⟩

@[simp] lemma coe_sigmaK5_int (y : 𝓞 (K5P p)) :
    (sigmaK5_int y : K5P p) = sigmaK5 p (y : K5P p) := rfl

/-- (6) ФОРМА НОРМЫ: (a + bω)·σ(a + bω) = a² + ab + c5·b²
(инстанс общего кирпича `QuadGeneric.norm_form`; в параметрах c5 = (5p+1)/4). -/
theorem norm_form_K5 (a b : ℚ) :
    (algebraMap ℚ (K5P p) a + algebraMap ℚ (K5P p) b * omegaK5 p) *
        sigmaK5 p (algebraMap ℚ (K5P p) a + algebraMap ℚ (K5P p) b * omegaK5 p) =
      algebraMap ℚ (K5P p) (a ^ 2 + a * b + (c5 p : ℚ) * b ^ 2) := by
  have hσ : sigmaK5 p (algebraMap ℚ (K5P p) a + algebraMap ℚ (K5P p) b * omegaK5 p) =
      algebraMap ℚ (K5P p) a + algebraMap ℚ (K5P p) b * (1 - omegaK5 p) := by
    rw [map_add, sigmaK5_algebraMap, map_mul, sigmaK5_algebraMap, sigmaK5_omega]
  rw [hσ]
  exact QuadGeneric.norm_form (c5 p : ℚ) a b

/-- Полезная форма: 4·N(a+bω) = (2a+b)² + 5p·b² (юниты: 5p ≥ 15 ⟹ N = 1 ⟹ b = 0, a = ±1). -/
theorem four_norm_form (a b : ℚ) :
    4 * (a ^ 2 + a * b + (c5 p : ℚ) * b ^ 2) =
      (2 * a + b) ^ 2 + (((5 * p : ℕ)) : ℚ) * b ^ 2 := by
  have hq : 4 * (c5 p : ℚ) = (((5 * p : ℕ)) : ℚ) + 1 := by
    exact_mod_cast (c5_mul4_eq (Fact.out : p % 4 = 3))
  calc 4 * (a ^ 2 + a * b + (c5 p : ℚ) * b ^ 2)
      = 4 * a ^ 2 + 4 * a * b + (4 * (c5 p : ℚ)) * b ^ 2 := by ring
    _ = 4 * a ^ 2 + 4 * a * b + ((((5 * p : ℕ)) : ℚ) + 1) * b ^ 2 := by rw [hq]
    _ = (2 * a + b) ^ 2 + (((5 * p : ℕ)) : ℚ) * b ^ 2 := by ring

-- =====================================================================
-- §2. ЦЕЛОСТЬ ω И СПУСК 𝓞(K5p): КОМПОЗИТ 5p ЧЕРЕЗ quad_generic
-- =====================================================================

/-- ω цел над ℤ (корень монического f5Z = X²−X+c5 ∈ ℤ[X]). -/
lemma omegaK5_isIntegral : IsIntegral ℤ (omegaK5 p : K5P p) := by
  refine ⟨f5Z p, f5Z_monic p, ?_⟩
  change aeval (omegaK5 p) (f5Z p) = 0
  simp [f5Z, omegaK5_sq_sub_nat, natCast_eq_ratCast, coeff_cast_eq]

/-- ω как элемент кольца целых 𝓞(K5p). -/
def omegaK5_int (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : 𝓞 (K5P p) :=
  ⟨omegaK5 p, omegaK5_isIntegral⟩

@[simp] lemma coe_omegaK5_int : (omegaK5_int p : K5P p) = omegaK5 p := rfl

/-- Представление любого элемента K5P в ℚ-базисе (1, ω). -/
lemma coord_two (z : K5P p) : ∃ u v : ℚ, z = u • (1 : K5P p) + v • omegaK5 p := by
  let pb : PowerBasis ℚ (K5P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := QuadGeneric.fQ (c5 p : ℚ)) (QuadGeneric.fQ_ne_zero (c5 p : ℚ))
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := QuadGeneric.fQ (c5 p : ℚ))
      (QuadGeneric.fQ_ne_zero (c5 p : ℚ))).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact QuadGeneric.fQ_natDegree (c5 p : ℚ)
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K5P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K5P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK5 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (QuadGeneric.fQ (c5 p : ℚ)) = omegaK5 p
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K5P p) + b.repr z 1 • omegaK5 p := by rw [hb0, hb1]

/-- Рациональное, целое над ℤ, — целое (теорема о целых корнях монического многочлена). -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨q, hq, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hq hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- Спуск целости из K5P в ℚ. -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K5P p) x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ (K5P p)) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ (K5P p) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K5P p) = 0 := by
      have h1 := congrArg (algebraMap ℚ (K5P p)) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ (K5P p)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (K5P p) := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ (K5P p) (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ (K5P p)) (algebraMap ℚ (K5P p) x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- Рациональное из K5P, целое над ℤ, — целое. -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K5P p) x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- Целое число цело над ℤ как рациональное. -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- Элемент 𝓞 для целого коэффициента. -/
def int_elem (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] (k : ℤ) : 𝓞 (K5P p) :=
  ⟨algebraMap ℚ (K5P p) (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ (K5P p)) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) :
    (int_elem p k : K5P p) = algebraMap ℚ (K5P p) (k : ℚ) := rfl

/-- (v·δ)² = (1−4c5)·v², δ = 2ω−1 (рациональная форма). -/
lemma coord_sq_delta (v : ℚ) :
    (v • (2 * omegaK5 p - 1)) ^ 2 =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v ^ 2) := by
  rw [Algebra.smul_def]
  calc (algebraMap ℚ (K5P p) v * (2 * omegaK5 p - 1)) ^ 2 =
        (algebraMap ℚ (K5P p) v) ^ 2 * (2 * omegaK5 p - 1) ^ 2 := by ring
    _ = algebraMap ℚ (K5P p) (v ^ 2) * (2 * omegaK5 p - 1) ^ 2 := by rw [← map_pow]
    _ = algebraMap ℚ (K5P p) (v ^ 2) * algebraMap ℚ (K5P p) ((1 : ℚ) - 4 * (c5 p : ℚ)) := by
      rw [deltaK5_sq]
    _ = algebraMap ℚ (K5P p) (v ^ 2 * ((1 : ℚ) - 4 * (c5 p : ℚ))) := by rw [← map_mul]
    _ = algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v ^ 2) := by congr 1; ring

/-- (v·δ)·δ = (1−4c5)·v. -/
lemma coord_mul_delta (v : ℚ) :
    (v • (2 * omegaK5 p - 1)) * (2 * omegaK5 p - 1) =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v) := by
  rw [Algebra.smul_def]
  calc (algebraMap ℚ (K5P p) v * (2 * omegaK5 p - 1)) * (2 * omegaK5 p - 1) =
        algebraMap ℚ (K5P p) v * ((2 * omegaK5 p - 1) * (2 * omegaK5 p - 1)) := by rw [mul_assoc]
    _ = algebraMap ℚ (K5P p) v * (2 * omegaK5 p - 1) ^ 2 := by rw [← pow_two]
    _ = algebraMap ℚ (K5P p) v * algebraMap ℚ (K5P p) ((1 : ℚ) - 4 * (c5 p : ℚ)) := by
      rw [deltaK5_sq]
    _ = algebraMap ℚ (K5P p) (v * ((1 : ℚ) - 4 * (c5 p : ℚ))) := by rw [← map_mul]
    _ = algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v) := by congr 1; ring

/-- x − σ(x) = v·(2ω−1) для x = u + vω. -/
lemma sigma_sub_coord (u v : ℚ) :
    (u • (1 : K5P p) + v • omegaK5 p) -
        sigmaK5 p (u • (1 : K5P p) + v • omegaK5 p) =
      v • (2 * omegaK5 p - 1) := by
  have hs : sigmaK5 p (u • (1 : K5P p) + v • omegaK5 p) =
      u • (1 : K5P p) + v • (1 - omegaK5 p) := by
    rw [map_add, sigmaK5_smul, sigmaK5_smul]
    rw [map_one, sigmaK5_omega]
  rw [hs]
  calc (u • (1 : K5P p) + v • omegaK5 p) - (u • (1 : K5P p) + v • (1 - omegaK5 p)) =
        v • omegaK5 p - v • (1 - omegaK5 p) := by abel
    _ = v • (omegaK5 p - (1 - omegaK5 p)) := by rw [← smul_sub]
    _ = v • (2 * omegaK5 p - 1) := by congr 1; ring

/-- СПУСК ЦЕЛОСТИ (v ∈ ℤ): если x = u + vω ∈ 𝓞, то v ∈ ℤ.
Здесь используется ОБЩИЙ КИРПИЧ `QuadGeneric.int_of_sqfree_mul_sq_int` для
композитного бесквадратного 5p (ключевое отличие от param-конвейера, где
применялась простота p): из целости (y·y) и (y·δ) получаем −5p·v², −5p·v ∈ ℤ,
⟹ 5p·v², 5p·v ∈ ℤ ⟹ (5p бесквадратно) v ∈ ℤ. -/
lemma v_integer_of_integral {x0 : 𝓞 (K5P p)} {u v : ℚ}
    (hz : (x0 : K5P p) = u • (1 : K5P p) + v • omegaK5 p) : ∃ b : ℤ, (b : ℚ) = v := by
  let y0 : 𝓞 (K5P p) := x0 - sigmaK5_int x0
  let d0 : 𝓞 (K5P p) := (2 : 𝓞 (K5P p)) * omegaK5_int p - 1
  have hy : (y0 : K5P p) = v • (2 * omegaK5 p - 1) := by
    change (x0 : K5P p) - (sigmaK5_int x0 : K5P p) = v • (2 * omegaK5 p - 1)
    change (x0 : K5P p) - sigmaK5 p (x0 : K5P p) = v • (2 * omegaK5 p - 1)
    rw [hz, sigma_sub_coord]
  have hsq : ((y0 * y0 : 𝓞 (K5P p)) : K5P p) =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v ^ 2) := by
    change (y0 : K5P p) * (y0 : K5P p) =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v ^ 2)
    rw [hy]
    simpa [pow_two] using coord_sq_delta v
  have hneg : algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v ^ 2) =
      algebraMap ℚ (K5P p) ((-(((5 * p : ℕ)) : ℚ)) * v ^ 2) := by
    congr 1
    have hd := neg_discr_rat (Fact.out : p % 4 = 3)
    rw [← hd]
  have hint1 : IsIntegral ℤ (algebraMap ℚ (K5P p) ((-(((5 * p : ℕ)) : ℚ)) * v ^ 2)) := by
    rw [← hneg, ← hsq]
    exact (y0 * y0).2
  have h1' := int_of_isIntegral_rat (x := (-(((5 * p : ℕ)) : ℚ)) * v ^ 2) hint1
  have h1 : ∃ m : ℤ, (m : ℚ) = (((5 * p : ℕ)) : ℚ) * v ^ 2 := by
    rcases h1' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  have hdv : ((y0 * d0 : 𝓞 (K5P p)) : K5P p) =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v) := by
    change (y0 : K5P p) * (2 * omegaK5 p - 1) =
      algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v)
    rw [hy]
    exact coord_mul_delta v
  have hneg2 : algebraMap ℚ (K5P p) (((1 : ℚ) - 4 * (c5 p : ℚ)) * v) =
      algebraMap ℚ (K5P p) ((-(((5 * p : ℕ)) : ℚ)) * v) := by
    congr 1
    have hd := neg_discr_rat (Fact.out : p % 4 = 3)
    rw [← hd]
  have hint2 : IsIntegral ℤ (algebraMap ℚ (K5P p) ((-(((5 * p : ℕ)) : ℚ)) * v)) := by
    rw [← hneg2, ← hdv]
    exact (y0 * d0).2
  have h2' := int_of_isIntegral_rat (x := (-(((5 * p : ℕ)) : ℚ)) * v) hint2
  have h2 : ∃ m : ℤ, (m : ℚ) = (((5 * p : ℕ)) : ℚ) * v := by
    rcases h2' with ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    ring
  exact QuadGeneric.int_of_sqfree_mul_sq_int
    (squarefree_five_mul_p (Fact.out : p % 4 = 3)) h2 h1

/-- СПУСК ЦЕЛОСТИ (u ∈ ℤ): если x = u + vω ∈ 𝓞 и v ∈ ℤ, то u ∈ ℤ. -/
lemma u_integer_of_integral {x0 : 𝓞 (K5P p)} {u v : ℚ} {k : ℤ}
    (hz : (x0 : K5P p) = u • (1 : K5P p) + v • omegaK5 p) (hv : (k : ℚ) = v) :
    ∃ a : ℤ, (a : ℚ) = u := by
  let t0 : 𝓞 (K5P p) := x0 - int_elem p k * omegaK5_int p
  have ht : (t0 : K5P p) = algebraMap ℚ (K5P p) u := by
    change (x0 : K5P p) - algebraMap ℚ (K5P p) (k : ℚ) * omegaK5 p =
      algebraMap ℚ (K5P p) u
    rw [hz]
    have hkv : algebraMap ℚ (K5P p) v = algebraMap ℚ (K5P p) (k : ℚ) :=
      (congrArg (algebraMap ℚ (K5P p)) hv).symm
    have hz' : u • (1 : K5P p) + v • omegaK5 p =
        algebraMap ℚ (K5P p) u + algebraMap ℚ (K5P p) v * omegaK5 p := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one]
      rfl
    rw [hz', hkv]
    rw [add_sub_cancel_right]
  have hint : IsIntegral ℤ (algebraMap ℚ (K5P p) u) := by
    rw [← ht]
    exact t0.2
  rcases int_of_isIntegral_rat hint with ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- (4) ИТОГ СПУСКА: каждый целый элемент 𝓞(K5p) имеет координаты a + b·ω, a,b ∈ ℤ. -/
lemma integral_basis_coord (x0 : 𝓞 (K5P p)) : ∃ a b : ℤ,
    (x0 : K5P p) = algebraMap ℚ (K5P p) (a : ℚ) +
      algebraMap ℚ (K5P p) (b : ℚ) * omegaK5 p := by
  rcases coord_two (x0 : K5P p) with ⟨u, v, hz⟩
  rcases v_integer_of_integral (x0 := x0) (u := u) (v := v) hz with ⟨b, hb⟩
  rcases u_integer_of_integral (x0 := x0) (u := u) (v := v) (k := b) hz hb with ⟨a, ha⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : u • (1 : K5P p) + v • omegaK5 p =
      algebraMap ℚ (K5P p) u + algebraMap ℚ (K5P p) v * omegaK5 p := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  rw [hz', ← ha, ← hb]

-- =====================================================================
-- §3. ДИСКРИМИНАНТ, ЦЕЛИ ЗАЗЕМЛЕНИЯ И ЦЕЛИ СЛЕДУЮЩИХ ФАЙЛОВ
-- =====================================================================

/-- 1 цел над ℤ. -/
lemma one_isIntegral : IsIntegral ℤ (1 : K5P p) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := K5P p) (x := (1 : ℤ)))

/-- 1 как элемент 𝓞. -/
def Oe0 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] : 𝓞 (K5P p) :=
  ⟨(1 : K5P p), one_isIntegral⟩

@[simp] lemma coe_Oe0 : (Oe0 p : K5P p) = 1 := rfl

/-- Дискриминант ℚ-базиса (1, ω): матрица следов [[2,1],[1,1−2c5]], det = 1−4·c5. -/
theorem discr_of_basis (b : Module.Basis (Fin 2) ℚ (K5P p))
    (hb0 : b 0 = (1 : K5P p)) (hb1 : b 1 = omegaK5 p) :
    Algebra.discr ℚ b = 1 - 4 * (c5 p : ℚ) :=
  QuadGeneric.discr_of_basis b hb0 hb1

/-- Следствие: discr ℚ-базиса (1, ω) = −5p (число). -/
theorem discr_of_basis_neg (b : Module.Basis (Fin 2) ℚ (K5P p))
    (hb0 : b 0 = (1 : K5P p)) (hb1 : b 1 = omegaK5 p) :
    Algebra.discr ℚ b = -(((5 * p : ℕ)) : ℚ) := by
  rw [discr_of_basis b hb0 hb1, neg_discr_rat (Fact.out : p % 4 = 3)]

/-- ЦЕЛЬ (k5p_kd/full_close): (1, ω) — ℤ-базис 𝓞(K5p), т.е. 𝓞 = ℤ[ω].
Математический статус: спуск координат до ℤ доказан (`integral_basis_coord`);
отсутствующий шаг — линейная независимость (1, ω) над ℤ (в mathlib @5aedf732
нет общей теоремы «бесквадратный discr minpoly ⟹ 𝓞 = ℤ[α]»; в param_ground
та же цель сформулирована так же). -/
def ground_goal_obasis : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (K5P p)),
    (b 0 : K5P p) = 1 ∧ (b 1 : K5P p) = omegaK5 p

/-- ЦЕЛЬ: 𝓞(K5p) = ℤ[ω] (минимальный многочлен ω: f5 = X²−X+c5). -/
def ground_goal_ringOfIntegers : Prop :=
  Algebra.adjoin ℤ ({omegaK5_int p} : Set (𝓞 (K5P p))) = ⊤

/-- ЦЕЛЬ (фундаментальный дискриминант): NumberField.discr K5P = −5p
(напоминание: D = −5p, не −20p, так как p ≡ 3 mod 4 ⟹ −5p ≡ 1 mod 4). -/
def ground_goal_discr : Prop :=
  NumberField.discr (K5P p) = -(((5 * p : ℕ)) : ℤ)

/-- (5) ЕСЛИ (1, ω) — ℤ-базис 𝓞(K5p), ТО discr K5p = −5p (замыкание
`ground_goal_discr`): инстанс общего кирпича `QuadGeneric.discr_field_of_obasis`
при c = c5(p), cZ = c5(p) и арифметике 1−4·c5 = −5p. -/
theorem discr_field_of_obasis (b : Module.Basis (Fin 2) ℤ (𝓞 (K5P p)))
    (hb0 : (b 0 : K5P p) = 1) (hb1 : (b 1 : K5P p) = omegaK5 p) :
    NumberField.discr (K5P p) = -(((5 * p : ℕ)) : ℤ) := by
  have h := QuadGeneric.discr_field_of_obasis (c := (c5 p : ℚ)) (cZ := (c5 p : ℤ))
    (by push_cast; rfl) b hb0 hb1
  rw [show (1 : ℤ) - 4 * (c5 p : ℤ) = -(((5 * p : ℕ)) : ℤ) from
    neg_discr_int (Fact.out : p % 4 = 3)] at h
  exact h

/-- 𝓞(K5p) дедекиндово (автоматически для числового поля). -/
theorem ringOfIntegers_isDedekind : IsDedekindDomain (𝓞 (K5P p)) := inferInstance

-- ---------------------------------------------------------------------
-- §3b. ЦЕЛИ СЛЕДУЮЩИХ ФАЙЛОВ (k5p_qr / k5p_kd): формулировки-заготовки
-- ---------------------------------------------------------------------

/-- ЦЕЛЬ k5p_qr (критерий Кронекера–Лежандра): для простого q ∉ {5, p}
f5 имеет корень mod q ⟺ χ_{−5p}(q) = 1, где χ_{−5p}(q) = (q/5)·(q/p) = `chi5p`.
Случай q = 2 покрывается той же формулировкой: χ5p(2) = 1 ⟺ p ≡ 3 (mod 8)
⟺ c5 чётно ⟺ у X²+X+c5 есть корень в F₂.
q = 5, q = p — разветвление: f5 mod 5 = (X−3)² (2⁻¹ = 3 mod 5),
f5 mod p = (X−r)², r = 2⁻¹ = (p+1)/2 (см. `ground_goal_ramified_*`).
План §2.2: доказательство — через QR (q/5) = (5/q) и (q/p) = (−1)^{(q−1)/2}(p/q). -/
def ground_goal_qr (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 5 → q ≠ p →
    ((∃ r : ZMod q, (f5Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      chi5p p (q : ℤ) = 1)

/-- ЦЕЛЬ k5p_kd: 5 разветвлено: 5·𝓞 = 𝔭₅², 𝔭₅ = (5, ω−3). -/
def ground_goal_ramified_five : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K5P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((5 : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k5p_kd: p разветвлено: p·𝓞 = 𝔭_p², 𝔭_p = (p, ω−r), r = 2⁻¹ = (p+1)/2 mod p. -/
def ground_goal_ramified_p : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K5P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k5p_kd (split): при χ_{−5p}(q) = 1 простые q ∉ {5, p} расщепляются:
q·𝓞 = 𝔮₁𝔮₂ (оба простые, нормы q). Двойственная цель inert — χ = −1, q·𝓞 простое. -/
def ground_goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 5 → q ≠ p → chi5p p (q : ℤ) = 1 →
    ∃ 𝔮₁ 𝔮₂ : Ideal (𝓞 (K5P p)), 𝔮₁.IsPrime ∧ 𝔮₂.IsPrime ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K5P p))} : Set (𝓞 (K5P p)))) = 𝔮₁ * 𝔮₂

/-- ГЛАВНАЯ ЦЕЛЬ K5p-конвейера (k5p_full_close, план §1.4): для всех простых
p ≡ 3 (mod 4) число классов h(−5p) = classNumber (K5P p) вычисляется суммой
Дирихле hMinus5P p = −S5(p)/(5p), S5(p) = Σ_{a < 5p} χ_{−5p}(a)·a
(аналог `ParamFullClose.main_theorem`). Замыкается в k5p_full_close после
k5p_qr/kd/basis_close/identity/final и аналитического слоя (glueM, §2.3 плана). -/
def main_goal (hMinus5P : ℕ → ℚ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)],
    (NumberField.classNumber (K5P p) : ℚ) = hMinus5P p

end K5pGround

-- =====================================================================
-- §4. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 3, 7, 19) И СВЕРКИ
-- =====================================================================

namespace K5pGround

/-- Витрина p = 3: c5 = (15+1)/4 = 4, f5 = X²−X+4, discr = 1−16 = −15 (h(−15) = 2). -/
example : c5 3 = 4 := by norm_num [c5]

/-- Витрина p = 7: c5 = (35+1)/4 = 9, f5 = X²−X+9, discr = 1−36 = −35 (h(−35) = 2). -/
example : c5 7 = 9 := by norm_num [c5]

/-- Витрина p = 19: c5 = (95+1)/4 = 24, f5 = X²−X+24, discr = 1−96 = −95 (h(−95) = 8). -/
example : c5 19 = 24 := by norm_num [c5]

/-- Численные дискриминанты: 1−4·c5 = −5p для p = 3, 7, 19. -/
example : (1 : ℚ) - 4 * (c5 3 : ℚ) = -15 := by norm_num [c5]
example : (1 : ℚ) - 4 * (c5 7 : ℚ) = -35 := by norm_num [c5]
example : (1 : ℚ) - 4 * (c5 19 : ℚ) = -95 := by norm_num [c5]

/-- p = 7: f5 = X²−X+9 (через общий кирпич `QuadGeneric.fQ`). -/
example : QuadGeneric.fQ ((c5 7 : ℕ) : ℚ) = X ^ 2 - X + C (9 : ℚ) := by
  norm_num [c5, QuadGeneric.fQ]

/-- p = 7: f5 неприводим над ℚ (инстанс `fQ_irreducible_of_one_le`). -/
example : Irreducible (QuadGeneric.fQ ((c5 7 : ℕ) : ℚ)) :=
  QuadGeneric.fQ_irreducible_of_one_le (by norm_num [c5])

/-- Бесквадратность 5p: p = 7, 19 (вход спуска). -/
example : Squarefree (5 * 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact squarefree_five_mul_p (p := 7) (by norm_num)
example : Squarefree (5 * 19) := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact squarefree_five_mul_p (p := 19) (by norm_num)

/-- χ_{−5p} численно: p = 3, q = 2: (2/5)(2/3) = (−1)(−1) = 1 (p ≡ 3 mod 8). -/
example : @chi5p 3 (show Fact (Nat.Prime 3) from ⟨by norm_num⟩) 2 = 1 := by
  norm_num [chi5p]

/-- χ_{−5p} численно: p = 7, q = 2: (2/5)(2/7) = (−1)(1) = −1 (p ≡ 7 mod 8). -/
example : @chi5p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 2 = -1 := by
  norm_num [chi5p]

/-- Коллизия-контроль: 5p+1 ≡ 0 (mod 4) для p ≡ 3 (mod 4) (числа 3, 7, 11, 19). -/
example : (5 * 3 + 1) % 4 = 0 := by norm_num
example : (5 * 7 + 1) % 4 = 0 := by norm_num
example : (5 * 19 + 1) % 4 = 0 := by norm_num

end K5pGround
