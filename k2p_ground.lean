import quad_generic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# k2p_ground.lean — ЗАЗЕМЛЕНИЕ K2p = ℚ(√−2p) (конвейер h(−2p) = h(−8p); OCTAL_CONDUIT_PLAN.md §1.2, §2.4)

Первый файл K2p-конвейера (Th.3 статьи Girstmair, arXiv:2510.07873v4).

## Почему здесь ДРУГОЙ шаблон поля (не X²−X+c)

Для p ≡ 3 (mod 4) поле K2p = ℚ(√−2p) имеет `d = −2p ≡ 2 (mod 4)` ⟹
фундаментальный дискриминант `D = 4d = −8p` (≡ 8 mod 32), и кольцо целых
`𝓞(K2p) = ℤ[ω]`, где `ω = √−2p`, `ω² = −2p`. Минимальный многочлен `f2 = X² + 2p`.

Шаблон T1 (`X² − X + c`, корень (1+√D)/2) здесь НЕПРИМЕНИМ: сдвиг ψ = (1+ω)/2 даёт
ψ² = ψ − (2p+1)/4, т.е. c = (2p+1)/4 ∉ ℤ (для p ≡ 3 mod 4: 2p+1 ≡ 7 mod 8), и ψ НЕ
цел. Вариант c = (8p+1)/4 (δ = 2ω+1) тоже не даёт целого c. Поэтому (выбор (а)
плана §2.4) строится СПЕЦИАЛИЗИРОВАННАЯ теория ℤ[ω] с ω² = −2p: норма-форма
максимально проста, N(a+bω) = a² + 2p·b² = (a+bω)(a−bω), σ: ω ↦ −ω, а дискриминант
базиса (1, ω) равен det [[2,0],[0,−4p]] = −8p — ФУНДАМЕНТАЛЬНЫЙ, поэтому
𝓞 = ℤ[ω] БЕЗ сдвига (в отличие от D ≡ 1 mod 4).

Общие кирпичи `quad_generic.lean` переиспользуются: `QuadGeneric.int_of_sqfree_mul_sq_int`
(спуск для бесквадратного 2p); остальное (AdjoinRoot-поле, σ, следы, спуск с
2-адическим паритетом) построено здесь специализированно, по образцу
`param_ground`/`k5p_ground`.

Численные сверки (§5): p=3: f2 = X²+6, D=−24, h(−24)=2 (S2=−48);
p=7: f2 = X²+14, D=−56, h(−56)=4 (S2=−224); p=23: f2 = X²+46, D=−184, h(−184)=4
(S2=−736). ВНИМАНИЕ: план (OCTAL_CONDUIT_PLAN.md §1.4) для p=7 указывал h=2 — это
опечатка; численно (Дирихле-сумма и приведённые формы) h(−56) = 4 = h(−14)
(проверено скриптом 2026-09-11).

ЗАЗЕМЛЕНИЕ (доказано здесь):
  §0 арифметика 2p (бесквадратность через кирпич), p нечётно;
  §1 f2 = X² + 2p над ℚ/ℤ, неприводимость (2p > 0), K2P = AdjoinRoot f2,
     ω = корень, ω² = −2p, σ: ω ↦ −ω, следы tr 1 = 2, tr ω = 0, tr ω² = −4p,
     форма нормы N(a+bω) = a² + 2p·b²;
  §2 ЦЕЛОСТЬ: ω цел (монический f2Z ∈ ℤ[X]); СПУСК координат любого целого элемента
     в базисе (1, ω) до ℤ — `integral_basis_coord`: (x+σx)/2 = u ∈ ½ℤ,
     (x−σx) = 2vω, 2v ∈ ℤ через `QuadGeneric.int_of_sqfree_mul_sq_int` (m = 2p),
     затем 2-адический ПАРИТЕТ через норму N = u² + 2pv² ∈ ℤ: 4N = T² + 2p·t²
     (T = 2u, t = 2v) ⟹ t и T чётны (`parity_step`, ZMod 4/ZMod 2);
  §3 ДИСКРИМИНАНТ: discr ℚ-базиса (1, ω) = −8p; условная теорема
     `discr_field_of_obasis` (ℤ-базис ⟹ NumberField.discr K2P = −8p);
  §4 ЦЕЛИ: `ground_goal_obasis`, `ground_goal_ringOfIntegers`, `ground_goal_discr`,
     `ground_goal_qr` (файл k2p_qr), `ground_goal_ramified_two` / `ground_goal_ramified_p`
     (k2p_kd: РАЗВЕТВЛЕНЫ 2 и p — новое по сравнению с K5p!), `ground_goal_split`,
     главная цель конвейера `main_goal`;
  §5 витрины p = 3, 7 (исправление h=4!), 23.

СЛЕДУЮЩИЕ ФАЙЛЫ K2p-КОНВЕЙЕРА (план §2.4):
  `k2p_qr` — root f2 mod q ⟺ χ_{−8p}(q) = 1 (q ∉ {2, p}); χ_{−8p}(q) = χ₈(q)·(q/p);
      разветвления: q = 2 и q = p (двойной корень x = 0; χ = 0 на чётных и на p);
  `k2p_kd` — 𝓞 = ℤ[ω], разветвлены 2 и p: 2𝓞 = 𝔭₂², p𝓞 = 𝔭_p²;
  `k2p_basis_close` — obasis, finrank = 2, |𝓞/q𝓞| = q², формы идеалов;
  `k2p_identity` — мультипликативность `chi2p`, coeff-identity;
  `k2p_final` — геометрия (residue = πh/√(8p), discr = −8p), hMinus2P,
      сборка `classNumber K2P = −S2/(8p)`, S2 = Σ_{a<8p} χ_{−8p}(a)·a;
  аналитика (модуль 8p, чётный) — надстройка над `glueM` (χ обнуляется на чётных);
  `k2p_full_close` — 🎯 `main_goal` + витрины (h(−24)=2, h(−56)=4, h(−184)=4).

0 sorry/axiom/admit/unsafe. Всё параметрически по p; гипотезы [Fact p.Prime],
[Fact (p % 4 = 3)].
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Polynomial NumberField
open Polynomial

namespace K2pGround

/-- χ_{−8p}(a) = χ₈(a)·(a/p) — характер Кронекера (−8p/·). Значения: 0 на чётных a
и на a ≡ 0 mod p; для нечётных a: (−8p/a) = (2/a)·(a/p) (квадратичная взаимность,
p ≡ 3 mod 4); для a ≥ 1 эта функция задаёт характер Дирихле mod 8p, а S2(p) =
Σ_{a<8p} χ_{−8p}(a)·a — числитель формулы Дирихле h(−8p) = −S2/(8p)
(ср. `K5pGround.chi5p`: χ_{−5p} = (·/5)(·/p)). -/
def chi2p (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  ZMod.χ₈ a * legendreSym p a

-- =====================================================================
-- §0. АРИФМЕТИКА ПАРАМЕТРА: 2p БЕСКВАДРАТНО, p НЕЧЁТНО
-- =====================================================================

/-- p ≡ 3 (mod 4) ⟹ p нечётно. -/
lemma p_odd_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p % 2 = 1 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≠ 2. -/
lemma p_ne_two_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p ≠ 2 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≥ 3. -/
lemma p_ge_three_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : 3 ≤ p := by omega

/-- 2 взаимно просто с p (p нечётно). -/
lemma coprime_two_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) : Nat.Coprime 2 p := by
  rw [(show Nat.Prime 2 by norm_num).coprime_iff_not_dvd]
  intro h2
  have hp2 : p = 2 :=
    (Nat.Prime.dvd_iff_eq (p := p) (a := 2) (Fact.out : p.Prime) (by norm_num)).mp h2
  rw [hp2] at hp3
  norm_num at hp3

/-- 2p БЕСКВАДРАТНО (2 и p — различные простые): вход общего кирпича спуска
`QuadGeneric.int_of_sqfree_mul_sq_int` (m = 2p; в k5p-конвейере m = 5p). -/
lemma squarefree_two_mul_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    Squarefree (2 * p) :=
  (Nat.squarefree_mul (coprime_two_p hp3)).mpr
    ⟨(show Nat.Prime 2 by norm_num).squarefree, (Fact.out : p.Prime).squarefree⟩

-- =====================================================================
-- §1. f2 = X² + 2p, ПОЛЕ K2P = ℚ(ω), ω² = −2p, σ: ω ↦ −ω, НОРМА
-- (instance-free ядро с явным параметром p)
-- =====================================================================

/-- f2 = X² + 2p : ℚ[X] — минимальный многочлен ω = √−2p (шаблон T2 плана §2.2;
в отличие от T1 здесь НЕТ члена −X). -/
def f2 (p : ℕ) : ℚ[X] := X ^ 2 + C (2 * (p : ℚ))

/-- f2Z = X² + 2p : ℤ[X] — монический целый многочлен (для целости ω). -/
def f2Z (p : ℕ) : ℤ[X] := X ^ 2 + C (((2 * p : ℕ)) : ℤ)

lemma natDegree_quadZ_plus (c : ℤ) : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
  · simpa using (Polynomial.natDegree_X_pow (R := ℤ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f2Z_natDegree (p : ℕ) : (f2Z p).natDegree = 2 :=
  natDegree_quadZ_plus (((2 * p : ℕ)) : ℤ)

/-- f2Z моничен (старший коэффициент 1). -/
lemma f2Z_monic (p : ℕ) : (f2Z p).Monic := by
  unfold Monic leadingCoeff
  rw [f2Z_natDegree]
  simp [f2Z, coeff_X_pow]

lemma f2_natDegree (p : ℕ) : (f2 p).natDegree = 2 := by
  unfold f2
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (2 * (p : ℚ)))]
  · simpa using (Polynomial.natDegree_X_pow (R := ℚ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f2_monic (p : ℕ) : (f2 p).Monic := by
  unfold Monic leadingCoeff
  rw [f2_natDegree]
  simp [f2, coeff_X_pow]

lemma f2_ne_zero (p : ℕ) : f2 p ≠ 0 := by
  intro h
  have hnd := f2_natDegree p
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

/-- f2 — «чистый» X² + c: nextCoeff = 0 (tr ω = 0). -/
lemma f2_nextCoeff (p : ℕ) : (f2 p).nextCoeff = 0 := by
  rw [Polynomial.nextCoeff, f2_natDegree]
  norm_num
  simp [f2]

/-- НЕПРИВОДИМОСТЬ X² + c над ℚ при c > 0 (корень x даёт x² = −c < 0;
обобщение `QuadGeneric.fQ_irreducible_of_one_le` на шаблон T2). -/
theorem irreducible_quad_plus {c : ℚ} (hc : 0 < c) :
    Irreducible (X ^ 2 + C c : ℚ[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
    · simpa using (Polynomial.natDegree_X_pow (R := ℚ) (n := 2))
    · rw [Polynomial.natDegree_C]
      norm_num
  · intro x hx
    have h0 : x ^ 2 + c = 0 := by
      simpa using (IsRoot.def.mp hx)
    linarith [sq_nonneg x]

/-- НЕПРИВОДИМОСТЬ f2 = X² + 2p над ℚ (2p > 0). -/
theorem f2_irreducible {p : ℕ} [Fact p.Prime] : Irreducible (f2 p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hc : (0 : ℚ) < 2 * (p : ℚ) := by
    have h : (0 : ℕ) < 2 * p := by omega
    exact_mod_cast h
  exact irreducible_quad_plus hc

/-- Экземпляр `Fact (Irreducible (f2 p))`: даёт `Field (K2P p)`,
`NumberField (K2P p)`, `IsDedekindDomain (𝓞 (K2P p))`. -/
instance k2pIrred {p : ℕ} [Fact p.Prime] : Fact (Irreducible (f2 p)) :=
  ⟨f2_irreducible⟩

/-- K2P p = ℚ(ω) = AdjoinRoot f2 — квадратичное поле ℚ(√−2p). -/
abbrev K2P (p : ℕ) : Type := AdjoinRoot (f2 p)

/-- ω = √−2p — корень f2 в K2P; ω² = −2p. -/
def omegaK2 (p : ℕ) : K2P p := AdjoinRoot.root (f2 p)

/-- Ключевое соотношение: ω² + 2p = 0 (в K2P). -/
lemma omegaK2_sq_add (p : ℕ) :
    omegaK2 p ^ 2 + algebraMap ℚ (K2P p) (2 * (p : ℚ)) = 0 := by
  have hcm : algebraMap ℚ (K2P p) (2 * (p : ℚ)) =
      AdjoinRoot.mk (f2 p) (C (2 * (p : ℚ))) := rfl
  rw [hcm]
  change AdjoinRoot.mk (f2 p) X ^ 2 + AdjoinRoot.mk (f2 p) (C (2 * (p : ℚ))) = 0
  rw [← map_pow (AdjoinRoot.mk (f2 p)) X 2, ← map_add]
  exact AdjoinRoot.mk_self

/-- ω² = −2p. -/
lemma omegaK2_sq (p : ℕ) :
    omegaK2 p ^ 2 = algebraMap ℚ (K2P p) (-(2 * (p : ℚ))) := by
  rw [show algebraMap ℚ (K2P p) (-(2 * (p : ℚ))) =
      -algebraMap ℚ (K2P p) (2 * (p : ℚ)) by rw [map_neg]]
  rw [eq_neg_iff_add_eq_zero]
  exact omegaK2_sq_add p

/-- КАСТ-леммы: коэффициенты (c : ℕ) как элементы K2P. -/
lemma coeff_cast_eq (p : ℕ) (c : ℕ) :
    (algebraMap ℤ (K2P p) (c : ℤ)) = algebraMap ℚ (K2P p) (c : ℚ) := by
  norm_num

lemma natCast_eq_ratCast (p : ℕ) (c : ℕ) :
    (algebraMap ℚ (K2P p) (c : ℚ)) = (c : K2P p) := by
  norm_num

/-- ω² + (2p : K2P) = 0 — нат-каст форма (для целости ω). -/
lemma omegaK2_sq_add_nat (p : ℕ) :
    omegaK2 p ^ 2 + ((2 * p : ℕ) : K2P p) = 0 := by
  have h : algebraMap ℚ (K2P p) (2 * (p : ℚ)) = ((2 * p : ℕ) : K2P p) := by
    rw [show (2 * (p : ℚ)) = ((2 * p : ℕ) : ℚ) by push_cast; ring]
    exact natCast_eq_ratCast p (2 * p)
  rw [← h]
  exact omegaK2_sq_add p

/-- ω цел над ℤ (корень монического f2Z = X² + 2p ∈ ℤ[X]). -/
lemma omegaK2_isIntegral (p : ℕ) : IsIntegral ℤ (omegaK2 p : K2P p) := by
  refine ⟨f2Z p, f2Z_monic p, ?_⟩
  show (f2Z p).eval₂ (algebraMap ℤ (K2P p)) (omegaK2 p) = 0
  show (X ^ 2 + C (((2 * p : ℕ)) : ℤ)).eval₂ (algebraMap ℤ (K2P p)) (omegaK2 p) = 0
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show algebraMap ℤ (K2P p) (((2 * p : ℕ)) : ℤ) = ((2 * p : ℕ) : K2P p) by
    rw [coeff_cast_eq p (2 * p), natCast_eq_ratCast p (2 * p)]]
  exact omegaK2_sq_add_nat p

/-- σ: ω ↦ −ω — нетривиальный автоморфизм K2P (комплексное сопряжение в ℚ(√−2p));
условие подъёма: f2(−ω) = ω² + 2p = 0. -/
lemma sigmaRootCondition (p : ℕ) :
    (f2 p).eval₂ (algebraMap ℚ (K2P p)) (-omegaK2 p) = 0 := by
  show (X ^ 2 + C (2 * (p : ℚ))).eval₂ (algebraMap ℚ (K2P p)) (-omegaK2 p) = 0
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show (-omegaK2 p) ^ 2 = omegaK2 p ^ 2 by ring]
  exact omegaK2_sq_add p

/-- σ: кольцевой гомоморфизм K2P с σ(ω) = −ω. -/
noncomputable def sigmaK2 (p : ℕ) : K2P p →+* K2P p :=
  AdjoinRoot.lift (algebraMap ℚ (K2P p)) (-omegaK2 p) (sigmaRootCondition p)

@[simp] lemma sigmaK2_omega (p : ℕ) : sigmaK2 p (omegaK2 p) = -omegaK2 p := by
  simp only [sigmaK2, omegaK2]
  exact AdjoinRoot.lift_root (h := sigmaRootCondition p)

/-- σ — инволюция на ω (σ(σ(ω)) = ω). -/
lemma sigmaK2_sq_omega (p : ℕ) : sigmaK2 p (sigmaK2 p (omegaK2 p)) = omegaK2 p := by
  rw [sigmaK2_omega, map_neg, sigmaK2_omega, neg_neg]

/-- `of` совпадает с `algebraMap` (rfl-равенство из `AdjoinRoot.algebraMap_eq`). -/
lemma of_eq_algebraMap (p : ℕ) :
    AdjoinRoot.of (f2 p) = algebraMap ℚ (K2P p) :=
  (AdjoinRoot.algebraMap_eq (f := f2 p)).symm

/-- σ фиксирует ℚ. -/
lemma sigmaK2_algebraMap (p : ℕ) (q : ℚ) :
    sigmaK2 p (algebraMap ℚ (K2P p) q) = algebraMap ℚ (K2P p) q := by
  have h := AdjoinRoot.lift_of (f := f2 p) (i := algebraMap ℚ (K2P p))
      (a := -omegaK2 p) (h := sigmaRootCondition p) (x := q)
  simpa only [sigmaK2, of_eq_algebraMap p] using h

/-- σ ℚ-полулинеен (совместим с ℚ-скалярами). -/
lemma sigmaK2_smul (p : ℕ) (q : ℚ) (x : K2P p) :
    sigmaK2 p (q • x) = q • sigmaK2 p x := by
  simp only [Algebra.smul_def, map_mul, sigmaK2_algebraMap]

/-- σ на координатах (a + bω): σ(a + bω) = a − bω. -/
lemma sigmaK2_coord (p : ℕ) (u v : ℚ) :
    sigmaK2 p (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) =
      algebraMap ℚ (K2P p) u - algebraMap ℚ (K2P p) v * omegaK2 p := by
  rw [map_add, map_mul, sigmaK2_algebraMap, sigmaK2_algebraMap, sigmaK2_omega]
  ring

/-- x + σ(x) = 2u для x = u + vω (след). -/
lemma add_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) +
        sigmaK2 p (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) =
      algebraMap ℚ (K2P p) (u + u) := by
  rw [sigmaK2_coord]
  simp only [map_add]
  ring

/-- x − σ(x) = 2vω для x = u + vω. -/
lemma sub_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) -
        sigmaK2 p (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) =
      algebraMap ℚ (K2P p) (v + v) * omegaK2 p := by
  rw [sigmaK2_coord]
  simp only [map_add]
  ring

/-- (6) ФОРМА НОРМЫ: (a + bω)·(a − bω) = a² + 2p·b² (проще, чем в T1:
нет среднего члена ab). -/
theorem norm_coord (p : ℕ) (a b : ℚ) :
    (algebraMap ℚ (K2P p) a + algebraMap ℚ (K2P p) b * omegaK2 p) *
        (algebraMap ℚ (K2P p) a - algebraMap ℚ (K2P p) b * omegaK2 p) =
      algebraMap ℚ (K2P p) (a ^ 2 + 2 * (p : ℚ) * b ^ 2) := by
  rw [show (algebraMap ℚ (K2P p) a + algebraMap ℚ (K2P p) b * omegaK2 p) *
        (algebraMap ℚ (K2P p) a - algebraMap ℚ (K2P p) b * omegaK2 p) =
      (algebraMap ℚ (K2P p) a) ^ 2 - (algebraMap ℚ (K2P p) b) ^ 2 * omegaK2 p ^ 2 by ring]
  rw [omegaK2_sq]
  rw [show (algebraMap ℚ (K2P p) a) ^ 2 = algebraMap ℚ (K2P p) (a ^ 2) by rw [← map_pow]]
  rw [show (algebraMap ℚ (K2P p) b) ^ 2 = algebraMap ℚ (K2P p) (b ^ 2) by rw [← map_pow]]
  rw [← map_mul, ← map_sub]
  congr 1
  ring

/-- (v·2)²·(−2p) = ((v+v)ω)² — квадрат «мнимой части». -/
lemma sq_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K2P p) (v + v) * omegaK2 p) ^ 2 =
      algebraMap ℚ (K2P p) ((v + v) ^ 2 * (-(2 * (p : ℚ)))) := by
  rw [show (algebraMap ℚ (K2P p) (v + v) * omegaK2 p) ^ 2 =
      (algebraMap ℚ (K2P p) (v + v)) ^ 2 * omegaK2 p ^ 2 by ring]
  rw [show (algebraMap ℚ (K2P p) (v + v)) ^ 2 =
      algebraMap ℚ (K2P p) ((v + v) ^ 2) by rw [← map_pow]]
  rw [omegaK2_sq]
  rw [← map_mul]

/-- (v·2)·(−2p) = ((v+v)ω)·ω — произведение «мнимой части» и ω. -/
lemma mul_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K2P p) (v + v) * omegaK2 p) * omegaK2 p =
      algebraMap ℚ (K2P p) ((v + v) * (-(2 * (p : ℚ)))) := by
  calc (algebraMap ℚ (K2P p) (v + v) * omegaK2 p) * omegaK2 p
      = algebraMap ℚ (K2P p) (v + v) * omegaK2 p ^ 2 := by ring
    _ = algebraMap ℚ (K2P p) (v + v) * algebraMap ℚ (K2P p) (-(2 * (p : ℚ))) := by
          rw [omegaK2_sq]
    _ = algebraMap ℚ (K2P p) ((v + v) * (-(2 * (p : ℚ)))) := by rw [← map_mul]

/-- ПАРИТЕТ (2-адический шаг спуска; НОВОЕ по сравнению с K5p-конвейером).
Из 4N = T² + 2p·t² при нечётном p следует чётность t и T:
в ZMod 4: если t нечётно, то T² ≡ −2p ≡ 2 (mod 4), но квадраты ≡ 0, 1 mod 4. -/
lemma not_four_dvd_sq_add_two (T : ℤ) : ¬ (4 : ℤ) ∣ T ^ 2 + 2 := by
  intro h
  have h43 : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
  obtain ⟨w, hw⟩ := h
  have h0 : ((T : ZMod 4)) ^ 2 + 2 = 0 := by
    have hc : ((T ^ 2 + 2 : ℤ) : ZMod 4) = 0 := by
      rw [hw]
      push_cast
      rw [show (4 : ZMod 4) = 0 from ZMod.natCast_self 4]
      ring
    simpa using hc
  rcases h43 (T : ZMod 4) with hs | hs
  · rw [hs] at h0
    revert h0
    decide
  · rw [hs] at h0
    revert h0
    decide

lemma parity_step {p T t N : ℤ} (hp : p % 2 = 1) (h : 4 * N = T ^ 2 + 2 * p * t ^ 2) :
    t % 2 = 0 ∧ T % 2 = 0 := by
  have hte : t % 2 = 0 := by
    by_contra hne
    have hodd : t % 2 = 1 := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q + 1 := ⟨t / 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    have hkey : T ^ 2 + 2 = 4 * (N - 2 * p * (q ^ 2 + q) - r) := by
      have ht2 : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      have hp2 : 2 * p = 4 * r + 2 := by rw [hr]; ring
      have hT : T ^ 2 = 4 * N - 2 * p * t ^ 2 := by linarith [h]
      rw [hT, ht2, hp2]
      ring
    exact not_four_dvd_sq_add_two T ⟨_, hkey⟩
  have hTe : T % 2 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q := ⟨t / 2, by omega⟩
    have hT : T ^ 2 = 4 * (N - 2 * p * q ^ 2) := by
      have ht2 : t ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
      have hT' : T ^ 2 = 4 * N - 2 * p * t ^ 2 := by linarith [h]
      rw [hT', ht2]
      ring
    have h2 : ((T : ZMod 2)) ^ 2 = 0 := by
      have hc : ((T ^ 2 : ℤ) : ZMod 2) = 0 := by
        rw [hT]
        push_cast
        rw [show (4 : ZMod 2) = 0 from ZMod.natCast_self 2]
        ring
      simpa using hc
    have hz2 : ∀ x : ZMod 2, x ^ 2 = x := by decide
    have hTz : (T : ZMod 2) = 0 := by rw [hz2] at h2; exact h2
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd T 2).mp hTz
    rw [hw]
    omega
  exact ⟨hte, hTe⟩

-- =====================================================================
-- §2. ЦЕЛОСТЬ ω И СПУСК 𝓞(K2p): [Fact p.Prime]
-- =====================================================================

variable {p : ℕ} [Fact p.Prime]

example : Field (K2P p) := inferInstance
example : NumberField (K2P p) := inferInstance

/-- ω как элемент кольца целых 𝓞(K2P). -/
def omegaK2_int (p : ℕ) [Fact p.Prime] : 𝓞 (K2P p) :=
  ⟨omegaK2 p, omegaK2_isIntegral p⟩

@[simp] lemma coe_omegaK2_int : (omegaK2_int p : K2P p) = omegaK2 p := rfl

/-- [K2P : ℚ] = 2. -/
lemma finrank_K2P : Module.finrank ℚ (K2P p) = 2 := by
  change Module.finrank ℚ (AdjoinRoot (f2 p)) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p))]
  rw [AdjoinRoot.powerBasis_dim]
  exact f2_natDegree p

/-- minpoly ℚ ω = f2 = X² + 2p. -/
lemma minpoly_omegaK2 : minpoly ℚ (omegaK2 p) = f2 p := by
  have hgen : omegaK2 p = (AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p)).gen := by
    simp [omegaK2]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f2 p) (f2_monic p)

/-- tr 1 = 2. -/
lemma trace_one_K2 : Algebra.trace ℚ (K2P p) (1 : K2P p) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K2P p) (x := (1 : ℚ))
  rw [show algebraMap ℚ (K2P p) (1 : ℚ) = (1 : K2P p) by simp] at h
  rw [finrank_K2P] at h
  norm_num at h
  exact h

/-- tr ω = 0 (nextCoeff f2 = 0; ключевое отличие от T1, где tr ω = 1). -/
lemma trace_omegaK2 : Algebra.trace ℚ (K2P p) (omegaK2 p) = 0 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p)).gen = omegaK2 p := by
    simp [omegaK2]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K2P p)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p))
  rw [hgen] at ht
  calc Algebra.trace ℚ (K2P p) (omegaK2 p) = -(minpoly ℚ (omegaK2 p)).nextCoeff := ht
    _ = -(f2 p).nextCoeff := by rw [minpoly_omegaK2]
    _ = 0 := by rw [f2_nextCoeff]; norm_num

/-- tr ω² = −4p (ω² = −2p ⟹ след = −2·(2p)). -/
lemma trace_omegaK2_sq :
    Algebra.trace ℚ (K2P p) (omegaK2 p ^ 2) = -(((4 * p : ℕ)) : ℚ) := by
  have htr_c : Algebra.trace ℚ (K2P p) (algebraMap ℚ (K2P p) (2 * (p : ℚ))) =
      (((4 * p : ℕ)) : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K2P p) (x := (2 * (p : ℚ)))
    rw [finrank_K2P] at h
    have h2 : Algebra.trace ℚ (K2P p) (algebraMap ℚ (K2P p) (2 * (p : ℚ))) =
        2 * (2 * (p : ℚ)) := by simpa using h
    rw [h2]
    push_cast
    ring
  have hsq : omegaK2 p ^ 2 = -(algebraMap ℚ (K2P p) (2 * (p : ℚ))) := by
    rw [omegaK2_sq]
    exact map_neg (algebraMap ℚ (K2P p)) (2 * (p : ℚ))
  calc Algebra.trace ℚ (K2P p) (omegaK2 p ^ 2)
      = Algebra.trace ℚ (K2P p) (-(algebraMap ℚ (K2P p) (2 * (p : ℚ)))) := by rw [hsq]
    _ = -Algebra.trace ℚ (K2P p) (algebraMap ℚ (K2P p) (2 * (p : ℚ))) := by
          exact map_neg (Algebra.trace ℚ (K2P p)) (algebraMap ℚ (K2P p) (2 * (p : ℚ)))
    _ = -(((4 * p : ℕ)) : ℚ) := by rw [htr_c]

/-- Представление любого элемента K2P в ℚ-базисе (1, ω). -/
lemma coord_two (z : K2P p) :
    ∃ u v : ℚ, z = algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p := by
  let pb : PowerBasis ℚ (K2P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f2 p) (f2_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f2 p) (f2_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f2_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K2P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K2P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK2 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f2 p) = omegaK2 p
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K2P p) + b.repr z 1 • omegaK2 p := by rw [hb0, hb1]
    _ = algebraMap ℚ (K2P p) (b.repr z 0) +
          algebraMap ℚ (K2P p) (b.repr z 1) * omegaK2 p := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one]
          rfl

/-- Рациональное, целое над ℤ, — целое (теорема о целых корнях монического многочлена). -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨q, hq, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hq hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- Спуск целости из K2P в ℚ. -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K2P p) x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ (K2P p)) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ (K2P p) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K2P p) = 0 := by
      have h1 := congrArg (algebraMap ℚ (K2P p)) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ (K2P p)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (K2P p) := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ (K2P p) (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ (K2P p)) (algebraMap ℚ (K2P p) x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- Рациональное из K2P, целое над ℤ, — целое. -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K2P p) x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- Целое число цело над ℤ как рациональное. -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- Элемент 𝓞 для целого коэффициента. -/
def int_elem (k : ℤ) : 𝓞 (K2P p) :=
  ⟨algebraMap ℚ (K2P p) (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ (K2P p)) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) :
    (int_elem (p := p) k : K2P p) = algebraMap ℚ (K2P p) (k : ℚ) := rfl

/-- ОБРАЗ ЦЕЛОГО ПОД σ ЦЕЛ. -/
def sigmaK2_int (y : 𝓞 (K2P p)) : 𝓞 (K2P p) :=
  ⟨sigmaK2 p (y : K2P p), map_isIntegral_int (f := sigmaK2 p) y.2⟩

@[simp] lemma coe_sigmaK2_int (y : 𝓞 (K2P p)) :
    (sigmaK2_int y : K2P p) = sigmaK2 p (y : K2P p) := rfl

/-- 1 как элемент 𝓞. -/
def Oe0 (p : ℕ) [Fact p.Prime] : 𝓞 (K2P p) :=
  ⟨(1 : K2P p), by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K2P p) (x := (1 : ℤ)))⟩

@[simp] lemma coe_Oe0 : (Oe0 p : K2P p) = 1 := rfl

/-- Дискриминант ℚ-базиса (1, ω): матрица следов [[2, 0], [0, −4p]], det = −8p
(в T1 det = 1−4c; здесь «чистое» −8p). -/
theorem discr_of_basis (b : Module.Basis (Fin 2) ℚ (K2P p))
    (hb0 : b 0 = (1 : K2P p)) (hb1 : b 1 = omegaK2 p) :
    Algebra.discr ℚ b = -(((8 * p : ℕ)) : ℚ) := by
  have h00 : Algebra.trace ℚ (K2P p) (b 0 * b 0) = 2 := by
    rw [hb0]
    simpa using trace_one_K2
  have h01 : Algebra.trace ℚ (K2P p) (b 0 * b 1) = 0 := by
    rw [hb0, hb1]
    simpa using trace_omegaK2
  have h10 : Algebra.trace ℚ (K2P p) (b 1 * b 0) = 0 := by
    rw [hb1, hb0]
    simpa using trace_omegaK2
  have h11 : Algebra.trace ℚ (K2P p) (b 1 * b 1) = -(((4 * p : ℕ)) : ℚ) := by
    rw [hb1]
    simpa [pow_two] using trace_omegaK2_sq
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [h00, h01, h10, h11]
  ring

/-- (5) ЕСЛИ (1, ω) — ℤ-базис 𝓞(K2p), ТО discr K2p = −8p (замыкание
`ground_goal_discr`): локализация ℤ-базиса в ℚ-базис + discr_of_basis. -/
theorem discr_field_of_obasis (b : Module.Basis (Fin 2) ℤ (𝓞 (K2P p)))
    (hb0 : (b 0 : K2P p) = 1) (hb1 : (b 1 : K2P p) = omegaK2 p) :
    NumberField.discr (K2P p) = -(((8 * p : ℕ)) : ℤ) := by
  let bQ' : Module.Basis (Fin 2) ℚ (K2P p) :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) (K2P p)
  have hbQ0 : bQ' 0 = (1 : K2P p) := by simpa [bQ', hb0]
  have hbQ1 : bQ' 1 = omegaK2 p := by simpa [bQ', hb1]
  have hdiscrQ : Algebra.discr ℚ bQ' = -(((8 * p : ℕ)) : ℚ) :=
    discr_of_basis bQ' hbQ0 hbQ1
  have hdiscrZ : Algebra.discr ℤ b = -(((8 * p : ℕ)) : ℤ) := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
        (Sₘ := K2P p) (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = ((-(((8 * p : ℕ)) : ℤ)) : ℚ) := by
      rw [hloc, hdiscrQ]
      push_cast
      ring
    exact Rat.intCast_injective hd
  exact (NumberField.discr_eq_discr (K2P p) b).symm.trans hdiscrZ

/-- 𝓞(K2p) дедекиндово (автоматически для числового поля). -/
theorem ringOfIntegers_isDedekind : IsDedekindDomain (𝓞 (K2P p)) := inferInstance

-- =====================================================================
-- §3. СПУСК (паритет) И ЦЕЛИ ЗАЗЕМЛЕНИЯ: [Fact (p % 4 = 3)]
-- =====================================================================

variable [Fact (p % 4 = 3)]

/-- СПУСК (2u ∈ ℤ): x + σx = 2u ∈ 𝓞 ∩ ℚ. -/
lemma two_u_integer_of_integral {x0 : 𝓞 (K2P p)} {u v : ℚ}
    (hz : (x0 : K2P p) = algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) :
    ∃ T : ℤ, (T : ℚ) = u + u := by
  let y0 : 𝓞 (K2P p) := x0 + sigmaK2_int x0
  have hy : (y0 : K2P p) = algebraMap ℚ (K2P p) (u + u) := by
    change (x0 : K2P p) + sigmaK2 p (x0 : K2P p) = algebraMap ℚ (K2P p) (u + u)
    rw [hz]
    exact add_sigma_coord p u v
  exact int_of_isIntegral_rat (by rw [← hy]; exact y0.2)

/-- СПУСК (2v ∈ ℤ): через ОБЩИЙ КИРПИЧ `QuadGeneric.int_of_sqfree_mul_sq_int`
с m = 2p (2p бесквадратно): из целости (x−σx)² и (x−σx)·ω получаем
(2p)·(v+v) ∈ ℤ и (2p)·(v+v)² ∈ ℤ ⟹ 2v ∈ ℤ. -/
lemma two_v_integer_of_integral {x0 : 𝓞 (K2P p)} {u v : ℚ}
    (hz : (x0 : K2P p) = algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) :
    ∃ t : ℤ, (t : ℚ) = v + v := by
  let y0 : 𝓞 (K2P p) := x0 - sigmaK2_int x0
  have hy : (y0 : K2P p) = algebraMap ℚ (K2P p) (v + v) * omegaK2 p := by
    change (x0 : K2P p) - sigmaK2 p (x0 : K2P p) = _
    rw [hz]
    exact sub_sigma_coord p u v
  have hsq : ((y0 * y0 : 𝓞 (K2P p)) : K2P p) =
      algebraMap ℚ (K2P p) ((v + v) ^ 2 * (-(2 * (p : ℚ)))) := by
    change (y0 : K2P p) * (y0 : K2P p) = _
    rw [hy]
    simpa [pow_two] using sq_coord p v
  have hmul : ((y0 * omegaK2_int p : 𝓞 (K2P p)) : K2P p) =
      algebraMap ℚ (K2P p) ((v + v) * (-(2 * (p : ℚ)))) := by
    change (y0 : K2P p) * omegaK2 p = _
    rw [hy]
    exact mul_coord p v
  have h1 : ∃ k : ℤ, (k : ℚ) = (((2 * p : ℕ)) : ℚ) * (v + v) := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K2P p) ((v + v) * (-(2 * (p : ℚ))))) := by
      rw [← hmul]
      exact (y0 * omegaK2_int p).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  have h2 : ∃ n : ℤ, (n : ℚ) = (((2 * p : ℕ)) : ℚ) * (v + v) ^ 2 := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K2P p) ((v + v) ^ 2 * (-(2 * (p : ℚ))))) := by
      rw [← hsq]
      exact (y0 * y0).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  exact QuadGeneric.int_of_sqfree_mul_sq_int
    (squarefree_two_mul_p (Fact.out : p % 4 = 3)) h1 h2

/-- ИТОГ СПУСКА: координаты x = u + vω целого элемента — целые:
u, v ∈ ½ℤ из следа и кирпича, затем паритет нормы N = u² + 2p·v² ∈ ℤ
даёт 4N = T² + 2p·t² (T = 2u, t = 2v) ⟹ t, T чётны. -/
lemma uv_integer_of_integral (x0 : 𝓞 (K2P p)) {u v : ℚ}
    (hz : (x0 : K2P p) = algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) :
    (∃ a : ℤ, (a : ℚ) = u) ∧ (∃ b : ℤ, (b : ℚ) = v) := by
  obtain ⟨T, hT⟩ := two_u_integer_of_integral (x0 := x0) hz
  obtain ⟨t, ht⟩ := two_v_integer_of_integral (x0 := x0) hz
  let z0 : 𝓞 (K2P p) := x0 * sigmaK2_int x0
  have hzN : (z0 : K2P p) =
      algebraMap ℚ (K2P p) (u ^ 2 + 2 * (p : ℚ) * v ^ 2) := by
    change (x0 : K2P p) * sigmaK2 p (x0 : K2P p) = _
    have hσ : sigmaK2 p (algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p) =
        algebraMap ℚ (K2P p) u - algebraMap ℚ (K2P p) v * omegaK2 p :=
      sigmaK2_coord p u v
    rw [hz, hσ]
    exact norm_coord p u v
  obtain ⟨N, hN⟩ := int_of_isIntegral_rat (x := u ^ 2 + 2 * (p : ℚ) * v ^ 2)
    (by rw [← hzN]; exact z0.2)
  have hT2 : (T : ℚ) = 2 * u := by rw [hT]; ring
  have ht2 : (t : ℚ) = 2 * v := by rw [ht]; ring
  have h4 : 4 * N = T ^ 2 + 2 * (p : ℤ) * t ^ 2 := by
    apply Rat.intCast_injective
    push_cast
    rw [hN, hT2, ht2]
    ring
  have hpz : (p : ℤ) % 2 = 1 := by
    have h := p_odd_of_mod_four (Fact.out : p % 4 = 3)
    omega
  obtain ⟨hte, hTe⟩ := parity_step (p := (p : ℤ)) hpz h4
  constructor
  · have hdvd : (2 : ℤ) ∣ T := ⟨T / 2, by omega⟩
    obtain ⟨a, ha⟩ := hdvd
    refine ⟨a, ?_⟩
    have h2 : (T : ℚ) = 2 * (a : ℚ) := by rw [ha]; push_cast; ring
    linarith
  · have hdvd : (2 : ℤ) ∣ t := ⟨t / 2, by omega⟩
    obtain ⟨b, hb⟩ := hdvd
    refine ⟨b, ?_⟩
    have h2 : (t : ℚ) = 2 * (b : ℚ) := by rw [hb]; push_cast; ring
    linarith

/-- (4) ИТОГ СПУСКА: каждый целый элемент 𝓞(K2P) имеет координаты a + b·ω, a,b ∈ ℤ.
(Ключевое отличие спуска K2p от K5p: дополнительный 2-адический шаг паритета;
для D ≡ 0 mod 4 полуцелые координаты не дают целых элементов.) -/
lemma integral_basis_coord (x0 : 𝓞 (K2P p)) : ∃ a b : ℤ,
    (x0 : K2P p) = algebraMap ℚ (K2P p) (a : ℚ) +
      algebraMap ℚ (K2P p) (b : ℚ) * omegaK2 p := by
  rcases coord_two (x0 : K2P p) with ⟨u, v, hz⟩
  rcases uv_integer_of_integral (x0 := x0) hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : algebraMap ℚ (K2P p) u + algebraMap ℚ (K2P p) v * omegaK2 p =
      algebraMap ℚ (K2P p) ↑a + algebraMap ℚ (K2P p) ↑b * omegaK2 p := by
    rw [← ha, ← hb]
  exact hz'

-- ---------------------------------------------------------------------
-- §3b. ЦЕЛИ ЗАЗЕМЛЕНИЯ И ЦЕЛИ СЛЕДУЮЩИХ ФАЙЛОВ
-- ---------------------------------------------------------------------

/-- ЦЕЛЬ (k2p_kd/full_close): (1, ω) — ℤ-базис 𝓞(K2p), т.е. 𝓞 = ℤ[ω] (максимальный
порядок БЕЗ сдвига: discr ℤ[ω] = −8p — фундаментальный дискриминант, т.к.
−8p ≡ 8 (mod 32)). Отсутствующий шаг — линейная независимость (1, ω) над ℤ
(та же ситуация, что в param_ground/k5p_ground: общей теоремы «бесквадратный
discr minpoly ⟹ 𝓞 = ℤ[α]» в mathlib @5aedf732 нет). -/
def ground_goal_obasis : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (K2P p)),
    (b 0 : K2P p) = 1 ∧ (b 1 : K2P p) = omegaK2 p

/-- ЦЕЛЬ: 𝓞(K2p) = ℤ[ω] (минимальный многочлен ω: f2 = X² + 2p). -/
def ground_goal_ringOfIntegers : Prop :=
  Algebra.adjoin ℤ ({omegaK2_int p} : Set (𝓞 (K2P p))) = ⊤

/-- ЦЕЛЬ (фундаментальный дискриминант): NumberField.discr K2P = −8p
(−8p ≡ 8 mod 32 — фундаментальный; h(−2p) в статье = h(−8p)). -/
def ground_goal_discr : Prop :=
  NumberField.discr (K2P p) = -(((8 * p : ℕ)) : ℤ)

/-- ЦЕЛЬ k2p_qr (критерий Кронекера–Лежандра): для простого q ∉ {2, p}
f2 имеет корень mod q ⟺ χ_{−8p}(q) = χ₈(q)·(q/p) = `chi2p` p q = 1.
q = 2 и q = p — РАЗВЕТВЛЕНЫ (единственный двойной корень x = 0; χ(2) = χ(p) = 0);
в отличие от K5p здесь q = 2 выпадает из области критерия (c₂ = 2p чётно —
X² + 2p ≡ X² mod 2, а χ₈(2) = 0). План §2.4. -/
def ground_goal_qr (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ p →
    ((∃ r : ZMod q, (f2Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      chi2p p (q : ℤ) = 1)

/-- ЦЕЛЬ k2p_kd: 2 РАЗВЕТВЛЕНО (D = −8p чётно!): 2·𝓞 = 𝔭₂².
НОВОЕ по сравнению с K5p (там разветвлены 5 и p). -/
def ground_goal_ramified_two : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K2P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((2 : ℤ) : 𝓞 (K2P p))} : Set (𝓞 (K2P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k2p_kd: p разветвлено: p·𝓞 = 𝔭_p² (f2 mod p = X², корень x = 0). -/
def ground_goal_ramified_p : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K2P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K2P p))} : Set (𝓞 (K2P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k2p_kd (split): при χ_{−8p}(q) = 1 простые q ∉ {2, p} расщепляются:
q·𝓞 = 𝔮₁𝔮₂. Двойственная цель inert — χ = −1, q·𝓞 простое. -/
def ground_goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ p → chi2p p (q : ℤ) = 1 →
    ∃ 𝔮₁ 𝔮₂ : Ideal (𝓞 (K2P p)), 𝔮₁.IsPrime ∧ 𝔮₂.IsPrime ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K2P p))} : Set (𝓞 (K2P p)))) = 𝔮₁ * 𝔮₂

/-- ГЛАВНАЯ ЦЕЛЬ K2p-конвейера (k2p_full_close, план §1.4): для всех простых
p ≡ 3 (mod 4) число классов h(−2p) = h(−8p) = classNumber (K2P p) вычисляется
суммой Дирихле hMinus2P p = −S2(p)/(8p), S2(p) = Σ_{a < 8p} χ_{−8p}(a)·a
(аналог `ParamFullClose.main_theorem` / `K5pGround.main_goal`). -/
def main_goal (hMinus2P : ℕ → ℚ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)],
    (NumberField.classNumber (K2P p) : ℚ) = hMinus2P p

end K2pGround

-- =====================================================================
-- §5. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 3, 7, 23) И СВЕРКИ
-- =====================================================================

namespace K2pGround

/-- Витрина p = 3: f2 = X² + 6, дискриминант 0 − 4·6 = −24 (h(−24) = 2, S2 = −48). -/
example : f2 3 = X ^ 2 + C (6 : ℚ) := by norm_num [f2]

/-- Витрина p = 7: f2 = X² + 14, дискриминант −56 (h(−56) = 4 = h(−14); S2 = −224;
ПОПРАВКА к плану §1.4, где для p = 7 указано h = 2 — численно h(−56) = 4). -/
example : f2 7 = X ^ 2 + C (14 : ℚ) := by norm_num [f2]

/-- Витрина p = 23: f2 = X² + 46, дискриминант −184 (h(−184) = 4; S2 = −736). -/
example : f2 23 = X ^ 2 + C (46 : ℚ) := by norm_num [f2]

/-- Численные дискриминанты: −4·(2p) = −8p для p = 3, 7, 23. -/
example : (0 : ℚ) - 4 * (2 * ((3 : ℕ) : ℚ)) = -24 := by norm_num
example : (0 : ℚ) - 4 * (2 * ((7 : ℕ) : ℚ)) = -56 := by norm_num
example : (0 : ℚ) - 4 * (2 * ((23 : ℕ) : ℚ)) = -184 := by norm_num

/-- −8p ≡ 8 (mod 32) — фундаментальность дискриминанта (p ≡ 3 mod 4). -/
example : (-8 * 3) % 32 = 8 := by norm_num
example : (-8 * 7) % 32 = 8 := by norm_num
example : (-8 * 23) % 32 = 8 := by norm_num

/-- 2p бесквадратно: p = 3, 7, 23 (вход спуска через кирпич `int_of_sqfree_mul_sq_int`). -/
example : Squarefree (2 * 3) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact squarefree_two_mul_p (p := 3) (by norm_num)
example : Squarefree (2 * 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact squarefree_two_mul_p (p := 7) (by norm_num)
example : Squarefree (2 * 23) := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact squarefree_two_mul_p (p := 23) (by norm_num)

/-- p = 7: f2 неприводим над ℚ (инстанс `irreducible_quad_plus`). -/
example : Irreducible (f2 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact f2_irreducible

/-- χ_{−8p} численно: p = 7, q = 3: χ₈(3)·(3/7) = (−1)·(−1) = 1. -/
example : @chi2p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 3 = 1 := by
  norm_num [chi2p]

/-- χ_{−8p} численно: p = 3, q = 2: χ₈(2) = 0 (модуль 8p чётный ⟹ χ(2) = 0). -/
example : @chi2p 3 (show Fact (Nat.Prime 3) from ⟨by norm_num⟩) 2 = 0 := by
  norm_num [chi2p]

/-- χ_{−8p} численно: p = 23, q = 3: χ₈(3)·(3/23) = (−1)·(3/23) = −1. -/
example : @chi2p 23 (show Fact (Nat.Prime 23) from ⟨by norm_num⟩) 3 = -1 := by
  norm_num [chi2p]

/-- χ_{−8p} численно: p = 19, q = 3: χ₈(3)·(3/19) = (−1)·(−1) = 1. -/
example : @chi2p 19 (show Fact (Nat.Prime 19) from ⟨by norm_num⟩) 3 = 1 := by
  norm_num [chi2p]

/-- Коллизия-контроль: 2p ≡ 2 (mod 4) для p ≡ 3 (mod 4) (числа 3, 7, 23). -/
example : (2 * 3) % 4 = 2 := by norm_num
example : (2 * 7) % 4 = 2 := by norm_num
example : (2 * 23) % 4 = 2 := by norm_num

end K2pGround
