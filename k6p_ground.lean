import quad_generic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# k6p_ground.lean — ЗАЗЕМЛЕНИЕ K6p = ℚ(√−6p) (конвейер h(−6p) = h(−24p); решение разведки K3P6-SCOUT)

Первый файл K6p-конвейера (решение `ath/research/k3p6_recon.md`, §4.1: K6p
униформен для всех простых p ≠ 2, 3, шаблон T2). Формула Дирихле-Гирстмайра:
h(−6p) = h(−24p) = −S6(p)/(24p), S6(p) = Σ_{a < 24p} χ_{−24p}(a)·a.

## Поле и кольцо целых

Для простого p ∉ {2,3}: d = −6p ≡ 2 (mod 4) ⟹ фундаментальный дискриминант
D = 4d = −24p = 4·(−6p) с −6p ≡ 2 (mod 4) бесквадратным (6p = 2·3·p бесквадратно);
кольцо целых 𝓞(K6p) = ℤ[ω], ω = √−6p, ω² = −6p; мин. многочлен f6 = X² + 6p;
следы tr 1 = 2, tr ω = 0, tr ω² = −12p ⟹ discr базиса (1, ω) = det [[2,0],[0,−12p]]
= −24p (фундаментальный). Норма N(a+bω) = a² + 6p·b², 4N = (2a)² + 6p·(2b)².

K6p — прямое продолжение T2-линии k2p (2p ↦ 6p): спуск целости — дословный порт
k2p_ground (шаг чётности 6p ≡ 2 mod 4 идентичен 2p ≡ 2 mod 4), НО добавлено
третье разветвлённое простое 3 и исключение p = 3 (6p = 18 не бесквадратно;
+ ℤ[√−18] ≠ 𝓞(ℚ(√−2))). Разветвлены 2, 3 и p (D = −24p = (−8)·3·p).

## Характер

χ_{−24p}(a) = χ₄(a)·χ₈(a)·(a/3)·(a/p) = χ_{−8}(a)·(a/3)·(a/p) — характер Кронекера
(−24p/·). Множитель χ₄ обязателен (p ≡ 3 mod 4; ловушка §2.3 разведки).

## ЗАЗЕМЛЕНИЕ (доказано здесь)

  §0 арифметика 6p: бесквадратность (p ≠ 3), p нечётно, НОД(6, p) = 1;
  §1 f6 = X² + 6p над ℚ/ℤ, неприводимость (6p > 0), K6P = AdjoinRoot f6,
     ω = корень, ω² = −6p, σ: ω ↦ −ω, следы tr 1 = 2, tr ω = 0, tr ω² = −12p,
     форма нормы N(a+bω) = a² + 6p·b²;
  §2 ЦЕЛОСТЬ: ω цел (монический f6Z ∈ ℤ[X]); СПУСК координат любого целого
     элемента в базисе (1, ω) до ℤ — `integral_basis_coord` (p ≠ 3):
     (x+σx)/2 = u ∈ ½ℤ, (x−σx) = 2vω, 2v ∈ ℤ через `QuadGeneric.
     int_of_sqfree_mul_sq_int` (m = 6p, 6p бесквадратно при p ≠ 3), затем
     2-адический ПАРИТЕТ через норму N = u² + 6pv² ∈ ℤ: 4N = T² + 6p·t²
     (T = 2u, t = 2v) ⟹ t и T чётны (`parity_step`, ZMod 4 / ZMod 2);
  §3 ДИСКРИМИНАНТ: discr ℚ-базиса (1, ω) = −24p; условная теорема
     `discr_field_of_obasis` (ℤ-базис ⟹ NumberField.discr K6P = −24p);
  §4 ЦЕЛИ: `ground_goal_obasis`, `ground_goal_ringOfIntegers`, `ground_goal_discr`,
     `ground_goal_qr` (файл k6p_qr: q ∉ {2,3,p}), `ground_goal_ramified_two` /
     `ground_goal_ramified_three` / `ground_goal_ramified_p` (k6p_kd: ТРИ
     разветвлённых — новое по сравнению с k2p!), `ground_goal_split`,
     главная цель конвейера `main_goal`;
  §5 витрины p = 7, 11, 23 (f6, дискриминанты, χ_{−24p} численно, бесквадратность).

СЛЕДУЮЩИЕ ФАЙЛЫ K6p-КОНВЕЙЕРА (`k3p6_recon.md` §5):
  `k6p_qr` — root f6 mod q ⟺ χ_{−24p}(q) = 1 (q ∉ {2,3,p}); χ_{−24p}(q) =
      χ₄(q)χ₈(q)(q/3)(q/p); разветвления q = 2, 3, p (двойной корень x = 0);
  `k6p_kd` — 𝓞 = ℤ[ω], разветвлены 2, 3, p: 2𝓞 = 𝔭₂², 3𝓞 = 𝔭₃², p𝓞 = 𝔭_p²;
  `k6p_basis_close` — obasis, finrank = 2, |𝓞/q𝓞| = q², формы идеалов;
  `k6p_identity` — мультипликативность `chi6p`, coeff-identity;
  `k6p_power` — инстанс generic UFD-слоя `ParamPower.PowerCoeff`;
  `k6p_final` — геометрия (residue = πh/√(24p), discr = −24p), hMinus6P,
      сборка `classNumber K6P = −S6/(24p)`; аналитика модуля 24p = 8·3·p
      («слой тройки»: τ(χ₃) = i√3, τ(χ_{−8}) = i√8, двойной CRT) — k3p6_recon §2.4–2.5;
  `k6p_full_close` — 🎯 `main_goal` + витрины (h(−168)=4, h(−264)=8, h(−456)=8).

0 sorry/axiom/admit/unsafe. Всё параметрически по p; гипотезы [Fact p.Prime],
[Fact (p % 4 = 3)] и p ≠ 3 (в спуске и целях характера). p = 3 исключён:
6p = 18 не бесквадратно (то же у будущего K3p).
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Polynomial NumberField
open Polynomial

namespace K6pGround

/-- χ_{−24p}(a) = χ₄(a)·χ₈(a)·(a/3)·(a/p) — характер Кронекера (−24p/·).
Значения: 0 на чётных a, на a ≡ 0 mod 3 и на a ≡ 0 mod p; для a, взаимно простых
с 6p: (−24p/a) = χ_{−8}(a)·(a/3)·(a/p) (квадратичная взаимность, p ≡ 3 mod 4;
множитель χ₄ обязателен — см. ловушку §2.3 разведки K3P6-SCOUT). Для a ≥ 1 эта
функция задаёт характер Дирихле mod 24p, а S6(p) = Σ_{a < 24p} χ_{−24p}(a)·a —
числитель формулы Дирихле h(−6p) = −S6/(24p). -/
def chi6p (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  ZMod.χ₄ a * ZMod.χ₈ a * legendreSym 3 a * legendreSym p a

-- =====================================================================
-- §0. АРИФМЕТИКА ПАРАМЕТРА: 6p БЕСКВАДРАТНО (p ≠ 3), p НЕЧЁТНО
-- =====================================================================

/-- p ≡ 3 (mod 4) ⟹ p нечётно. -/
lemma p_odd_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p % 2 = 1 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≠ 2. -/
lemma p_ne_two_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p ≠ 2 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≥ 3. -/
lemma p_ge_three_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : 3 ≤ p := by omega

/-- 6 взаимно просто с p: p ≠ 2 (из p ≡ 3 mod 4) и p ≠ 3 (исключение конвейера). -/
lemma coprime_six_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Nat.Coprime 6 p := by
  have hp2 : p ≠ 2 := p_ne_two_of_mod_four hp3
  rw [Nat.coprime_comm]
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hd
  have hd' : p ∣ 2 * 3 := by
    rw [show (2 : ℕ) * 3 = 6 by norm_num]
    exact hd
  rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp hd' with h2 | h3
  · have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 2) h2
    have hp_ge : 3 ≤ p := p_ge_three_of_mod_four hp3
    exact hp2 (by omega)
  · have hp_le : p ≤ 3 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 3) h3
    have hp_ge : 3 ≤ p := p_ge_three_of_mod_four hp3
    exact hp3' (by omega)

/-- 6p БЕСКВАДРАТНО (6 = 2·3 и p — различные простые, p ≠ 3): вход общего кирпича
спуска `QuadGeneric.int_of_sqfree_mul_sq_int` (m = 6p; в k2p-конвейере m = 2p).
Исключение p = 3 существенно: 6·3 = 18 = 2·3² не бесквадратно, и ℤ[√−18] ≠ 𝓞(ℚ(√−2)). -/
lemma squarefree_six_mul_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Squarefree (6 * p) := by
  have h6 : Squarefree (6 : ℕ) := by
    have h := (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨(show Nat.Prime 2 by norm_num).squarefree,
        (show Nat.Prime 3 by norm_num).squarefree⟩
    norm_num at h ⊢
    exact h
  exact (Nat.squarefree_mul (coprime_six_p hp3 hp3')).mpr ⟨h6, (Fact.out : p.Prime).squarefree⟩

-- =====================================================================
-- §1. f6 = X² + 6p, ПОЛЕ K6P = ℚ(ω), ω² = −6p, σ: ω ↦ −ω, НОРМА
-- (instance-free ядро с явным параметром p)
-- =====================================================================

/-- f6 = X² + 6p : ℚ[X] — минимальный многочлен ω = √−6p (шаблон T2; продолжение
T2-линии k2p: 2p ↦ 6p). -/
def f6 (p : ℕ) : ℚ[X] := X ^ 2 + C (6 * (p : ℚ))

/-- f6Z = X² + 6p : ℤ[X] — монический целый многочлен (для целости ω). -/
def f6Z (p : ℕ) : ℤ[X] := X ^ 2 + C (((6 * p : ℕ)) : ℤ)

lemma natDegree_quadZ_plus (c : ℤ) : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
  · simpa using (Polynomial.natDegree_X_pow (R := ℤ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f6Z_natDegree (p : ℕ) : (f6Z p).natDegree = 2 :=
  natDegree_quadZ_plus (((6 * p : ℕ)) : ℤ)

/-- f6Z моничен (старший коэффициент 1). -/
lemma f6Z_monic (p : ℕ) : (f6Z p).Monic := by
  unfold Monic leadingCoeff
  rw [f6Z_natDegree]
  simp [f6Z, coeff_X_pow]

lemma f6_natDegree (p : ℕ) : (f6 p).natDegree = 2 := by
  unfold f6
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (6 * (p : ℚ)))]
  · simpa using (Polynomial.natDegree_X_pow (R := ℚ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f6_monic (p : ℕ) : (f6 p).Monic := by
  unfold Monic leadingCoeff
  rw [f6_natDegree]
  simp [f6, coeff_X_pow]

lemma f6_ne_zero (p : ℕ) : f6 p ≠ 0 := by
  intro h
  have hnd := f6_natDegree p
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

/-- f6 — «чистый» X² + c: nextCoeff = 0 (tr ω = 0). -/
lemma f6_nextCoeff (p : ℕ) : (f6 p).nextCoeff = 0 := by
  rw [Polynomial.nextCoeff, f6_natDegree]
  norm_num
  simp [f6]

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

/-- НЕПРИВОДИМОСТЬ f6 = X² + 6p над ℚ (6p > 0). -/
theorem f6_irreducible {p : ℕ} [Fact p.Prime] : Irreducible (f6 p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hc : (0 : ℚ) < 6 * (p : ℚ) := by
    have h : (0 : ℕ) < 6 * p := by omega
    exact_mod_cast h
  exact irreducible_quad_plus hc

/-- Экземпляр `Fact (Irreducible (f6 p))`: даёт `Field (K6P p)`,
`NumberField (K6P p)`, `IsDedekindDomain (𝓞 (K6P p))`. -/
instance k6pIrred {p : ℕ} [Fact p.Prime] : Fact (Irreducible (f6 p)) :=
  ⟨f6_irreducible⟩

/-- K6P p = ℚ(ω) = AdjoinRoot f6 — квадратичное поле ℚ(√−6p). -/
abbrev K6P (p : ℕ) : Type := AdjoinRoot (f6 p)

/-- ω = √−6p — корень f6 в K6P; ω² = −6p. -/
def omegaK6 (p : ℕ) : K6P p := AdjoinRoot.root (f6 p)

/-- Ключевое соотношение: ω² + 6p = 0 (в K6P). -/
lemma omegaK6_sq_add (p : ℕ) :
    omegaK6 p ^ 2 + algebraMap ℚ (K6P p) (6 * (p : ℚ)) = 0 := by
  have hcm : algebraMap ℚ (K6P p) (6 * (p : ℚ)) =
      AdjoinRoot.mk (f6 p) (C (6 * (p : ℚ))) := rfl
  rw [hcm]
  change AdjoinRoot.mk (f6 p) X ^ 2 + AdjoinRoot.mk (f6 p) (C (6 * (p : ℚ))) = 0
  rw [← map_pow (AdjoinRoot.mk (f6 p)) X 2, ← map_add]
  exact AdjoinRoot.mk_self

/-- ω² = −6p. -/
lemma omegaK6_sq (p : ℕ) :
    omegaK6 p ^ 2 = algebraMap ℚ (K6P p) (-(6 * (p : ℚ))) := by
  rw [show algebraMap ℚ (K6P p) (-(6 * (p : ℚ))) =
      -algebraMap ℚ (K6P p) (6 * (p : ℚ)) by rw [map_neg]]
  rw [eq_neg_iff_add_eq_zero]
  exact omegaK6_sq_add p

/-- КАСТ-леммы: коэффициенты (c : ℕ) как элементы K6P. -/
lemma coeff_cast_eq (p : ℕ) (c : ℕ) :
    (algebraMap ℤ (K6P p) (c : ℤ)) = algebraMap ℚ (K6P p) (c : ℚ) := by
  norm_num

lemma natCast_eq_ratCast (p : ℕ) (c : ℕ) :
    (algebraMap ℚ (K6P p) (c : ℚ)) = (c : K6P p) := by
  norm_num

/-- ω² + (6p : K6P) = 0 — нат-каст форма (для целости ω). -/
lemma omegaK6_sq_add_nat (p : ℕ) :
    omegaK6 p ^ 2 + ((6 * p : ℕ) : K6P p) = 0 := by
  have h : algebraMap ℚ (K6P p) (6 * (p : ℚ)) = ((6 * p : ℕ) : K6P p) := by
    rw [show (6 * (p : ℚ)) = ((6 * p : ℕ) : ℚ) by push_cast; ring]
    exact natCast_eq_ratCast p (6 * p)
  rw [← h]
  exact omegaK6_sq_add p

/-- ω цел над ℤ (корень монического f6Z = X² + 6p ∈ ℤ[X]). -/
lemma omegaK6_isIntegral (p : ℕ) : IsIntegral ℤ (omegaK6 p : K6P p) := by
  refine ⟨f6Z p, f6Z_monic p, ?_⟩
  show (f6Z p).eval₂ (algebraMap ℤ (K6P p)) (omegaK6 p) = 0
  show (X ^ 2 + C (((6 * p : ℕ)) : ℤ)).eval₂ (algebraMap ℤ (K6P p)) (omegaK6 p) = 0
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show algebraMap ℤ (K6P p) (((6 * p : ℕ)) : ℤ) = ((6 * p : ℕ) : K6P p) by
    rw [coeff_cast_eq p (6 * p), natCast_eq_ratCast p (6 * p)]]
  exact omegaK6_sq_add_nat p

/-- σ: ω ↦ −ω — нетривиальный автоморфизм K6P (комплексное сопряжение в ℚ(√−6p));
условие подъёма: f6(−ω) = ω² + 6p = 0. -/
lemma sigmaRootCondition (p : ℕ) :
    (f6 p).eval₂ (algebraMap ℚ (K6P p)) (-omegaK6 p) = 0 := by
  show (X ^ 2 + C (6 * (p : ℚ))).eval₂ (algebraMap ℚ (K6P p)) (-omegaK6 p) = 0
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show (-omegaK6 p) ^ 2 = omegaK6 p ^ 2 by ring]
  exact omegaK6_sq_add p

/-- σ: кольцевой гомоморфизм K6P с σ(ω) = −ω. -/
noncomputable def sigmaK6 (p : ℕ) : K6P p →+* K6P p :=
  AdjoinRoot.lift (algebraMap ℚ (K6P p)) (-omegaK6 p) (sigmaRootCondition p)

@[simp] lemma sigmaK6_omega (p : ℕ) : sigmaK6 p (omegaK6 p) = -omegaK6 p := by
  simp only [sigmaK6, omegaK6]
  exact AdjoinRoot.lift_root (h := sigmaRootCondition p)

/-- σ — инволюция на ω (σ(σ(ω)) = ω). -/
lemma sigmaK6_sq_omega (p : ℕ) : sigmaK6 p (sigmaK6 p (omegaK6 p)) = omegaK6 p := by
  rw [sigmaK6_omega, map_neg, sigmaK6_omega, neg_neg]

/-- `of` совпадает с `algebraMap` (rfl-равенство из `AdjoinRoot.algebraMap_eq`). -/
lemma of_eq_algebraMap (p : ℕ) :
    AdjoinRoot.of (f6 p) = algebraMap ℚ (K6P p) :=
  (AdjoinRoot.algebraMap_eq (f := f6 p)).symm

/-- σ фиксирует ℚ. -/
lemma sigmaK6_algebraMap (p : ℕ) (q : ℚ) :
    sigmaK6 p (algebraMap ℚ (K6P p) q) = algebraMap ℚ (K6P p) q := by
  have h := AdjoinRoot.lift_of (f := f6 p) (i := algebraMap ℚ (K6P p))
      (a := -omegaK6 p) (h := sigmaRootCondition p) (x := q)
  simpa only [sigmaK6, of_eq_algebraMap p] using h

/-- σ ℚ-полулинеен (совместим с ℚ-скалярами). -/
lemma sigmaK6_smul (p : ℕ) (q : ℚ) (x : K6P p) :
    sigmaK6 p (q • x) = q • sigmaK6 p x := by
  simp only [Algebra.smul_def, map_mul, sigmaK6_algebraMap]

/-- σ на координатах (a + bω): σ(a + bω) = a − bω. -/
lemma sigmaK6_coord (p : ℕ) (u v : ℚ) :
    sigmaK6 p (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) =
      algebraMap ℚ (K6P p) u - algebraMap ℚ (K6P p) v * omegaK6 p := by
  rw [map_add, map_mul, sigmaK6_algebraMap, sigmaK6_algebraMap, sigmaK6_omega]
  ring

/-- x + σ(x) = 2u для x = u + vω (след). -/
lemma add_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) +
        sigmaK6 p (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) =
      algebraMap ℚ (K6P p) (u + u) := by
  rw [sigmaK6_coord]
  simp only [map_add]
  ring

/-- x − σ(x) = 2vω для x = u + vω. -/
lemma sub_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) -
        sigmaK6 p (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) =
      algebraMap ℚ (K6P p) (v + v) * omegaK6 p := by
  rw [sigmaK6_coord]
  simp only [map_add]
  ring

/-- (6) ФОРМА НОРМЫ: (a + bω)·(a − bω) = a² + 6p·b² (проще, чем в T1:
нет среднего члена ab). -/
theorem norm_coord (p : ℕ) (a b : ℚ) :
    (algebraMap ℚ (K6P p) a + algebraMap ℚ (K6P p) b * omegaK6 p) *
        (algebraMap ℚ (K6P p) a - algebraMap ℚ (K6P p) b * omegaK6 p) =
      algebraMap ℚ (K6P p) (a ^ 2 + 6 * (p : ℚ) * b ^ 2) := by
  rw [show (algebraMap ℚ (K6P p) a + algebraMap ℚ (K6P p) b * omegaK6 p) *
        (algebraMap ℚ (K6P p) a - algebraMap ℚ (K6P p) b * omegaK6 p) =
      (algebraMap ℚ (K6P p) a) ^ 2 - (algebraMap ℚ (K6P p) b) ^ 2 * omegaK6 p ^ 2 by ring]
  rw [omegaK6_sq]
  rw [show (algebraMap ℚ (K6P p) a) ^ 2 = algebraMap ℚ (K6P p) (a ^ 2) by rw [← map_pow]]
  rw [show (algebraMap ℚ (K6P p) b) ^ 2 = algebraMap ℚ (K6P p) (b ^ 2) by rw [← map_pow]]
  rw [← map_mul, ← map_sub]
  congr 1
  ring

/-- (v·2)²·(−6p) = ((v+v)ω)² — квадрат «мнимой части». -/
lemma sq_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K6P p) (v + v) * omegaK6 p) ^ 2 =
      algebraMap ℚ (K6P p) ((v + v) ^ 2 * (-(6 * (p : ℚ)))) := by
  rw [show (algebraMap ℚ (K6P p) (v + v) * omegaK6 p) ^ 2 =
      (algebraMap ℚ (K6P p) (v + v)) ^ 2 * omegaK6 p ^ 2 by ring]
  rw [show (algebraMap ℚ (K6P p) (v + v)) ^ 2 =
      algebraMap ℚ (K6P p) ((v + v) ^ 2) by rw [← map_pow]]
  rw [omegaK6_sq]
  rw [← map_mul]

/-- (v·2)·(−6p) = ((v+v)ω)·ω — произведение «мнимой части» и ω. -/
lemma mul_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K6P p) (v + v) * omegaK6 p) * omegaK6 p =
      algebraMap ℚ (K6P p) ((v + v) * (-(6 * (p : ℚ)))) := by
  calc (algebraMap ℚ (K6P p) (v + v) * omegaK6 p) * omegaK6 p
      = algebraMap ℚ (K6P p) (v + v) * omegaK6 p ^ 2 := by ring
    _ = algebraMap ℚ (K6P p) (v + v) * algebraMap ℚ (K6P p) (-(6 * (p : ℚ))) := by
          rw [omegaK6_sq]
    _ = algebraMap ℚ (K6P p) ((v + v) * (-(6 * (p : ℚ)))) := by rw [← map_mul]

/-- ПАРИТЕТ (2-адический шаг спуска; порт k2p с 2p ↦ 6p).
Из 4N = T² + 6p·t² при нечётном p следует чётность t и T:
в ZMod 4: если t нечётно, то T² ≡ −6p ≡ 2 (mod 4) (6p ≡ 2 mod 4), но квадраты
≡ 0, 1 mod 4. -/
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

lemma parity_step {p T t N : ℤ} (hp : p % 2 = 1) (h : 4 * N = T ^ 2 + 6 * p * t ^ 2) :
    t % 2 = 0 ∧ T % 2 = 0 := by
  have hte : t % 2 = 0 := by
    by_contra hne
    have hodd : t % 2 = 1 := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q + 1 := ⟨t / 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℤ, p = 2 * r + 1 := ⟨p / 2, by omega⟩
    have hkey : T ^ 2 + 2 = 4 * (N - 6 * p * (q ^ 2 + q) - 3 * r - 1) := by
      have ht2 : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      have hp2 : 6 * p = 4 * (3 * r + 1) + 2 := by rw [hr]; ring
      have hT : T ^ 2 = 4 * N - 6 * p * t ^ 2 := by linarith [h]
      rw [hT, ht2, hp2]
      ring
    exact not_four_dvd_sq_add_two T ⟨_, hkey⟩
  have hTe : T % 2 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q := ⟨t / 2, by omega⟩
    have hT : T ^ 2 = 4 * (N - 6 * p * q ^ 2) := by
      have ht2 : t ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
      have hT' : T ^ 2 = 4 * N - 6 * p * t ^ 2 := by linarith [h]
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
-- §2. ЦЕЛОСТЬ ω И СПУСК 𝓞(K6p): [Fact p.Prime]
-- =====================================================================

variable {p : ℕ} [Fact p.Prime]

example : Field (K6P p) := inferInstance
example : NumberField (K6P p) := inferInstance

/-- ω как элемент кольца целых 𝓞(K6P). -/
def omegaK6_int (p : ℕ) [Fact p.Prime] : 𝓞 (K6P p) :=
  ⟨omegaK6 p, omegaK6_isIntegral p⟩

@[simp] lemma coe_omegaK6_int : (omegaK6_int p : K6P p) = omegaK6 p := rfl

/-- [K6P : ℚ] = 2. -/
lemma finrank_K6P : Module.finrank ℚ (K6P p) = 2 := by
  change Module.finrank ℚ (AdjoinRoot (f6 p)) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p))]
  rw [AdjoinRoot.powerBasis_dim]
  exact f6_natDegree p

/-- minpoly ℚ ω = f6 = X² + 6p. -/
lemma minpoly_omegaK6 : minpoly ℚ (omegaK6 p) = f6 p := by
  have hgen : omegaK6 p = (AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p)).gen := by
    simp [omegaK6]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f6 p) (f6_monic p)

/-- tr 1 = 2. -/
lemma trace_one_K6 : Algebra.trace ℚ (K6P p) (1 : K6P p) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K6P p) (x := (1 : ℚ))
  rw [show algebraMap ℚ (K6P p) (1 : ℚ) = (1 : K6P p) by simp] at h
  rw [finrank_K6P] at h
  norm_num at h
  exact h

/-- tr ω = 0 (nextCoeff f6 = 0; ключевое отличие от T1, где tr ω = 1). -/
lemma trace_omegaK6 : Algebra.trace ℚ (K6P p) (omegaK6 p) = 0 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p)).gen = omegaK6 p := by
    simp [omegaK6]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K6P p)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p))
  rw [hgen] at ht
  calc Algebra.trace ℚ (K6P p) (omegaK6 p) = -(minpoly ℚ (omegaK6 p)).nextCoeff := ht
    _ = -(f6 p).nextCoeff := by rw [minpoly_omegaK6]
    _ = 0 := by rw [f6_nextCoeff]; norm_num

/-- tr ω² = −12p (ω² = −6p ⟹ след = −2·(6p)). -/
lemma trace_omegaK6_sq :
    Algebra.trace ℚ (K6P p) (omegaK6 p ^ 2) = -(((12 * p : ℕ)) : ℚ) := by
  have htr_c : Algebra.trace ℚ (K6P p) (algebraMap ℚ (K6P p) (6 * (p : ℚ))) =
      (((12 * p : ℕ)) : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K6P p) (x := (6 * (p : ℚ)))
    rw [finrank_K6P] at h
    have h2 : Algebra.trace ℚ (K6P p) (algebraMap ℚ (K6P p) (6 * (p : ℚ))) =
        2 * (6 * (p : ℚ)) := by simpa using h
    rw [h2]
    push_cast
    ring
  have hsq : omegaK6 p ^ 2 = -(algebraMap ℚ (K6P p) (6 * (p : ℚ))) := by
    rw [omegaK6_sq]
    exact map_neg (algebraMap ℚ (K6P p)) (6 * (p : ℚ))
  calc Algebra.trace ℚ (K6P p) (omegaK6 p ^ 2)
      = Algebra.trace ℚ (K6P p) (-(algebraMap ℚ (K6P p) (6 * (p : ℚ)))) := by rw [hsq]
    _ = -Algebra.trace ℚ (K6P p) (algebraMap ℚ (K6P p) (6 * (p : ℚ))) := by
          exact map_neg (Algebra.trace ℚ (K6P p)) (algebraMap ℚ (K6P p) (6 * (p : ℚ)))
    _ = -(((12 * p : ℕ)) : ℚ) := by rw [htr_c]

/-- Представление любого элемента K6P в ℚ-базисе (1, ω). -/
lemma coord_two (z : K6P p) :
    ∃ u v : ℚ, z = algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p := by
  let pb : PowerBasis ℚ (K6P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f6 p) (f6_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f6 p) (f6_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f6_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K6P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K6P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK6 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f6 p) = omegaK6 p
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K6P p) + b.repr z 1 • omegaK6 p := by rw [hb0, hb1]
    _ = algebraMap ℚ (K6P p) (b.repr z 0) +
          algebraMap ℚ (K6P p) (b.repr z 1) * omegaK6 p := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one]
          rfl

/-- Рациональное, целое над ℤ, — целое (теорема о целых корнях монического многочлена). -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨q, hq, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hq hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- Спуск целости из K6P в ℚ. -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K6P p) x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ (K6P p)) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ (K6P p) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K6P p) = 0 := by
      have h1 := congrArg (algebraMap ℚ (K6P p)) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ (K6P p)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (K6P p) := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ (K6P p) (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ (K6P p)) (algebraMap ℚ (K6P p) x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- Рациональное из K6P, целое над ℤ, — целое. -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K6P p) x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- Целое число цело над ℤ как рациональное. -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- Элемент 𝓞 для целого коэффициента. -/
def int_elem (k : ℤ) : 𝓞 (K6P p) :=
  ⟨algebraMap ℚ (K6P p) (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ (K6P p)) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) :
    (int_elem (p := p) k : K6P p) = algebraMap ℚ (K6P p) (k : ℚ) := rfl

/-- ОБРАЗ ЦЕЛОГО ПОД σ ЦЕЛ. -/
def sigmaK6_int (y : 𝓞 (K6P p)) : 𝓞 (K6P p) :=
  ⟨sigmaK6 p (y : K6P p), map_isIntegral_int (f := sigmaK6 p) y.2⟩

@[simp] lemma coe_sigmaK6_int (y : 𝓞 (K6P p)) :
    (sigmaK6_int y : K6P p) = sigmaK6 p (y : K6P p) := rfl

/-- 1 как элемент 𝓞. -/
def Oe0 (p : ℕ) [Fact p.Prime] : 𝓞 (K6P p) :=
  ⟨(1 : K6P p), by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K6P p) (x := (1 : ℤ)))⟩

@[simp] lemma coe_Oe0 : (Oe0 p : K6P p) = 1 := rfl

/-- Дискриминант ℚ-базиса (1, ω): матрица следов [[2, 0], [0, −12p]], det = −24p
(в T1 det = 1−4c; здесь «чистое» −24p). -/
theorem discr_of_basis (b : Module.Basis (Fin 2) ℚ (K6P p))
    (hb0 : b 0 = (1 : K6P p)) (hb1 : b 1 = omegaK6 p) :
    Algebra.discr ℚ b = -(((24 * p : ℕ)) : ℚ) := by
  have h00 : Algebra.trace ℚ (K6P p) (b 0 * b 0) = 2 := by
    rw [hb0]
    simpa using trace_one_K6
  have h01 : Algebra.trace ℚ (K6P p) (b 0 * b 1) = 0 := by
    rw [hb0, hb1]
    simpa using trace_omegaK6
  have h10 : Algebra.trace ℚ (K6P p) (b 1 * b 0) = 0 := by
    rw [hb1, hb0]
    simpa using trace_omegaK6
  have h11 : Algebra.trace ℚ (K6P p) (b 1 * b 1) = -(((12 * p : ℕ)) : ℚ) := by
    rw [hb1]
    simpa [pow_two] using trace_omegaK6_sq
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [h00, h01, h10, h11]
  ring

/-- (5) ЕСЛИ (1, ω) — ℤ-базис 𝓞(K6p), ТО discr K6p = −24p (замыкание
`ground_goal_discr`): локализация ℤ-базиса в ℚ-базис + discr_of_basis.
Замечание: −24p = 4·(−6p) — ФУНДАМЕНТАЛЬНЫЙ дискриминант (не 4·D, т.к. шаблон T2:
D = 4d при d ≡ 2 mod 4). -/
theorem discr_field_of_obasis (b : Module.Basis (Fin 2) ℤ (𝓞 (K6P p)))
    (hb0 : (b 0 : K6P p) = 1) (hb1 : (b 1 : K6P p) = omegaK6 p) :
    NumberField.discr (K6P p) = -(((24 * p : ℕ)) : ℤ) := by
  let bQ' : Module.Basis (Fin 2) ℚ (K6P p) :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) (K6P p)
  have hbQ0 : bQ' 0 = (1 : K6P p) := by simpa [bQ', hb0]
  have hbQ1 : bQ' 1 = omegaK6 p := by simpa [bQ', hb1]
  have hdiscrQ : Algebra.discr ℚ bQ' = -(((24 * p : ℕ)) : ℚ) :=
    discr_of_basis bQ' hbQ0 hbQ1
  have hdiscrZ : Algebra.discr ℤ b = -(((24 * p : ℕ)) : ℤ) := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
        (Sₘ := K6P p) (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = ((-(((24 * p : ℕ)) : ℤ)) : ℚ) := by
      rw [hloc, hdiscrQ]
      push_cast
      ring
    exact Rat.intCast_injective hd
  exact (NumberField.discr_eq_discr (K6P p) b).symm.trans hdiscrZ

/-- 𝓞(K6p) дедекиндово (автоматически для числового поля). -/
theorem ringOfIntegers_isDedekind : IsDedekindDomain (𝓞 (K6P p)) := inferInstance

-- =====================================================================
-- §3. СПУСК (паритет) И ЦЕЛИ ЗАЗЕМЛЕНИЯ: [Fact (p % 4 = 3)], p ≠ 3
-- =====================================================================

variable [Fact (p % 4 = 3)]

/-- СПУСК (2u ∈ ℤ): x + σx = 2u ∈ 𝓞 ∩ ℚ. -/
lemma two_u_integer_of_integral {x0 : 𝓞 (K6P p)} {u v : ℚ}
    (hz : (x0 : K6P p) = algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) :
    ∃ T : ℤ, (T : ℚ) = u + u := by
  let y0 : 𝓞 (K6P p) := x0 + sigmaK6_int x0
  have hy : (y0 : K6P p) = algebraMap ℚ (K6P p) (u + u) := by
    change (x0 : K6P p) + sigmaK6 p (x0 : K6P p) = algebraMap ℚ (K6P p) (u + u)
    rw [hz]
    exact add_sigma_coord p u v
  exact int_of_isIntegral_rat (by rw [← hy]; exact y0.2)

/-- СПУСК (2v ∈ ℤ): через ОБЩИЙ КИРПИЧ `QuadGeneric.int_of_sqfree_mul_sq_int`
с m = 6p (6p бесквадратно при p ≠ 3): из целости (x−σx)² и (x−σx)·ω получаем
(6p)·(v+v) ∈ ℤ и (6p)·(v+v)² ∈ ℤ ⟹ 2v ∈ ℤ. -/
lemma two_v_integer_of_integral {x0 : 𝓞 (K6P p)} {u v : ℚ} (hp3' : p ≠ 3)
    (hz : (x0 : K6P p) = algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) :
    ∃ t : ℤ, (t : ℚ) = v + v := by
  let y0 : 𝓞 (K6P p) := x0 - sigmaK6_int x0
  have hy : (y0 : K6P p) = algebraMap ℚ (K6P p) (v + v) * omegaK6 p := by
    change (x0 : K6P p) - sigmaK6 p (x0 : K6P p) = _
    rw [hz]
    exact sub_sigma_coord p u v
  have hsq : ((y0 * y0 : 𝓞 (K6P p)) : K6P p) =
      algebraMap ℚ (K6P p) ((v + v) ^ 2 * (-(6 * (p : ℚ)))) := by
    change (y0 : K6P p) * (y0 : K6P p) = _
    rw [hy]
    simpa [pow_two] using sq_coord p v
  have hmul : ((y0 * omegaK6_int p : 𝓞 (K6P p)) : K6P p) =
      algebraMap ℚ (K6P p) ((v + v) * (-(6 * (p : ℚ)))) := by
    change (y0 : K6P p) * omegaK6 p = _
    rw [hy]
    exact mul_coord p v
  have h1 : ∃ k : ℤ, (k : ℚ) = (((6 * p : ℕ)) : ℚ) * (v + v) := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K6P p) ((v + v) * (-(6 * (p : ℚ))))) := by
      rw [← hmul]
      exact (y0 * omegaK6_int p).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  have h2 : ∃ n : ℤ, (n : ℚ) = (((6 * p : ℕ)) : ℚ) * (v + v) ^ 2 := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K6P p) ((v + v) ^ 2 * (-(6 * (p : ℚ))))) := by
      rw [← hsq]
      exact (y0 * y0).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  exact QuadGeneric.int_of_sqfree_mul_sq_int
    (squarefree_six_mul_p (Fact.out : p % 4 = 3) hp3') h1 h2

/-- ИТОГ СПУСКА: координаты x = u + vω целого элемента — целые:
u, v ∈ ½ℤ из следа и кирпича, затем паритет нормы N = u² + 6p·v² ∈ ℤ
даёт 4N = T² + 6p·t² (T = 2u, t = 2v) ⟹ t, T чётны. -/
lemma uv_integer_of_integral (x0 : 𝓞 (K6P p)) {u v : ℚ} (hp3' : p ≠ 3)
    (hz : (x0 : K6P p) = algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) :
    (∃ a : ℤ, (a : ℚ) = u) ∧ (∃ b : ℤ, (b : ℚ) = v) := by
  obtain ⟨T, hT⟩ := two_u_integer_of_integral (x0 := x0) hz
  obtain ⟨t, ht⟩ := two_v_integer_of_integral (x0 := x0) hp3' hz
  let z0 : 𝓞 (K6P p) := x0 * sigmaK6_int x0
  have hzN : (z0 : K6P p) =
      algebraMap ℚ (K6P p) (u ^ 2 + 6 * (p : ℚ) * v ^ 2) := by
    change (x0 : K6P p) * sigmaK6 p (x0 : K6P p) = _
    have hσ : sigmaK6 p (algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p) =
        algebraMap ℚ (K6P p) u - algebraMap ℚ (K6P p) v * omegaK6 p :=
      sigmaK6_coord p u v
    rw [hz, hσ]
    exact norm_coord p u v
  obtain ⟨N, hN⟩ := int_of_isIntegral_rat (x := u ^ 2 + 6 * (p : ℚ) * v ^ 2)
    (by rw [← hzN]; exact z0.2)
  have hT2 : (T : ℚ) = 2 * u := by rw [hT]; ring
  have ht2 : (t : ℚ) = 2 * v := by rw [ht]; ring
  have h4 : 4 * N = T ^ 2 + 6 * (p : ℤ) * t ^ 2 := by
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

/-- (4) ИТОГ СПУСКА: каждый целый элемент 𝓞(K6P) имеет координаты a + b·ω, a,b ∈ ℤ
(шаблон T2: полуцелые координаты не дают целых элементов, т.к. 6p ≡ 2 mod 4;
исключение p = 3 необходимо: ℤ[√−18] ≠ 𝓞(ℚ(√−2))). -/
lemma integral_basis_coord (x0 : 𝓞 (K6P p)) (hp3' : p ≠ 3) : ∃ a b : ℤ,
    (x0 : K6P p) = algebraMap ℚ (K6P p) (a : ℚ) +
      algebraMap ℚ (K6P p) (b : ℚ) * omegaK6 p := by
  rcases coord_two (x0 : K6P p) with ⟨u, v, hz⟩
  rcases uv_integer_of_integral (x0 := x0) hp3' hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : algebraMap ℚ (K6P p) u + algebraMap ℚ (K6P p) v * omegaK6 p =
      algebraMap ℚ (K6P p) ↑a + algebraMap ℚ (K6P p) ↑b * omegaK6 p := by
    rw [← ha, ← hb]
  exact hz'

-- ---------------------------------------------------------------------
-- §3b. ЦЕЛИ ЗАЗЕМЛЕНИЯ И ЦЕЛИ СЛЕДУЮЩИХ ФАЙЛОВ
-- ---------------------------------------------------------------------

/-- ЦЕЛЬ (k6p_kd/full_close): (1, ω) — ℤ-базис 𝓞(K6p), т.е. 𝓞 = ℤ[ω] (максимальный
порядок БЕЗ сдвига: discr ℤ[ω] = −24p — фундаментальный дискриминант, т.к.
−24p = 4·(−6p) с −6p ≡ 2 mod 4 бесквадратным). Отсутствующий шаг — линейная
независимость (1, ω) над ℤ (та же ситуация, что в param_ground/k5p_ground/k2p_ground:
общей теоремы «бесквадратный discr minpoly ⟹ 𝓞 = ℤ[α]» в mathlib @5aedf732 нет). -/
def ground_goal_obasis : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (K6P p)),
    (b 0 : K6P p) = 1 ∧ (b 1 : K6P p) = omegaK6 p

/-- ЦЕЛЬ: 𝓞(K6p) = ℤ[ω] (минимальный многочлен ω: f6 = X² + 6p). -/
def ground_goal_ringOfIntegers : Prop :=
  Algebra.adjoin ℤ ({omegaK6_int p} : Set (𝓞 (K6P p))) = ⊤

/-- ЦЕЛЬ (фундаментальный дискриминант): NumberField.discr K6P = −24p
(−24p = 4·(−6p) с −6p ≡ 2 mod 4 бесквадратным; h(−6p) в статье = h(−24p)). -/
def ground_goal_discr : Prop :=
  NumberField.discr (K6P p) = -(((24 * p : ℕ)) : ℤ)

/-- ЦЕЛЬ k6p_qr (критерий Кронекера–Лежандра): для простого q ∉ {2, 3, p}
f6 имеет корень mod q ⟺ χ_{−24p}(q) = χ₄(q)·χ₈(q)·(q/3)·(q/p) = `chi6p` p q = 1.
q = 2, q = 3 и q = p — РАЗВЕТВЛЕНЫ (единственный двойной корень x = 0;
χ(2) = χ(3) = χ(p) = 0); отличие от k2p — третья ветвь q = 3 (новый «слой 3»). -/
def ground_goal_qr (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    ((∃ r : ZMod q, (f6Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      chi6p p (q : ℤ) = 1)

/-- ЦЕЛЬ k6p_kd: 2 РАЗВЕТВЛЕНО (D = −24p чётно!): 2·𝓞 = 𝔭₂² (f6 ≡ X² mod 2). -/
def ground_goal_ramified_two : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((2 : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k6p_kd: 3 РАЗВЕТВЛЕНО (НОВОЕ vs k2p: третье разветвлённое простое!):
3·𝓞 = 𝔭₃² (f6 ≡ X² mod 3, двойной корень x = 0). -/
def ground_goal_ramified_three : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((3 : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k6p_kd: p разветвлено: p·𝓞 = 𝔭_p² (f6 mod p = X², корень x = 0). -/
def ground_goal_ramified_p : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K6P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k6p_kd (split): при χ_{−24p}(q) = 1 простые q ∉ {2,3,p} расщепляются:
q·𝓞 = 𝔮₁𝔮₂. Двойственная цель inert — χ = −1, q·𝓞 простое. -/
def ground_goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p → chi6p p (q : ℤ) = 1 →
    ∃ 𝔮₁ 𝔮₂ : Ideal (𝓞 (K6P p)), 𝔮₁.IsPrime ∧ 𝔮₂.IsPrime ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K6P p))} : Set (𝓞 (K6P p)))) = 𝔮₁ * 𝔮₂

/-- ГЛАВНАЯ ЦЕЛЬ K6p-конвейера (k6p_full_close, `k3p6_recon.md` §5.1): для всех
простых p ≡ 3 (mod 4), p ≠ 3, число классов h(−6p) = h(−24p) = classNumber (K6P p)
вычисляется суммой Дирихле hMinus6P p = −S6(p)/(24p), S6(p) = Σ_{a < 24p} χ_{−24p}(a)·a
(аналог `K2pGround.main_goal` с 2p ↦ 6p). -/
def main_goal (hMinus6P : ℕ → ℚ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)], p ≠ 3 →
    (NumberField.classNumber (K6P p) : ℚ) = hMinus6P p

end K6pGround

-- =====================================================================
-- §5. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 23) И СВЕРКИ
-- =====================================================================

namespace K6pGround

/-- Витрина p = 7: f6 = X² + 42, дискриминант 0 − 4·42 = −168 (h(−168) = 4, S6 = −672). -/
example : f6 7 = X ^ 2 + C (42 : ℚ) := by norm_num [f6]

/-- Витрина p = 11: f6 = X² + 66, дискриминант −264 (h(−264) = 8, S6 = −2112). -/
example : f6 11 = X ^ 2 + C (66 : ℚ) := by norm_num [f6]

/-- Витрина p = 23: f6 = X² + 138, дискриминант −552 (h(−552) = 8, S6 = −4416). -/
example : f6 23 = X ^ 2 + C (138 : ℚ) := by norm_num [f6]

/-- Численные дискриминанты: −4·(6p) = −24p для p = 7, 11, 23. -/
example : (0 : ℚ) - 4 * (6 * ((7 : ℕ) : ℚ)) = -168 := by norm_num
example : (0 : ℚ) - 4 * (6 * ((11 : ℕ) : ℚ)) = -264 := by norm_num
example : (0 : ℚ) - 4 * (6 * ((23 : ℕ) : ℚ)) = -552 := by norm_num

/-- −24p ≡ 24 (mod 32) при p ≡ 3 (mod 4): фундаментальность дискриминанта
D = 4·(−6p) (числа 7, 11, 23). -/
example : (-24 * 7 : ℤ) % 32 = 24 := by norm_num
example : (-24 * 11 : ℤ) % 32 = 24 := by norm_num
example : (-24 * 23 : ℤ) % 32 = 24 := by norm_num

/-- 6p бесквадратно: p = 7, 11, 23 (вход спуска через кирпич
`int_of_sqfree_mul_sq_int`; p ≠ 3 существенно). -/
example : Squarefree (6 * 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact squarefree_six_mul_p (p := 7) (by norm_num) (by norm_num)
example : Squarefree (6 * 11) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact squarefree_six_mul_p (p := 11) (by norm_num) (by norm_num)
example : Squarefree (6 * 23) := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact squarefree_six_mul_p (p := 23) (by norm_num) (by norm_num)

/-- p = 7: f6 неприводим над ℚ (инстанс `irreducible_quad_plus`). -/
example : Irreducible (f6 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact f6_irreducible

/-- χ_{−24p} численно: p = 7, q = 13: χ₄(13)χ₈(13)(13/3)(13/7) = (+1)(−1)(+1)(−1) = 1. -/
example : @chi6p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 13 = 1 := by
  norm_num [chi6p]

/-- χ_{−24p} численно: p = 7, q = 3: (3/3) = 0 — разветвление 3 (НОВОЕ vs k2p). -/
example : @chi6p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 3 = 0 := by
  norm_num [chi6p]

/-- χ_{−24p} численно: p = 11, q = 5: (+1)(−1)(−1)(+1) = 1 — расщепление. -/
example : @chi6p 11 (show Fact (Nat.Prime 11) from ⟨by norm_num⟩) 5 = 1 := by
  norm_num [chi6p]

/-- χ_{−24p} численно: p = 7, q = 2: χ₄(2) = 0 (чётный аргумент; разветвление 2). -/
example : @chi6p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 2 = 0 := by
  norm_num [chi6p]

/-- χ_{−24p} численно: p = 23, q = 5: (+1)(−1)(−1)(−1) = −1 — инерция. -/
example : @chi6p 23 (show Fact (Nat.Prime 23) from ⟨by norm_num⟩) 5 = -1 := by
  norm_num [chi6p]

/-- Коллизия-контроль: 6p ≡ 2 (mod 4) для p ≡ 3 (mod 4) (числа 7, 11, 23)
— вход паритета спуска (тот же mod-4 шаг, что в k2p: 2p ≡ 2 mod 4). -/
example : (6 * 7) % 4 = 2 := by norm_num
example : (6 * 11) % 4 = 2 := by norm_num
example : (6 * 23) % 4 = 2 := by norm_num

/-- p = 3 ИСКЛЮЧЁН: 6·3 = 18 не бесквадратно (квадрат 3²) — контраст-контроль. -/
example : ¬ Squarefree (6 * 3) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro h
  exact (h 3 (by norm_num)) (by norm_num)

end K6pGround
