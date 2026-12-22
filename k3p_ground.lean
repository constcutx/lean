import quad_generic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# k3p_ground.lean — ЗАЗЕМЛЕНИЕ K3p = ℚ(√−3p) (конвейер h(−3p) = h(−12p); решение разведки K3P-REASSESS)

Первый файл K3p-конвейера (`ath/research/k3p_reassess.md` §2.1/§5.1: K3p — самая дешёвая
ступень b=24-пути, «K6p + χ₄ − χ₈ + parity_step + ветвь 2»; шаблон T2 без сдвига для
всех простых p ≡ 3 (mod 4), p ≠ 3). Формула Дирихле–Гирстмайра:
h(−3p) = h(−12p) = −S3(p)/(12p), S3(p) = Σ_{a < 12p} χ_{−12p}(a)·a.

## Поле и кольцо целых

d = −3p: p ≡ 3 (mod 4) ⟹ 3p ≡ 1 (mod 4) ⟹ d ≡ 3 (mod 4) — «чистый» T2-случай без сдвига:
𝓞(K3p) = ℤ[ω], ω = √−3p, ω² = −3p; мин. многочлен f3 = X² + 3p; следы tr 1 = 2,
tr ω = 0, tr ω² = −6p ⟹ discr базиса (1, ω) = −12p = 4·(−3p) — ФУНДАМЕНТАЛЬНЫЙ
дискриминант (d = −3p ≡ 3 mod 4 бесквадратен при p ≠ 3; −12p ≡ 12 mod 16). Норма
N(a + bω) = a² + 3p·b², 4N = (2a)² + 3p·(2b)².

ВНИМАНИЕ (сверка с разведкой, §1/§2): D = −12p, НЕ −3p. Вариант D = −3p — это T1-случай
p ≡ 1 (mod 4) (𝓞 = ℤ[(1+√−3p)/2], f = X²−X+(3p+1)/4), в разведке явно ОТЛОЖЕН на формулу
(14); K3p(p ≡ 3) — T2, как k2p/k6p с 6p ↦ 3p.

K3p — прямое продолжение T2-линии k6p (6p ↦ 3p): спуск целости — порт k6p_ground с ДВУМЯ
отличиями: (1) НОВЫЙ шаг чётности `parity_step_3p` — в k6p было 6p ≡ 2 (mod 4), здесь
3p ≡ 1 (mod 4): t нечётно ⟹ T² + 1 ≡ 0 (mod 4) ⟹ T² ≡ 3 — невозможно (квадраты ≡ 0,1);
(2) ветвь q = 2 у f3: f3 ≡ X² + 1 ≡ (X − 1)² (mod 2) — двойной корень 1 (в k6p — 0).
Исключение p = 3 (3p = 9 не бесквадратно; ℤ[√−27] ≠ 𝓞(ℚ(√−3))) — как в k6p.

## Характер

χ_{−12p}(a) = χ₄(a)·(a/3)·(a/p) = `chi3p` p a — характер Кронекера (−12p/·), ТРИ
множителя (в k6p — четыре: χ₄·χ₈·(·/3)·(·/p)). Численно проверено на полных периодах
12p для p = 7..83 (k3p_reassess §3 блок 1, 0 расхождений). Связь с K6p:
χ_{−12p}(a) = χ_{−24p}(a)·χ₈(a) (блок 6 разведки; НЕ χ₄ — множитель именно χ₈) —
калибр будущего `k3p_identity`.

## ЗАЗЕМЛЕНИЕ (доказано здесь)

  §0 арифметика 3p: бесквадратность (p ≠ 3), 3p ≡ 1 (mod 4), НОД(3, p) = 1;
  §1 f3 = X² + 3p над ℚ/ℤ, неприводимость (3p > 0), K3P = AdjoinRoot f3,
     ω = корень, ω² = −3p, σ: ω ↦ −ω, следы tr 1 = 2, tr ω = 0, tr ω² = −6p,
     форма нормы N(a+bω) = a² + 3p·b²;
  §2 ЦЕЛОСТЬ: ω цел (монический f3Z ∈ ℤ[X]); СПУСК координат любого целого
     элемента в базисе (1, ω) до ℤ — `integral_basis_coord` (p ≠ 3):
     (x+σx)/2 = u ∈ ½ℤ, (x−σx) = 2vω, 2v ∈ ℤ через `QuadGeneric.
     int_of_sqfree_mul_sq_int` (m = 3p, 3p бесквадратно при p ≠ 3), затем
     2-адический ПАРИТЕТ через норму N = u² + 3pv² ∈ ℤ: 4N = T² + 3p·t²
     (T = 2u, t = 2v) ⟹ t и T чётны (`parity_step_3p`; НОВЫЙ mod-4 класс!);
  §3 ДИСКРИМИНАНТ: discr ℚ-базиса (1, ω) = −12p; условная теорема
     `discr_field_of_obasis` (ℤ-базис ⟹ NumberField.discr K3P = −12p);
  §4 ЦЕЛИ: `ground_goal_obasis`, `ground_goal_ringOfIntegers`, `ground_goal_discr`,
     `ground_goal_qr` (файл k3p_qr: q ∉ {2,3,p}), `ground_goal_ramified_two` /
     `ground_goal_ramified_three` / `ground_goal_ramified_p` (k3p_kd: ТРИ
     разветвлённых: 2 — корень 1!, 3 и p — корень 0), `ground_goal_split`,
     главная цель конвейера `main_goal`;
  §5 витрины p = 7, 11, 19 (f3, дискриминанты, χ_{−12p} численно, бесквадратность).

СЛЕДУЮЩИЕ ФАЙЛЫ K3p-КОНВЕЙЕРА (`k3p_reassess.md` §5):
  `k3p_qr` — root f3 mod q ⟺ χ_{−12p}(q) = 1 (q ∉ {2,3,p}); χ_{−12p}(q) =
      χ₄(q)(q/3)(q/p); разветвления q = 2 (двойной корень 1), q = 3 и q = p
      (двойной корень 0); переиспользует `K6pQR.legendreSym_q_three` и `chi4_odd_eq`;
  `k3p_kd` — 𝓞 = ℤ[ω], разветвлены 2 (f3 ≡ (X−1)² mod 2 — НОВАЯ ветвь vs k6p),
      3, p: 2𝓞 = 𝔭₂², 3𝓞 = 𝔭₃², p𝓞 = 𝔭_p²;
  `k3p_basis_close` — obasis, finrank = 2, |𝓞/q𝓞| = q², discr = −12p, таблица умножения;
  `k3p_power` — инстанс generic UFD-слоя `ParamPower.PowerCoeff` + ЦЕЛЬ
      `local_power_goal_K3p` (порт `K6pPower.local_power_goal_K6p`, §4 k6p_power):
      zetaCoeff (K3P p) (q^k) = Σ_{i≤k} chi3p(p,q)^i; ground даёт все её ингредиенты
      (chi3p, `ground_goal_qr`, разветвлённые цели k3p_kd);
  `k3p_identity` — мультипликативность `chi3p`, coeff-identity; калибр —
      χ_{−12p} = χ_{−24p}·χ₈ (численно: k3p_reassess §3 блок 6);
  `k3p_final` — геометрия (residue = πh/√(12p)), hMinus3P, сборка
      `classNumber K3P = −S3/(12p)`; аналитика модуля 12p = 4·3·p (τ(χ₄) = 2i,
      τ(χ₃) = i√3 — импорт из k6p_final; CRT 4×3×p);
  `k3p_full_close` — 🎯 `main_goal` + витрины (h(−84)=4, h(−132)=4, h(−228)=4,
      h(−852)=8 при p = 7, 11, 19, 71).

0 sorry/axiom/admit/unsafe. Всё параметрически по p; гипотезы [Fact p.Prime],
[Fact (p % 4 = 3)] и p ≠ 3 (в спуске и целях характера). p = 3 исключён:
3p = 9 не бесквадратно (то же исключение, что в k6p).
-/

set_option maxHeartbeats 800000

noncomputable section

open scoped Polynomial NumberField
open Polynomial

namespace K3pGround

/-- χ_{−12p}(a) = χ₄(a)·(a/3)·(a/p) — характер Кронекера (−12p/·), ТРИ множителя
(в k6p было четыре: χ₄·χ₈·(·/3)·(·/p)). Значения: 0 на чётных a, на a ≡ 0 mod 3 и на
a ≡ 0 mod p; для a, взаимно простых с 6p: (−12p/a) = χ₄(a)·(a/3)·(a/p) (квадратичная
взаимность; p ≡ 3 mod 4; первый множитель χ₄ — от (−1/a) = χ₄(a), множители из 3 и p
дают χ₄(q)² = 1). Для a ≥ 1 эта функция задаёт характер Дирихле mod 12p, а
S3(p) = Σ_{a < 12p} χ_{−12p}(a)·a — числитель формулы Дирихле h(−3p) = −S3/(12p).
Проверено численно на полном периоде (k3p_reassess §3 блок 1). -/
def chi3p (p : ℕ) [Fact p.Prime] (a : ℤ) : ℤ :=
  ZMod.χ₄ a * legendreSym 3 a * legendreSym p a

-- =====================================================================
-- §0. АРИФМЕТИКА ПАРАМЕТРА: 3p БЕСКВАДРАТНО (p ≠ 3), 3p ≡ 1 (mod 4)
-- =====================================================================

/-- p ≡ 3 (mod 4) ⟹ p нечётно. -/
lemma p_odd_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p % 2 = 1 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≠ 2. -/
lemma p_ne_two_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : p ≠ 2 := by omega

/-- p ≡ 3 (mod 4) ⟹ p ≥ 3. -/
lemma p_ge_three_of_mod_four {p : ℕ} (hp3 : p % 4 = 3) : 3 ≤ p := by omega

/-- 3p ≡ 1 (mod 4) при p ≡ 3 (mod 4) — mod-4 класс спуска (в k6p было 6p ≡ 2 mod 4). -/
lemma three_p_mod_four {p : ℕ} (hp3 : p % 4 = 3) : (3 * p) % 4 = 1 := by omega

/-- 3 взаимно просто с p: p ≠ 2 (из p ≡ 3 mod 4) и p ≠ 3 (исключение конвейера). -/
lemma coprime_three_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Nat.Coprime 3 p := by
  have hp2 : p ≠ 2 := p_ne_two_of_mod_four hp3
  rw [Nat.coprime_comm]
  rw [(Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hd
  have hp_le : p ≤ 3 := Nat.le_of_dvd (by norm_num : (0 : ℕ) < 3) hd
  have hp_ge : 3 ≤ p := p_ge_three_of_mod_four hp3
  exact hp3' (by omega)

/-- 3p БЕСКВАДРАТНО (3 и p — различные простые, p ≠ 3): вход общего кирпича
спуска `QuadGeneric.int_of_sqfree_mul_sq_int` (m = 3p; в k6p-конвейере m = 6p).
Исключение p = 3 существенно: 3·3 = 9 = 3² не бесквадратно, и ℤ[√−27] ≠ 𝓞(ℚ(√−3)). -/
lemma squarefree_three_mul_p {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (hp3' : p ≠ 3) :
    Squarefree (3 * p) :=
  (Nat.squarefree_mul (coprime_three_p hp3 hp3')).mpr
    ⟨(show Nat.Prime 3 by norm_num).squarefree, (Fact.out : p.Prime).squarefree⟩

-- =====================================================================
-- §1. f3 = X² + 3p, ПОЛЕ K3P = ℚ(ω), ω² = −3p, σ: ω ↦ −ω, НОРМА
-- (instance-free ядро с явным параметром p)
-- =====================================================================

/-- f3 = X² + 3p : ℚ[X] — минимальный многочлен ω = √−3p (шаблон T2 без сдвига;
продолжение T2-линии: 2p (k2p) ↦ 6p (k6p) ↦ 3p (K3p)). -/
def f3 (p : ℕ) : ℚ[X] := X ^ 2 + C (3 * (p : ℚ))

/-- f3Z = X² + 3p : ℤ[X] — монический целый многочлен (для целости ω). -/
def f3Z (p : ℕ) : ℤ[X] := X ^ 2 + C (((3 * p : ℕ)) : ℤ)

lemma natDegree_quadZ_plus (c : ℤ) : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := by
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C c)]
  · simpa using (Polynomial.natDegree_X_pow (R := ℤ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f3Z_natDegree (p : ℕ) : (f3Z p).natDegree = 2 :=
  natDegree_quadZ_plus (((3 * p : ℕ)) : ℤ)

/-- f3Z моничен (старший коэффициент 1). -/
lemma f3Z_monic (p : ℕ) : (f3Z p).Monic := by
  unfold Monic leadingCoeff
  rw [f3Z_natDegree]
  simp [f3Z, coeff_X_pow]

lemma f3_natDegree (p : ℕ) : (f3 p).natDegree = 2 := by
  unfold f3
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (q := C (3 * (p : ℚ)))]
  · simpa using (Polynomial.natDegree_X_pow (R := ℚ) (n := 2))
  · rw [Polynomial.natDegree_C]
    norm_num

lemma f3_monic (p : ℕ) : (f3 p).Monic := by
  unfold Monic leadingCoeff
  rw [f3_natDegree]
  simp [f3, coeff_X_pow]

lemma f3_ne_zero (p : ℕ) : f3 p ≠ 0 := by
  intro h
  have hnd := f3_natDegree p
  rw [h, Polynomial.natDegree_zero] at hnd
  norm_num at hnd

/-- f3 — «чистый» X² + c: nextCoeff = 0 (tr ω = 0). -/
lemma f3_nextCoeff (p : ℕ) : (f3 p).nextCoeff = 0 := by
  rw [Polynomial.nextCoeff, f3_natDegree]
  norm_num
  simp [f3]

/-- НЕПРИВОДИМОСТЬ X² + c над ℚ при c > 0 (корень x даёт x² = −c < 0;
обобщение `QuadGeneric.fQ_irreducible_of_one_le` на шаблон T2; порт k6p_ground). -/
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

/-- НЕПРИВОДИМОСТЬ f3 = X² + 3p над ℚ (3p > 0). -/
theorem f3_irreducible {p : ℕ} [Fact p.Prime] : Irreducible (f3 p) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hc : (0 : ℚ) < 3 * (p : ℚ) := by
    have h : (0 : ℕ) < 3 * p := by omega
    exact_mod_cast h
  exact irreducible_quad_plus hc

/-- Экземпляр `Fact (Irreducible (f3 p))`: даёт `Field (K3P p)`,
`NumberField (K3P p)`, `IsDedekindDomain (𝓞 (K3P p))`. -/
instance k3pIrred {p : ℕ} [Fact p.Prime] : Fact (Irreducible (f3 p)) :=
  ⟨f3_irreducible⟩

/-- K3P p = ℚ(ω) = AdjoinRoot f3 — квадратичное поле ℚ(√−3p). -/
abbrev K3P (p : ℕ) : Type := AdjoinRoot (f3 p)

/-- ω = √−3p — корень f3 в K3P; ω² = −3p. -/
def omegaK3 (p : ℕ) : K3P p := AdjoinRoot.root (f3 p)

/-- Ключевое соотношение: ω² + 3p = 0 (в K3P). -/
lemma omegaK3_sq_add (p : ℕ) :
    omegaK3 p ^ 2 + algebraMap ℚ (K3P p) (3 * (p : ℚ)) = 0 := by
  have hcm : algebraMap ℚ (K3P p) (3 * (p : ℚ)) =
      AdjoinRoot.mk (f3 p) (C (3 * (p : ℚ))) := rfl
  rw [hcm]
  change AdjoinRoot.mk (f3 p) X ^ 2 + AdjoinRoot.mk (f3 p) (C (3 * (p : ℚ))) = 0
  rw [← map_pow (AdjoinRoot.mk (f3 p)) X 2, ← map_add]
  exact AdjoinRoot.mk_self

/-- ω² = −3p. -/
lemma omegaK3_sq (p : ℕ) :
    omegaK3 p ^ 2 = algebraMap ℚ (K3P p) (-(3 * (p : ℚ))) := by
  rw [show algebraMap ℚ (K3P p) (-(3 * (p : ℚ))) =
      -algebraMap ℚ (K3P p) (3 * (p : ℚ)) by rw [map_neg]]
  rw [eq_neg_iff_add_eq_zero]
  exact omegaK3_sq_add p

/-- КАСТ-леммы: коэффициенты (c : ℕ) как элементы K3P. -/
lemma coeff_cast_eq (p : ℕ) (c : ℕ) :
    (algebraMap ℤ (K3P p) (c : ℤ)) = algebraMap ℚ (K3P p) (c : ℚ) := by
  norm_num

lemma natCast_eq_ratCast (p : ℕ) (c : ℕ) :
    (algebraMap ℚ (K3P p) (c : ℚ)) = (c : K3P p) := by
  norm_num

/-- ω² + (3p : K3P) = 0 — нат-каст форма (для целости ω). -/
lemma omegaK3_sq_add_nat (p : ℕ) :
    omegaK3 p ^ 2 + ((3 * p : ℕ) : K3P p) = 0 := by
  have h : algebraMap ℚ (K3P p) (3 * (p : ℚ)) = ((3 * p : ℕ) : K3P p) := by
    rw [show (3 * (p : ℚ)) = ((3 * p : ℕ) : ℚ) by push_cast; ring]
    exact natCast_eq_ratCast p (3 * p)
  rw [← h]
  exact omegaK3_sq_add p

/-- ω цел над ℤ (корень монического f3Z = X² + 3p ∈ ℤ[X]). -/
lemma omegaK3_isIntegral (p : ℕ) : IsIntegral ℤ (omegaK3 p : K3P p) := by
  refine ⟨f3Z p, f3Z_monic p, ?_⟩
  show (f3Z p).eval₂ (algebraMap ℤ (K3P p)) (omegaK3 p) = 0
  show (X ^ 2 + C (((3 * p : ℕ)) : ℤ)).eval₂ (algebraMap ℤ (K3P p)) (omegaK3 p) = 0
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show algebraMap ℤ (K3P p) (((3 * p : ℕ)) : ℤ) = ((3 * p : ℕ) : K3P p) by
    rw [coeff_cast_eq p (3 * p), natCast_eq_ratCast p (3 * p)]]
  exact omegaK3_sq_add_nat p

/-- σ: ω ↦ −ω — нетривиальный автоморфизм K3P (комплексное сопряжение в ℚ(√−3p));
условие подъёма: f3(−ω) = ω² + 3p = 0. -/
lemma sigmaRootCondition (p : ℕ) :
    (f3 p).eval₂ (algebraMap ℚ (K3P p)) (-omegaK3 p) = 0 := by
  show (X ^ 2 + C (3 * (p : ℚ))).eval₂ (algebraMap ℚ (K3P p)) (-omegaK3 p) = 0
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
  rw [show (-omegaK3 p) ^ 2 = omegaK3 p ^ 2 by ring]
  exact omegaK3_sq_add p

/-- σ: кольцевой гомоморфизм K3P с σ(ω) = −ω. -/
noncomputable def sigmaK3 (p : ℕ) : K3P p →+* K3P p :=
  AdjoinRoot.lift (algebraMap ℚ (K3P p)) (-omegaK3 p) (sigmaRootCondition p)

@[simp] lemma sigmaK3_omega (p : ℕ) : sigmaK3 p (omegaK3 p) = -omegaK3 p := by
  simp only [sigmaK3, omegaK3]
  exact AdjoinRoot.lift_root (h := sigmaRootCondition p)

/-- σ — инволюция на ω (σ(σ(ω)) = ω). -/
lemma sigmaK3_sq_omega (p : ℕ) : sigmaK3 p (sigmaK3 p (omegaK3 p)) = omegaK3 p := by
  rw [sigmaK3_omega, map_neg, sigmaK3_omega, neg_neg]

/-- `of` совпадает с `algebraMap` (rfl-равенство из `AdjoinRoot.algebraMap_eq`). -/
lemma of_eq_algebraMap (p : ℕ) :
    AdjoinRoot.of (f3 p) = algebraMap ℚ (K3P p) :=
  (AdjoinRoot.algebraMap_eq (f := f3 p)).symm

/-- σ фиксирует ℚ. -/
lemma sigmaK3_algebraMap (p : ℕ) (q : ℚ) :
    sigmaK3 p (algebraMap ℚ (K3P p) q) = algebraMap ℚ (K3P p) q := by
  have h := AdjoinRoot.lift_of (f := f3 p) (i := algebraMap ℚ (K3P p))
      (a := -omegaK3 p) (h := sigmaRootCondition p) (x := q)
  simpa only [sigmaK3, of_eq_algebraMap p] using h

/-- σ ℚ-полулинеен (совместим с ℚ-скалярами). -/
lemma sigmaK3_smul (p : ℕ) (q : ℚ) (x : K3P p) :
    sigmaK3 p (q • x) = q • sigmaK3 p x := by
  simp only [Algebra.smul_def, map_mul, sigmaK3_algebraMap]

/-- σ на координатах (a + bω): σ(a + bω) = a − bω. -/
lemma sigmaK3_coord (p : ℕ) (u v : ℚ) :
    sigmaK3 p (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) =
      algebraMap ℚ (K3P p) u - algebraMap ℚ (K3P p) v * omegaK3 p := by
  rw [map_add, map_mul, sigmaK3_algebraMap, sigmaK3_algebraMap, sigmaK3_omega]
  ring

/-- x + σ(x) = 2u для x = u + vω (след). -/
lemma add_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) +
        sigmaK3 p (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) =
      algebraMap ℚ (K3P p) (u + u) := by
  rw [sigmaK3_coord]
  simp only [map_add]
  ring

/-- x − σ(x) = 2vω для x = u + vω. -/
lemma sub_sigma_coord (p : ℕ) (u v : ℚ) :
    (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) -
        sigmaK3 p (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) =
      algebraMap ℚ (K3P p) (v + v) * omegaK3 p := by
  rw [sigmaK3_coord]
  simp only [map_add]
  ring

/-- (6) ФОРМА НОРМЫ: (a + bω)·(a − bω) = a² + 3p·b² (T2: нет среднего члена ab). -/
theorem norm_coord (p : ℕ) (a b : ℚ) :
    (algebraMap ℚ (K3P p) a + algebraMap ℚ (K3P p) b * omegaK3 p) *
        (algebraMap ℚ (K3P p) a - algebraMap ℚ (K3P p) b * omegaK3 p) =
      algebraMap ℚ (K3P p) (a ^ 2 + 3 * (p : ℚ) * b ^ 2) := by
  rw [show (algebraMap ℚ (K3P p) a + algebraMap ℚ (K3P p) b * omegaK3 p) *
        (algebraMap ℚ (K3P p) a - algebraMap ℚ (K3P p) b * omegaK3 p) =
      (algebraMap ℚ (K3P p) a) ^ 2 - (algebraMap ℚ (K3P p) b) ^ 2 * omegaK3 p ^ 2 by ring]
  rw [omegaK3_sq]
  rw [show (algebraMap ℚ (K3P p) a) ^ 2 = algebraMap ℚ (K3P p) (a ^ 2) by rw [← map_pow]]
  rw [show (algebraMap ℚ (K3P p) b) ^ 2 = algebraMap ℚ (K3P p) (b ^ 2) by rw [← map_pow]]
  rw [← map_mul, ← map_sub]
  congr 1
  ring

/-- (v·2)²·(−3p) = ((v+v)ω)² — квадрат «мнимой части». -/
lemma sq_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K3P p) (v + v) * omegaK3 p) ^ 2 =
      algebraMap ℚ (K3P p) ((v + v) ^ 2 * (-(3 * (p : ℚ)))) := by
  rw [show (algebraMap ℚ (K3P p) (v + v) * omegaK3 p) ^ 2 =
      (algebraMap ℚ (K3P p) (v + v)) ^ 2 * omegaK3 p ^ 2 by ring]
  rw [show (algebraMap ℚ (K3P p) (v + v)) ^ 2 =
      algebraMap ℚ (K3P p) ((v + v) ^ 2) by rw [← map_pow]]
  rw [omegaK3_sq]
  rw [← map_mul]

/-- (v·2)·(−3p) = ((v+v)ω)·ω — произведение «мнимой части» и ω. -/
lemma mul_coord (p : ℕ) (v : ℚ) :
    (algebraMap ℚ (K3P p) (v + v) * omegaK3 p) * omegaK3 p =
      algebraMap ℚ (K3P p) ((v + v) * (-(3 * (p : ℚ)))) := by
  calc (algebraMap ℚ (K3P p) (v + v) * omegaK3 p) * omegaK3 p
      = algebraMap ℚ (K3P p) (v + v) * omegaK3 p ^ 2 := by ring
    _ = algebraMap ℚ (K3P p) (v + v) * algebraMap ℚ (K3P p) (-(3 * (p : ℚ))) := by
          rw [omegaK3_sq]
    _ = algebraMap ℚ (K3P p) ((v + v) * (-(3 * (p : ℚ)))) := by rw [← map_mul]

/-- ПАРИТЕТ (НОВЫЙ mod-4 шаг спуска K3p; в k6p было «¬ 4 ∣ T² + 2»).
Вспомогательный факт: 4 ∤ T² + 1 (квадраты в ZMod 4 равны 0 или 1). -/
lemma not_four_dvd_sq_add_one (T : ℤ) : ¬ (4 : ℤ) ∣ T ^ 2 + 1 := by
  intro h
  have h43 : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
  obtain ⟨w, hw⟩ := h
  have h0 : ((T : ZMod 4)) ^ 2 + 1 = 0 := by
    have hc : ((T ^ 2 + 1 : ℤ) : ZMod 4) = 0 := by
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

/-- ПАРИТЕТ 3p ≡ 1 (mod 4) (порт k6p_ground.parity_step с другим mod-4 классом).
Из 4N = T² + 3p·t² при p ≡ 3 (mod 4) следует чётность t и T:
если t нечётно, то t² ≡ 1 (mod 4) и 3p ≡ 1 (mod 4), откуда T² + 1 ≡ 0 (mod 4),
т.е. T² ≡ 3 (mod 4) — невозможно (квадраты ≡ 0, 1 mod 4). -/
lemma parity_step_3p {p T t N : ℤ} (hp4 : p % 4 = 3) (h : 4 * N = T ^ 2 + 3 * p * t ^ 2) :
    t % 2 = 0 ∧ T % 2 = 0 := by
  have hte : t % 2 = 0 := by
    by_contra hne
    have hodd : t % 2 = 1 := by omega
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q + 1 := ⟨t / 2, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s : ℤ, 3 * p = 4 * s + 1 := ⟨(3 * p - 1) / 4, by omega⟩
    have hkey : T ^ 2 + 1 = 4 * (N - (4 * s * (q ^ 2 + q) + s + q ^ 2 + q)) := by
      have ht2 : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hq]; ring
      have h3pt : 3 * p * t ^ 2 = 4 * (4 * s * (q ^ 2 + q) + s + q ^ 2 + q) + 1 := by
        rw [hs, ht2]
        ring
      have hT : T ^ 2 = 4 * N - 3 * p * t ^ 2 := by linarith [h]
      rw [hT, h3pt]
      ring
    exact not_four_dvd_sq_add_one T ⟨_, hkey⟩
  have hTe : T % 2 = 0 := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, t = 2 * q := ⟨t / 2, by omega⟩
    have hT : T ^ 2 = 4 * (N - 3 * p * q ^ 2) := by
      have ht2 : t ^ 2 = 4 * q ^ 2 := by rw [hq]; ring
      have hT' : T ^ 2 = 4 * N - 3 * p * t ^ 2 := by linarith [h]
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
-- §2. ЦЕЛОСТЬ ω И СПУСК 𝓞(K3p): [Fact p.Prime]
-- =====================================================================

variable {p : ℕ} [Fact p.Prime]

example : Field (K3P p) := inferInstance
example : NumberField (K3P p) := inferInstance

/-- ω как элемент кольца целых 𝓞(K3P). -/
def omegaK3_int (p : ℕ) [Fact p.Prime] : 𝓞 (K3P p) :=
  ⟨omegaK3 p, omegaK3_isIntegral p⟩

@[simp] lemma coe_omegaK3_int : (omegaK3_int p : K3P p) = omegaK3 p := rfl

/-- [K3P : ℚ] = 2. -/
lemma finrank_K3P : Module.finrank ℚ (K3P p) = 2 := by
  change Module.finrank ℚ (AdjoinRoot (f3 p)) = 2
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p))]
  rw [AdjoinRoot.powerBasis_dim]
  exact f3_natDegree p

/-- minpoly ℚ ω = f3 = X² + 3p. -/
lemma minpoly_omegaK3 : minpoly ℚ (omegaK3 p) = f3 p := by
  have hgen : omegaK3 p = (AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p)).gen := by
    simp [omegaK3]
  rw [hgen]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (K := ℚ) (f := f3 p) (f3_monic p)

/-- tr 1 = 2. -/
lemma trace_one_K3 : Algebra.trace ℚ (K3P p) (1 : K3P p) = 2 := by
  have h := Algebra.trace_algebraMap (R := ℚ) (S := K3P p) (x := (1 : ℚ))
  rw [show algebraMap ℚ (K3P p) (1 : ℚ) = (1 : K3P p) by simp] at h
  rw [finrank_K3P] at h
  norm_num at h
  exact h

/-- tr ω = 0 (nextCoeff f3 = 0; T2-отличие от T1, где tr ω = 1). -/
lemma trace_omegaK3 : Algebra.trace ℚ (K3P p) (omegaK3 p) = 0 := by
  have hgen : (AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p)).gen = omegaK3 p := by
    simp [omegaK3]
  have ht := PowerBasis.trace_gen_eq_nextCoeff_minpoly (K := ℚ) (S := K3P p)
    (pb := AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p))
  rw [hgen] at ht
  calc Algebra.trace ℚ (K3P p) (omegaK3 p) = -(minpoly ℚ (omegaK3 p)).nextCoeff := ht
    _ = -(f3 p).nextCoeff := by rw [minpoly_omegaK3]
    _ = 0 := by rw [f3_nextCoeff]; norm_num

/-- tr ω² = −6p (ω² = −3p ⟹ след = −2·(3p)). -/
lemma trace_omegaK3_sq :
    Algebra.trace ℚ (K3P p) (omegaK3 p ^ 2) = -(((6 * p : ℕ)) : ℚ) := by
  have htr_c : Algebra.trace ℚ (K3P p) (algebraMap ℚ (K3P p) (3 * (p : ℚ))) =
      (((6 * p : ℕ)) : ℚ) := by
    have h := Algebra.trace_algebraMap (R := ℚ) (S := K3P p) (x := (3 * (p : ℚ)))
    rw [finrank_K3P] at h
    have h2 : Algebra.trace ℚ (K3P p) (algebraMap ℚ (K3P p) (3 * (p : ℚ))) =
        2 * (3 * (p : ℚ)) := by simpa using h
    rw [h2]
    push_cast
    ring
  have hsq : omegaK3 p ^ 2 = -(algebraMap ℚ (K3P p) (3 * (p : ℚ))) := by
    rw [omegaK3_sq]
    exact map_neg (algebraMap ℚ (K3P p)) (3 * (p : ℚ))
  calc Algebra.trace ℚ (K3P p) (omegaK3 p ^ 2)
      = Algebra.trace ℚ (K3P p) (-(algebraMap ℚ (K3P p) (3 * (p : ℚ)))) := by rw [hsq]
    _ = -Algebra.trace ℚ (K3P p) (algebraMap ℚ (K3P p) (3 * (p : ℚ))) := by
          exact map_neg (Algebra.trace ℚ (K3P p)) (algebraMap ℚ (K3P p) (3 * (p : ℚ)))
    _ = -(((6 * p : ℕ)) : ℚ) := by rw [htr_c]

/-- Представление любого элемента K3P в ℚ-базисе (1, ω). -/
lemma coord_two (z : K3P p) :
    ∃ u v : ℚ, z = algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p := by
  let pb : PowerBasis ℚ (K3P p) := AdjoinRoot.powerBasis (K := ℚ)
    (f := f3 p) (f3_ne_zero p)
  have hdim : pb.dim = 2 := by
    change (AdjoinRoot.powerBasis (K := ℚ) (f := f3 p) (f3_ne_zero p)).dim = 2
    rw [AdjoinRoot.powerBasis_dim]
    exact f3_natDegree p
  let e : Fin pb.dim ≃ Fin 2 := finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (K3P p) := pb.basis.reindex e
  have hb0 : b 0 = (1 : K3P p) := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (0 : Fin 2) = ⟨0, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow]
    simp
  have hb1 : b 1 = omegaK3 p := by
    rw [Module.Basis.reindex_apply]
    have he : e.symm (1 : Fin 2) = ⟨1, by rw [hdim]; norm_num⟩ := by
      rw [finCongr_symm_apply]
      ext <;> simp
    rw [he, pb.basis_eq_pow, pow_one]
    change AdjoinRoot.root (f3 p) = omegaK3 p
    rfl
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  calc z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    _ = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by rw [Fin.sum_univ_two]
    _ = b.repr z 0 • (1 : K3P p) + b.repr z 1 • omegaK3 p := by rw [hb0, hb1]
    _ = algebraMap ℚ (K3P p) (b.repr z 0) +
          algebraMap ℚ (K3P p) (b.repr z 1) * omegaK3 p := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one]
          rfl

/-- Рациональное, целое над ℤ, — целое (теорема о целых корнях монического многочлена). -/
lemma rat_integer_of_isIntegral {x : ℚ} (hx : IsIntegral ℤ x) : ∃ n : ℤ, (n : ℚ) = x := by
  rcases hx with ⟨q, hq, hr⟩
  rcases exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) hq hr with ⟨n, hn, _⟩
  exact ⟨n, by simpa using hn.symm⟩

/-- Спуск целости из K3P в ℚ. -/
lemma isIntegral_rat_of_alg {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K3P p) x)) :
    IsIntegral ℤ x := by
  have hInj : Function.Injective (algebraMap ℚ (K3P p)) := by
    intro a b hab
    by_contra hne
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hzero : algebraMap ℚ (K3P p) (a - b) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hone : (1 : K3P p) = 0 := by
      have h1 := congrArg (algebraMap ℚ (K3P p)) (mul_inv_cancel₀ hab')
      rw [map_mul, hzero, zero_mul] at h1
      simpa using h1
    exact one_ne_zero hone
  rcases hx with ⟨q, hq, h0⟩
  refine ⟨q, hq, ?_⟩
  apply hInj
  rw [map_zero]
  have hT : (algebraMap ℚ (K3P p)).comp (algebraMap ℤ ℚ) = algebraMap ℤ (K3P p) := by
    apply RingHom.ext_int
  have heq : algebraMap ℚ (K3P p) (eval₂ (algebraMap ℤ ℚ) x q) =
      eval₂ (algebraMap ℤ (K3P p)) (algebraMap ℚ (K3P p) x) q := by
    rw [Polynomial.hom_eval₂]
    rw [hT]
  rw [heq]
  simpa [aeval_def] using h0

/-- Рациональное из K3P, целое над ℤ, — целое. -/
lemma int_of_isIntegral_rat {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (K3P p) x)) :
    ∃ n : ℤ, (n : ℚ) = x :=
  rat_integer_of_isIntegral (isIntegral_rat_of_alg hx)

/-- Целое число цело над ℤ как рациональное. -/
lemma isIntegral_int_rat (k : ℤ) : IsIntegral ℤ (k : ℚ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := k))

/-- Элемент 𝓞 для целого коэффициента. -/
def int_elem (k : ℤ) : 𝓞 (K3P p) :=
  ⟨algebraMap ℚ (K3P p) (k : ℚ),
    map_isIntegral_int (f := algebraMap ℚ (K3P p)) (isIntegral_int_rat k)⟩

@[simp] lemma coe_int_elem (k : ℤ) :
    (int_elem (p := p) k : K3P p) = algebraMap ℚ (K3P p) (k : ℚ) := rfl

/-- ОБРАЗ ЦЕЛОГО ПОД σ ЦЕЛ. -/
def sigmaK3_int (y : 𝓞 (K3P p)) : 𝓞 (K3P p) :=
  ⟨sigmaK3 p (y : K3P p), map_isIntegral_int (f := sigmaK3 p) y.2⟩

@[simp] lemma coe_sigmaK3_int (y : 𝓞 (K3P p)) :
    (sigmaK3_int y : K3P p) = sigmaK3 p (y : K3P p) := rfl

/-- 1 как элемент 𝓞. -/
def Oe0 (p : ℕ) [Fact p.Prime] : 𝓞 (K3P p) :=
  ⟨(1 : K3P p), by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K3P p) (x := (1 : ℤ)))⟩

@[simp] lemma coe_Oe0 : (Oe0 p : K3P p) = 1 := rfl

/-- Дискриминант ℚ-базиса (1, ω): матрица следов [[2, 0], [0, −6p]], det = −12p
(в T1 det = 1−4c; здесь «чистое» −12p = 4·(−3p)). -/
theorem discr_of_basis (b : Module.Basis (Fin 2) ℚ (K3P p))
    (hb0 : b 0 = (1 : K3P p)) (hb1 : b 1 = omegaK3 p) :
    Algebra.discr ℚ b = -(((12 * p : ℕ)) : ℚ) := by
  have h00 : Algebra.trace ℚ (K3P p) (b 0 * b 0) = 2 := by
    rw [hb0]
    simpa using trace_one_K3
  have h01 : Algebra.trace ℚ (K3P p) (b 0 * b 1) = 0 := by
    rw [hb0, hb1]
    simpa using trace_omegaK3
  have h10 : Algebra.trace ℚ (K3P p) (b 1 * b 0) = 0 := by
    rw [hb1, hb0]
    simpa using trace_omegaK3
  have h11 : Algebra.trace ℚ (K3P p) (b 1 * b 1) = -(((6 * p : ℕ)) : ℚ) := by
    rw [hb1]
    simpa [pow_two] using trace_omegaK3_sq
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [h00, h01, h10, h11]
  ring

/-- (5) ЕСЛИ (1, ω) — ℤ-базис 𝓞(K3p), ТО discr K3p = −12p (замыкание
`ground_goal_discr`): локализация ℤ-базиса в ℚ-базис + discr_of_basis.
Замечание: −12p = 4·(−3p) — ФУНДАМЕНТАЛЬНЫЙ дискриминант (T2-случай d ≡ 3 mod 4:
−3p ≡ 3 (mod 4) бесквадратно; характерный класс −12p ≡ 12 (mod 16)). -/
theorem discr_field_of_obasis (b : Module.Basis (Fin 2) ℤ (𝓞 (K3P p)))
    (hb0 : (b 0 : K3P p) = 1) (hb1 : (b 1 : K3P p) = omegaK3 p) :
    NumberField.discr (K3P p) = -(((12 * p : ℕ)) : ℤ) := by
  let bQ' : Module.Basis (Fin 2) ℚ (K3P p) :=
    b.localizationLocalization ℚ (nonZeroDivisors ℤ) (K3P p)
  have hbQ0 : bQ' 0 = (1 : K3P p) := by simpa [bQ', hb0]
  have hbQ1 : bQ' 1 = omegaK3 p := by simpa [bQ', hb1]
  have hdiscrQ : Algebra.discr ℚ bQ' = -(((12 * p : ℕ)) : ℚ) :=
    discr_of_basis bQ' hbQ0 hbQ1
  have hdiscrZ : Algebra.discr ℤ b = -(((12 * p : ℕ)) : ℤ) := by
    have hloc : (Algebra.discr ℤ b : ℚ) = Algebra.discr ℚ bQ' := by
      have h := Algebra.discr_localizationLocalization (R := ℤ) (Rₘ := ℚ)
        (Sₘ := K3P p) (M := nonZeroDivisors ℤ) b
      simpa [bQ'] using h.symm
    have hd : (Algebra.discr ℤ b : ℚ) = ((-(((12 * p : ℕ)) : ℤ)) : ℚ) := by
      rw [hloc, hdiscrQ]
      push_cast
      ring
    exact Rat.intCast_injective hd
  exact (NumberField.discr_eq_discr (K3P p) b).symm.trans hdiscrZ

/-- 𝓞(K3p) дедекиндово (автоматически для числового поля). -/
theorem ringOfIntegers_isDedekind : IsDedekindDomain (𝓞 (K3P p)) := inferInstance

-- =====================================================================
-- §3. СПУСК (паритет 3p ≡ 1 mod 4) И ЦЕЛИ ЗАЗЕМЛЕНИЯ: [Fact (p % 4 = 3)], p ≠ 3
-- =====================================================================

variable [Fact (p % 4 = 3)]

/-- СПУСК (2u ∈ ℤ): x + σx = 2u ∈ 𝓞 ∩ ℚ. -/
lemma two_u_integer_of_integral {x0 : 𝓞 (K3P p)} {u v : ℚ}
    (hz : (x0 : K3P p) = algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) :
    ∃ T : ℤ, (T : ℚ) = u + u := by
  let y0 : 𝓞 (K3P p) := x0 + sigmaK3_int x0
  have hy : (y0 : K3P p) = algebraMap ℚ (K3P p) (u + u) := by
    change (x0 : K3P p) + sigmaK3 p (x0 : K3P p) = algebraMap ℚ (K3P p) (u + u)
    rw [hz]
    exact add_sigma_coord p u v
  exact int_of_isIntegral_rat (by rw [← hy]; exact y0.2)

/-- СПУСК (2v ∈ ℤ): через ОБЩИЙ КИРПИЧ `QuadGeneric.int_of_sqfree_mul_sq_int`
с m = 3p (3p бесквадратно при p ≠ 3): из целости (x−σx)² и (x−σx)·ω получаем
(3p)·(v+v) ∈ ℤ и (3p)·(v+v)² ∈ ℤ ⟹ 2v ∈ ℤ. -/
lemma two_v_integer_of_integral {x0 : 𝓞 (K3P p)} {u v : ℚ} (hp3' : p ≠ 3)
    (hz : (x0 : K3P p) = algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) :
    ∃ t : ℤ, (t : ℚ) = v + v := by
  let y0 : 𝓞 (K3P p) := x0 - sigmaK3_int x0
  have hy : (y0 : K3P p) = algebraMap ℚ (K3P p) (v + v) * omegaK3 p := by
    change (x0 : K3P p) - sigmaK3 p (x0 : K3P p) = _
    rw [hz]
    exact sub_sigma_coord p u v
  have hsq : ((y0 * y0 : 𝓞 (K3P p)) : K3P p) =
      algebraMap ℚ (K3P p) ((v + v) ^ 2 * (-(3 * (p : ℚ)))) := by
    change (y0 : K3P p) * (y0 : K3P p) = _
    rw [hy]
    simpa [pow_two] using sq_coord p v
  have hmul : ((y0 * omegaK3_int p : 𝓞 (K3P p)) : K3P p) =
      algebraMap ℚ (K3P p) ((v + v) * (-(3 * (p : ℚ)))) := by
    change (y0 : K3P p) * omegaK3 p = _
    rw [hy]
    exact mul_coord p v
  have h1 : ∃ k : ℤ, (k : ℚ) = (((3 * p : ℕ)) : ℚ) * (v + v) := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K3P p) ((v + v) * (-(3 * (p : ℚ))))) := by
      rw [← hmul]
      exact (y0 * omegaK3_int p).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  have h2 : ∃ n : ℤ, (n : ℚ) = (((3 * p : ℕ)) : ℚ) * (v + v) ^ 2 := by
    have hint : IsIntegral ℤ (algebraMap ℚ (K3P p) ((v + v) ^ 2 * (-(3 * (p : ℚ))))) := by
      rw [← hsq]
      exact (y0 * y0).2
    obtain ⟨n, hn⟩ := int_of_isIntegral_rat hint
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    push_cast
    ring
  exact QuadGeneric.int_of_sqfree_mul_sq_int
    (squarefree_three_mul_p (Fact.out : p % 4 = 3) hp3') h1 h2

/-- ИТОГ СПУСКА: координаты x = u + vω целого элемента — целые:
u, v ∈ ½ℤ из следа и кирпича, затем паритет нормы N = u² + 3p·v² ∈ ℤ
даёт 4N = T² + 3p·t² (T = 2u, t = 2v) ⟹ t, T чётны (НОВЫЙ mod-4 шаг: 3p ≡ 1). -/
lemma uv_integer_of_integral (x0 : 𝓞 (K3P p)) {u v : ℚ} (hp3' : p ≠ 3)
    (hz : (x0 : K3P p) = algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) :
    (∃ a : ℤ, (a : ℚ) = u) ∧ (∃ b : ℤ, (b : ℚ) = v) := by
  obtain ⟨T, hT⟩ := two_u_integer_of_integral (x0 := x0) hz
  obtain ⟨t, ht⟩ := two_v_integer_of_integral (x0 := x0) hp3' hz
  let z0 : 𝓞 (K3P p) := x0 * sigmaK3_int x0
  have hzN : (z0 : K3P p) =
      algebraMap ℚ (K3P p) (u ^ 2 + 3 * (p : ℚ) * v ^ 2) := by
    change (x0 : K3P p) * sigmaK3 p (x0 : K3P p) = _
    have hσ : sigmaK3 p (algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p) =
        algebraMap ℚ (K3P p) u - algebraMap ℚ (K3P p) v * omegaK3 p :=
      sigmaK3_coord p u v
    rw [hz, hσ]
    exact norm_coord p u v
  obtain ⟨N, hN⟩ := int_of_isIntegral_rat (x := u ^ 2 + 3 * (p : ℚ) * v ^ 2)
    (by rw [← hzN]; exact z0.2)
  have hT2 : (T : ℚ) = 2 * u := by rw [hT]; ring
  have ht2 : (t : ℚ) = 2 * v := by rw [ht]; ring
  have h4 : 4 * N = T ^ 2 + 3 * (p : ℤ) * t ^ 2 := by
    apply Rat.intCast_injective
    push_cast
    rw [hN, hT2, ht2]
    ring
  have hp4z : (p : ℤ) % 4 = 3 := by
    have h : p % 4 = 3 := Fact.out
    omega
  obtain ⟨hte, hTe⟩ := parity_step_3p (p := (p : ℤ)) hp4z h4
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

/-- (4) ИТОГ СПУСКА: каждый целый элемент 𝓞(K3P) имеет координаты a + b·ω, a,b ∈ ℤ
(T2-случай d = −3p ≡ 3 mod 4: полуцелые координаты не дают целых элементов, т.к.
3p ≡ 1 mod 4; исключение p = 3 необходимо: ℤ[√−27] ≠ 𝓞(ℚ(√−3))). -/
lemma integral_basis_coord (x0 : 𝓞 (K3P p)) (hp3' : p ≠ 3) : ∃ a b : ℤ,
    (x0 : K3P p) = algebraMap ℚ (K3P p) (a : ℚ) +
      algebraMap ℚ (K3P p) (b : ℚ) * omegaK3 p := by
  rcases coord_two (x0 : K3P p) with ⟨u, v, hz⟩
  rcases uv_integer_of_integral (x0 := x0) hp3' hz with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨a, b, ?_⟩
  rw [hz]
  have hz' : algebraMap ℚ (K3P p) u + algebraMap ℚ (K3P p) v * omegaK3 p =
      algebraMap ℚ (K3P p) ↑a + algebraMap ℚ (K3P p) ↑b * omegaK3 p := by
    rw [← ha, ← hb]
  exact hz'

-- ---------------------------------------------------------------------
-- §3b. ЦЕЛИ ЗАЗЕМЛЕНИЯ И ЦЕЛИ СЛЕДУЮЩИХ ФАЙЛОВ
-- ---------------------------------------------------------------------

/-- ЦЕЛЬ (k3p_kd/basis_close/full_close): (1, ω) — ℤ-базис 𝓞(K3p), т.е. 𝓞 = ℤ[ω]
(максимальный порядок БЕЗ сдвига: discr ℤ[ω] = −12p — фундаментальный дискриминант,
т.к. −3p ≡ 3 mod 4 бесквадратно и D = 4·(−3p) = −12p). Отсутствующий шаг — линейная
независимость (1, ω) над ℤ (общей теоремы «бесквадратный discr minpoly ⟹ 𝓞 = ℤ[α]»
в mathlib @5aedf732 нет; та же ситуация в param/k2p/k5p/k6p ground). -/
def ground_goal_obasis : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (K3P p)),
    (b 0 : K3P p) = 1 ∧ (b 1 : K3P p) = omegaK3 p

/-- ЦЕЛЬ: 𝓞(K3p) = ℤ[ω] (минимальный многочлен ω: f3 = X² + 3p). -/
def ground_goal_ringOfIntegers : Prop :=
  Algebra.adjoin ℤ ({omegaK3_int p} : Set (𝓞 (K3P p))) = ⊤

/-- ЦЕЛЬ (фундаментальный дискриминант): NumberField.discr K3P = −12p
(−12p = 4·(−3p) с −3p ≡ 3 mod 4 бесквадратным; k3p_reassess §1–§2). -/
def ground_goal_discr : Prop :=
  NumberField.discr (K3P p) = -(((12 * p : ℕ)) : ℤ)

/-- ЦЕЛЬ k3p_qr (критерий Кронекера–Лежандра): для простого q ∉ {2, 3, p}
f3 имеет корень mod q ⟺ χ_{−12p}(q) = χ₄(q)·(q/3)·(q/p) = `chi3p` p q = 1.
q = 2, q = 3 и q = p — РАЗВЕТВЛЕНЫ: у q = 2 двойной корень x = 1
(f3 ≡ X² + 1 ≡ (X−1)² mod 2 — отличие от k6p, где корень 0), у q = 3 и q = p —
двойной корень x = 0; χ(2) = χ(3) = χ(p) = 0. -/
def ground_goal_qr (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p →
    ((∃ r : ZMod q, (f3Z p).eval₂ (Int.castRingHom (ZMod q)) r = 0) ↔
      chi3p p (q : ℤ) = 1)

/-- ЦЕЛЬ k3p_kd: 2 РАЗВЕТВЛЕНО: 2·𝓞 = 𝔭₂² (f3 ≡ X² + 1 ≡ (X−1)² mod 2 — двойной
корень 1, идеал 𝔭₂ = (2, ω−1); НОВАЯ ветвь vs k6p, где корень 0). -/
def ground_goal_ramified_two : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K3P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((2 : ℤ) : 𝓞 (K3P p))} : Set (𝓞 (K3P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k3p_kd: 3 РАЗВЕТВЛЕНО: 3·𝓞 = 𝔭₃² (f3 ≡ X² mod 3, двойной корень x = 0;
«слой тройки» полностью разделён с k6p). -/
def ground_goal_ramified_three : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K3P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((3 : ℤ) : 𝓞 (K3P p))} : Set (𝓞 (K3P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k3p_kd: p разветвлено: p·𝓞 = 𝔭_p² (f3 mod p = X², корень x = 0). -/
def ground_goal_ramified_p : Prop :=
  ∃ 𝔭 : Ideal (𝓞 (K3P p)), 𝔭.IsPrime ∧
    (Ideal.span ({((p : ℤ) : 𝓞 (K3P p))} : Set (𝓞 (K3P p)))) = 𝔭 ^ 2

/-- ЦЕЛЬ k3p_kd (split): при χ_{−12p}(q) = 1 простые q ∉ {2,3,p} расщепляются:
q·𝓞 = 𝔮₁𝔮₂. Двойственная цель inert — χ = −1, q·𝓞 простое. -/
def ground_goal_split (q : ℕ) [Fact q.Prime] : Prop :=
  q ≠ 2 → q ≠ 3 → q ≠ p → chi3p p (q : ℤ) = 1 →
    ∃ 𝔮₁ 𝔮₂ : Ideal (𝓞 (K3P p)), 𝔮₁.IsPrime ∧ 𝔮₂.IsPrime ∧
      (Ideal.span ({((q : ℤ) : 𝓞 (K3P p))} : Set (𝓞 (K3P p)))) = 𝔮₁ * 𝔮₂

/-- ГЛАВНАЯ ЦЕЛЬ K3p-конвейера (k3p_full_close, `k3p_reassess.md` §5.1): для всех
простых p ≡ 3 (mod 4), p ≠ 3, число классов h(−3p) = h(−12p) = classNumber (K3P p)
вычисляется суммой Дирихле hMinus3P p = −S3(p)/(12p), S3(p) = Σ_{a < 12p} χ_{−12p}(a)·a
(аналог `K6pGround.main_goal` с 24p ↦ 12p и тремя множителями характера). -/
def main_goal (hMinus3P : ℕ → ℚ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)], p ≠ 3 →
    (NumberField.classNumber (K3P p) : ℚ) = hMinus3P p

end K3pGround

-- =====================================================================
-- §5. ЧИСЛЕННЫЕ ВИТРИНЫ (p = 7, 11, 19) И СВЕРКИ
-- =====================================================================

namespace K3pGround

/-- Витрина p = 7: f3 = X² + 21, дискриминант 0 − 4·21 = −84 (h(−84) = 4, S3 = −336). -/
example : f3 7 = X ^ 2 + C (21 : ℚ) := by norm_num [f3]

/-- Витрина p = 11: f3 = X² + 33, дискриминант −132 (h(−132) = 4, S3 = −528). -/
example : f3 11 = X ^ 2 + C (33 : ℚ) := by norm_num [f3]

/-- Витрина p = 19: f3 = X² + 57, дискриминант −228 (h(−228) = 4, S3 = −912). -/
example : f3 19 = X ^ 2 + C (57 : ℚ) := by norm_num [f3]

/-- Численные дискриминанты: −4·(3p) = −12p для p = 7, 11, 19. -/
example : (0 : ℚ) - 4 * (3 * ((7 : ℕ) : ℚ)) = -84 := by norm_num
example : (0 : ℚ) - 4 * (3 * ((11 : ℕ) : ℚ)) = -132 := by norm_num
example : (0 : ℚ) - 4 * (3 * ((19 : ℕ) : ℚ)) = -228 := by norm_num

/-- −12p ≡ 12 (mod 16) при p ≡ 3 (mod 4): фундаментальность дискриминанта
D = 4·(−3p) (−3p ≡ 3 mod 4; числа 7, 11, 19). -/
example : (-12 * 7 : ℤ) % 16 = 12 := by norm_num
example : (-12 * 11 : ℤ) % 16 = 12 := by norm_num
example : (-12 * 19 : ℤ) % 16 = 12 := by norm_num

/-- 3p бесквадратно: p = 7, 11, 19 (вход спуска через кирпич
`int_of_sqfree_mul_sq_int`; p ≠ 3 существенно). -/
example : Squarefree (3 * 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact squarefree_three_mul_p (p := 7) (by norm_num) (by norm_num)
example : Squarefree (3 * 11) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact squarefree_three_mul_p (p := 11) (by norm_num) (by norm_num)
example : Squarefree (3 * 19) := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact squarefree_three_mul_p (p := 19) (by norm_num) (by norm_num)

/-- p = 7: f3 неприводим над ℚ (инстанс `irreducible_quad_plus`). -/
example : Irreducible (f3 7) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact f3_irreducible

/-- χ_{−12p} численно: p = 7, q = 5: χ₄(5)(5/3)(5/7) = (+1)(−1)(−1) = 1 —
расщепление (корни X²+21 ≡ X²+1 mod 5: x = 2, 3). -/
example : @chi3p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 5 = 1 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 7, q = 13: (+1)(13/3)(13/7) = (+1)(+1)(−1) = −1 —
инерция (корней X²+21 ≡ X²+8 mod 13 нет). -/
example : @chi3p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 13 = -1 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 11, q = 5: (+1)(5/3)(5/11) = (+1)(−1)(+1) = −1 — инерция. -/
example : @chi3p 11 (show Fact (Nat.Prime 11) from ⟨by norm_num⟩) 5 = -1 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 19, q = 11: (+1)(11/3)(11/19) = (+1)(−1)(−1) = 1 —
расщепление (X²+57 ≡ X²+2 mod 11, корни x = 3, 8). -/
example : @chi3p 19 (show Fact (Nat.Prime 19) from ⟨by norm_num⟩) 11 = 1 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 7, q = 2: χ₄(2) = 0 (чётный аргумент; разветвление 2). -/
example : @chi3p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 2 = 0 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 7, q = 3: (3/3) = 0 — разветвление 3. -/
example : @chi3p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 3 = 0 := by
  norm_num [chi3p]

/-- χ_{−12p} численно: p = 7, q = 7: (7/7) = 0 — разветвление p. -/
example : @chi3p 7 (show Fact (Nat.Prime 7) from ⟨by norm_num⟩) 7 = 0 := by
  norm_num [chi3p]

/-- Ветвь q = 2 f3: X² + 1 ≡ (X − 1)² mod 2 — двойной корень 1 (НОВОЕ vs k6p: там 0);
численно: f3(1) ≡ 0 mod 2 для p = 7 (3p нечётно) и разложение (X−1)² в ZMod 2. -/
example : (1 : ZMod 2) ^ 2 + ((3 * 7 : ℕ) : ZMod 2) = 0 := by decide
example : ∀ x : ZMod 2, x ^ 2 + 1 = (x - 1) ^ 2 := by decide

/-- Коллизия-контроль: 3p ≡ 1 (mod 4) для p ≡ 3 (mod 4) (числа 7, 11, 19)
— НОВЫЙ mod-4 шаг паритета спуска (в k6p было 6p ≡ 2 mod 4). -/
example : (3 * 7) % 4 = 1 := by norm_num
example : (3 * 11) % 4 = 1 := by norm_num
example : (3 * 19) % 4 = 1 := by norm_num

/-- Паритет-контроль: 4 ∤ T² + 1 (одно из слагаемых паритета K3p; в k6p было T² + 2). -/
example : ¬ (4 : ℤ) ∣ (0 : ℤ) ^ 2 + 1 := not_four_dvd_sq_add_one 0
example : ¬ (4 : ℤ) ∣ (1 : ℤ) ^ 2 + 1 := not_four_dvd_sq_add_one 1

/-- p = 3 ИСКЛЮЧЁН: 3·3 = 9 не бесквадратно (квадрат 3²) — контраст-контроль
(то же исключение, что и в k6p: 6·3 = 18). -/
example : ¬ Squarefree (3 * 3) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro h
  exact (h 3 (by norm_num)) (by norm_num)

end K3pGround
