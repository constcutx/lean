/-
# lps2.lean — LPS-2: мост «матрица ↦ класс PGL(2,q)» и инстанциация LPS-витрин

Продолжение пилота `lps_pilot.lean` (LPS-1) по его плану (ath/research/lps_pilot_report.md,
§3 «План следующих шагов», пункт 1): закрыть ТЕХНИЧЕСКИЙ МОСТ от шести явных
матриц-генераторов §4 пилота к настоящему типу `PGL(2,13)` mathlib и получить
инстанциацию 6-регулярности графа Кэли — «три числа витрины X^{5,13} в одном
утверждении»: N = |PGL(2,13)| = 2184, D = 6 генераторов, степень = 6.

Структура:

  §1  ГЕНЕРАТОРЫ как вектор `Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 13)`
      (вычислимая if-цепочка; элементы совпадают с `LPSPilot.genMats`).
  §2  МОСТ `мatrix ↦ GL ↦ PGL`: `mk''` (det = 5 — единица в ZMod 13), проекция
      `ProjGenLinGroup.mk`; ИНЪЕКТИВНОСТЬ моста (6 различных классов PGL(2,13))
      через `mk_eq_mk_iff` (скалярные отношения) и `genMats_not_prop` пилота.
  §3  МНОЖЕСТВО ГЕНЕРАТОРОВ S ⊆ PGL(2,13): 1 ∉ S; S замкнуто по обращению
      (пары индексов 0↔1, 2↔3, 4↔5, через `genMats_star`); |S| = 6.
  §4  ИНСТАНЦИАЦИЯ 6-РЕГУЛЯРНОСТИ: граф Кэли `mulCayley S` на PGL(2,13) имеет
      степень 6 в каждой вершине (`regular_of_card_six` пилота), N = 2184.
  §5  СПЕКТРАЛЬНЫЙ ЭТАЖ X^{13,5} (малый LPS, 120 вершин, d = 14): точный
      рациональный «коридор» для max нетрив. |λ| = 4: 0.5546·(2√13) < 4 <
      0.5548·(2√13) (численно 4/7.2111025 = 0.5547002) и мост
      `m ≤ 4 → RamanujanD 14 m`; плюс арифметика кратностей спектра
      {±14 (×1), ±4 (×34), ±2 (×25)}: суммарная кратность 120 = N,
      Σλ² = 1680 = N·d (вход vis_lps / RAM-GRAPHS).

Честная граница (см. lps2_report.md): Дискретный спектр X^{13,5} —
численный вход (6 значений, кратности); его формальное доказательство требует
теории представлений PGL(2,5) и формулы Гекке (вне «витрины»). Здесь —
рациональные границы + арифметика кратностей + мост к Рамануджану.

Сборка (cwd = ath/lean):  python3 m2_compile.py lps2.lean --olean
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib
import lps_pilot

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix
open LPSPilot

namespace LPS2

-- ============================================================
-- §1. ШЕСТЬ ГЕНЕРАТОРОВ X^{5,13} КАК ВЕКТОР ПО Fin 6
-- ============================================================

/-- Шесть матриц-генераторов §4 пилота (`LPSPilot.genMats`) как вектор
`Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 13)`: вычислимая if-цепочка (грабли
отчёта пилота: матричные литералы `!![...]` ядром не редуцируются). -/
def genMat (i : Fin 6) : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  if i = 0 then matOf 1 2 0 0 else
  if i = 1 then matOf 1 (-2) 0 0 else
  if i = 2 then matOf 1 0 2 0 else
  if i = 3 then matOf 1 0 (-2) 0 else
  if i = 4 then matOf 1 0 0 2 else
    matOf 1 0 0 (-2)

/-- Каждая `genMat i` — элемент списка `genMats` (порядок согласован). -/
theorem genMat_mem (i : Fin 6) : genMat i ∈ genMats := by
  fin_cases i <;> decide

/-- Детерминант каждого генератора равен 5 (переиспользуем `genMats_det`). -/
theorem genMat_det (i : Fin 6) : (genMat i).det = 5 :=
  genMats_det _ (genMat_mem i)

-- ============================================================
-- §2. МОСТ: МАТРИЦА ↦ GL(2,13) ↦ PGL(2,13) И ЕГО ИНЪЕКТИВНОСТЬ
-- ============================================================

/-- Единица 5 ∈ (ZMod 13)ˣ — через `ZMod.unitOfCoprime` (без Field-инстансов). -/
def u5 : (ZMod 13)ˣ := ZMod.unitOfCoprime 5 (by decide)

theorem u5_coe : ((u5 : (ZMod 13)ˣ) : ZMod 13) = 5 := ZMod.coe_unitOfCoprime 5 _

/-- 5 — обратимо в ZMod 13 (det генераторов — единица). -/
theorem five_isUnit : IsUnit (5 : ZMod 13) := ⟨u5, u5_coe⟩

/-- **Мост-1:** матрица с det = 5 ↦ элемент GL(2,13) (`GeneralLinearGroup.mk''`). -/
noncomputable def genGL (i : Fin 6) : GL (Fin 2) (ZMod 13) :=
  GeneralLinearGroup.mk'' (genMat i) (by rw [genMat_det i]; exact five_isUnit)

/-- Коэффициент моста: `↑(genGL i) = genMat i` (dfeq: `mk''` = `nonsingInvUnit`). -/
theorem genGL_coe (i : Fin 6) :
    ((genGL i : GL (Fin 2) (ZMod 13)) : Matrix (Fin 2) (Fin 2) (ZMod 13)) = genMat i :=
  rfl

/-- Скалярная единица GL как матрица: `↑(scalar u) = u • 1`. -/
theorem coe_scalar_smul (u : (ZMod 13)ˣ) :
    ((GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) (ZMod 13)) :
      Matrix (Fin 2) (Fin 2) (ZMod 13)) =
      (u : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, smul_one_eq_diagonal]

/-- **Мост-2:** класс матрицы в PGL(2,13) (композиция с проекцией GL → PGL). -/
def genPGL (i : Fin 6) : PGL(2, ZMod 13) := ProjGenLinGroup.mk (genGL i)

/-- **ИНЪЕКТИВНОСТЬ МОСТА:** шесть генераторов дают шесть РАЗЛИЧНЫХ классов
PGL(2,13). Сердце — `mk_eq_mk_iff` (равенство классов = скалярное отношение
`g₁ * scalar u = g₂`) + попарная непропорциональность §4 пилота. -/
theorem genPGL_injective : Function.Injective genPGL := by
  intro i j hij
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hij
  have hmat : genMat i * ((u : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) =
      genMat j := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13))) hu
    rw [GeneralLinearGroup.coe_mul, genGL_coe, coe_scalar_smul] at h2
    exact h2
  have heq : genMat i = genMat j :=
    genMats_not_prop _ _ (genMat_mem i) (genMat_mem j) (u : ZMod 13) hmat
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert heq; decide)

-- ============================================================
-- §3. МНОЖЕСТВО ГЕНЕРАТОРОВ S ⊆ PGL(2,13): 1 ∉ S, S = S⁻¹, |S| = 6
-- ============================================================

/-- Инволюция пар «t ↔ −t» для индексов генераторов: 0↔1, 2↔3, 4↔5. -/
def invIdx (i : Fin 6) : Fin 6 :=
  if i = 0 then 1 else
  if i = 1 then 0 else
  if i = 2 then 3 else
  if i = 3 then 2 else
  if i = 4 then 5 else 4

/-- Матричные произведения пар генераторов — скаляр 5·1 (из `mul_matOf_star`). -/
theorem genMat_mul_invIdx (i : Fin 6) :
    genMat i * genMat (invIdx i) =
      (5 : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  fin_cases i <;> decide

/-- Пары генераторов в GL перемножаются в скалярную матрицу `scalar u5`. -/
theorem genGL_mul_invIdx (i : Fin 6) :
    genGL i * genGL (invIdx i) = GeneralLinearGroup.scalar (Fin 2) u5 := by
  apply Units.ext
  simp only [Units.val_mul, genGL_coe, coe_scalar_smul, u5_coe]
  exact genMat_mul_invIdx i

/-- В PGL произведение пары равно 1. -/
theorem genPGL_mul_invIdx (i : Fin 6) : genPGL i * genPGL (invIdx i) = 1 := by
  have h : genPGL i * genPGL (invIdx i) =
      ProjGenLinGroup.mk (genGL i * genGL (invIdx i)) := by
    simp [genPGL]
  rw [h, genGL_mul_invIdx i, ProjGenLinGroup.mk_scalar]

/-- **Обратный класс — тоже генератор:** `(genPGL i)⁻¹ = genPGL (invIdx i)`. -/
theorem genPGL_inv_eq (i : Fin 6) : (genPGL i)⁻¹ = genPGL (invIdx i) :=
  (eq_inv_of_mul_eq_one_right (genPGL_mul_invIdx i)).symm

/-- **Множество S** — шесть классов генераторов в PGL(2,13). Делимость равенства
классов PGL не вычислима, поэтому `DecidableEq` — классический, ЯВНЫМ аргументом
(иначе разворачивание `genSet` в `rw` требовало бы синтеза инстанса и падало). -/
def genSet : Finset (PGL(2, ZMod 13)) :=
  @Finset.image (Fin 6) (PGL(2, ZMod 13)) (Classical.decEq _) genPGL Finset.univ

/-- **1 ∉ S** (у генераторов det = 5 ≠ 0 и они не скалярны). -/
theorem one_not_mem_genSet : (1 : PGL(2, ZMod 13)) ∉ genSet := by
  classical
  intro h
  rw [genSet, Finset.mem_image] at h
  obtain ⟨i, -, hi⟩ := h
  have hcen : genGL i ∈ Subgroup.center (GL (Fin 2) (ZMod 13)) := by
    rw [← ProjGenLinGroup.mk_eq_one]
    exact hi
  rw [GeneralLinearGroup.center_eq_range_scalar] at hcen
  obtain ⟨u, hu⟩ := hcen
  have hmat : genMat i = (u : ZMod 13) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13))) hu
    rw [genGL_coe, coe_scalar_smul] at h2
    exact h2.symm
  exact genMats_ne_scalar _ (genMat_mem i) _ hmat

/-- **S = S⁻¹** (замкнутость по обращению). -/
theorem genSet_inv_mem : ∀ x ∈ genSet, x⁻¹ ∈ genSet := by
  classical
  intro x hx
  rw [genSet, Finset.mem_image] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [genSet, Finset.mem_image]
  exact ⟨invIdx i, Finset.mem_univ _, (genPGL_inv_eq i).symm⟩

/-- **|S| = 6** (инъективность моста). -/
theorem genSet_card : genSet.card = 6 := by
  classical
  rw [genSet, Finset.card_image_of_injective _ genPGL_injective, Finset.card_univ,
    Fintype.card_fin]

-- ============================================================
-- §4. ИНСТАНЦИАЦИЯ 6-РЕГУЛЯРНОСТИ: N = 2184, D = 6, степень = 6
-- ============================================================

instance instFinitePGL213 : Finite (PGL(2, ZMod 13)) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

noncomputable instance instFintypePGL213 : Fintype (PGL(2, ZMod 13)) := Fintype.ofFinite _

/-- Fin-инстанс соседей графа Кэли (для элаборации `degree`). -/
noncomputable instance instFintypeNeighborCayley (S : Finset (PGL(2, ZMod 13)))
    (v : PGL(2, ZMod 13)) :
    Fintype ((SimpleGraph.mulCayley (S : Set (PGL(2, ZMod 13)))).neighborSet v) :=
  Fintype.ofFinite _

/-- **Ровно 6 соседей** у каждой вершины (кардинальная форма). -/
theorem lps513_neighborSet_ncard (v : PGL(2, ZMod 13)) :
    ((SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))).neighborSet v).ncard = 6 := by
  rw [ncard_neighborSet_mulCayley genSet one_not_mem_genSet genSet_inv_mem v, genSet_card]

/-- **Инстанция 6-регулярности** (мост пилота применён к настоящему PGL(2,13)). -/
theorem lps513_cayley_6reg (v : PGL(2, ZMod 13)) :
    (SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))).degree v = 6 :=
  regular_of_card_six genSet one_not_mem_genSet genSet_inv_mem genSet_card v

/-- **СВОДКА X^{5,13} «три числа в одном утверждении»:** N = |PGL(2,13)| = 2184,
|S| = 6 (различных классов, 1 ∉ S, S = S⁻¹), граф Кэли `mulCayley S` 6-регулярен. -/
theorem lps513_pgl_showcase :
    Nat.card (PGL(2, ZMod 13)) = 2184 ∧
      genSet.card = 6 ∧
      (1 : PGL(2, ZMod 13)) ∉ genSet ∧
      (∀ x ∈ genSet, x⁻¹ ∈ genSet) ∧
      Function.Injective genPGL ∧
      (∀ v : PGL(2, ZMod 13),
        (SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))).degree v = 6) :=
  ⟨card_PGL_2_13, genSet_card, one_not_mem_genSet, genSet_inv_mem, genPGL_injective,
    lps513_cayley_6reg⟩

-- ============================================================
-- §5. СПЕКТРАЛЬНЫЙ ЭТАЖ X^{13,5} (малый LPS: 120 вершин, d = 14)
-- ============================================================

/-- Арифметика кратностей спектра X^{13,5} (вход vis_lps/RAM-GRAPHS):
значения {±14 (×1), ±4 (×34), ±2 (×25)}; сумма кратностей = N = 120,
Σλ² = 14²·2 + 4²·68 + 2²·50 = 1680 = N·d. -/
theorem lps135_spectrum_data :
    1 + 1 + 34 + 34 + 25 + 25 = 120 ∧
      (14 ^ 2 + 14 ^ 2 + 34 * 4 ^ 2 + 34 * 4 ^ 2 + 25 * 2 ^ 2 + 25 * 2 ^ 2 = 1680) := by
  norm_num

/-- Нижняя граница: 3.6055 ≤ √13 (3.6055² = 12.99963 ≤ 13). -/
theorem sqrt13_lower : (36055 / 10000 : ℝ) ≤ Real.sqrt 13 :=
  Real.le_sqrt_of_sq_le (by norm_num)

/-- Верхняя граница: √13 < 3.6056 (13 < 3.6056² = 13.00035…). -/
theorem sqrt13_upper : Real.sqrt 13 < (36056 / 10000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 36056 / 10000)]
  norm_num

/-- 4 < 2√13 = 7.211102… (усиление пилотной `4 ≤ 2√13`). -/
theorem lps135_bound_strict : (4 : ℝ) < 2 * Real.sqrt 13 := by
  have h : (2 : ℝ) < Real.sqrt 13 := by
    have h2 : (2 : ℝ) < (36055 / 10000 : ℝ) := by norm_num
    linarith [sqrt13_lower]
  linarith

/-- **Плотность снизу:** 0.5546·(2√13) < 4 = 0.554700·(2√13). -/
theorem lps135_ratio_gt : (5546 / 10000 : ℝ) * (2 * Real.sqrt 13) < 4 := by
  have h : (5546 / 10000 : ℝ) * (2 * Real.sqrt 13) <
      (5546 / 10000 : ℝ) * (2 * (36056 / 10000 : ℝ)) := by
    linarith [sqrt13_upper]
  have h2 : (5546 / 10000 : ℝ) * (2 * (36056 / 10000 : ℝ)) < (4 : ℝ) := by
    norm_num
  linarith

/-- **Плотность сверху:** 4 < 0.5548·(2√13) = 4.000663·(2√13). -/
theorem lps135_ratio_lt : (4 : ℝ) < (5548 / 10000 : ℝ) * (2 * Real.sqrt 13) := by
  have h : (5548 / 10000 : ℝ) * (2 * (36055 / 10000 : ℝ)) ≤
      (5548 / 10000 : ℝ) * (2 * Real.sqrt 13) := by
    linarith [sqrt13_lower]
  have h2 : (4 : ℝ) < (5548 / 10000 : ℝ) * (2 * (36055 / 10000 : ℝ)) := by
    norm_num
  linarith

/-- **Мост «сертификат ⟹ Рамануджан» для X^{13,5}:** если max нетрив. |λ|
не превосходит 4 (численный спектр: ровно 4), то при d = 14 выполнено
Рамануджан-свойство: m ≤ 2√13. -/
theorem lps135_ramanujan_of_measured (m : ℝ) (h : m ≤ 4) : RamanujanD 14 m := by
  unfold RamanujanD
  have h13 : ((14 - 1 : ℕ) : ℝ) = 13 := by norm_num
  rw [h13]
  exact le_trans h lps135_ramanujan_4

/-- **СВОДКА X^{13,5}:** N = |PGL(2,5)| = 120; коридор плотности
0.5546·2√13 < 4 < 0.5548·2√13; мост к Рамануджану при d = 14;
арифметика кратностей (120, 1680). -/
theorem lps135_showcase :
    Nat.card (PGL(2, ZMod 5)) = 120 ∧
      (5546 / 10000 : ℝ) * (2 * Real.sqrt 13) < 4 ∧
      (4 : ℝ) < (5548 / 10000 : ℝ) * (2 * Real.sqrt 13) ∧
      (∀ m : ℝ, m ≤ 4 → RamanujanD 14 m) ∧
      (1 + 1 + 34 + 34 + 25 + 25 = 120) ∧
      (14 ^ 2 + 14 ^ 2 + 34 * 4 ^ 2 + 34 * 4 ^ 2 + 25 * 2 ^ 2 + 25 * 2 ^ 2 = 1680) :=
  ⟨card_PGL_2_5, lps135_ratio_gt, lps135_ratio_lt, lps135_ramanujan_of_measured,
    by norm_num, by norm_num⟩

-- ============================================================
-- §6. ЯКОБИ p = 13 (14 = p+1 четвёрок) И ГЕНЕРАТОРЫ X^{13,5} НАД ZMod 5
-- ============================================================

/-- 14 решений Якоби для p = 13: a₀²+a₁²+a₂²+a₃² = 13, a₀ > 0 нечётное,
a₁,a₂,a₃ чётные. Случай a₀ = 1: (±2,±2,±2) — 8 штук; a₀ = 3: (±2,0,0) и
перестановки — 6 штук; итого 8 + 6 = 14 = p + 1. -/
def reps135 : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 2, 2, 2), (1, 2, 2, -2), (1, 2, -2, 2), (1, 2, -2, -2),
   (1, -2, 2, 2), (1, -2, 2, -2), (1, -2, -2, 2), (1, -2, -2, -2),
   (3, 2, 0, 0), (3, -2, 0, 0), (3, 0, 2, 0), (3, 0, -2, 0), (3, 0, 0, 2), (3, 0, 0, -2)]

/-- Условие Якоби для p = 13 (запись через % 2 — вычислимо в ядре). -/
def jacobiCond135 (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 < x.1 ∧ x.1 % 2 = 1 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 ∧
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 13

theorem reps135_length : reps135.length = 14 := by decide

theorem reps135_sat : ∀ x ∈ reps135, jacobiCond135 x := by
  intro x hx
  simp only [reps135, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold jacobiCond135 <;> decide

/-- Априорная граница для p = 13: из Σ = 13 следует |w| ≤ 3 (4² = 16 > 13). -/
theorem abs_le_three_of_sq_sum (x y z w : ℤ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 13) :
    -3 ≤ w ∧ w ≤ 3 := by
  have hb : w ^ 2 ≤ 13 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  constructor
  · by_contra hc
    have h3 : 4 ≤ -w := by omega
    have h16 : 16 ≤ w ^ 2 := by nlinarith [sq_nonneg (w + 4)]
    omega
  · by_contra hc
    have h3 : 4 ≤ w := by omega
    have h16 : 16 ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 4)]
    omega

/-- **ПОЛНОТА (Якоби, p = 13): ровно 14 = p+1 решений.** Любая целочисленная
четвёрка с a₀ > 0 нечётным, a₁,a₂,a₃ чётными и суммой квадратов 13 лежит в
`reps135`. Перебор по Icc(−3..3)⁴ (2401 четвёрка) закрыт ядром. -/
theorem jacobi135_complete (a0 a1 a2 a3 : ℤ) (h0 : 0 < a0) (ho : a0 % 2 = 1)
    (h1 : a1 % 2 = 0) (h2 : a2 % 2 = 0) (h3 : a3 % 2 = 0)
    (hsum : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 13) :
    (a0, a1, a2, a3) ∈ reps135 := by
  obtain ⟨hb0l, hb0u⟩ := abs_le_three_of_sq_sum a1 a2 a3 a0 (by linarith)
  obtain ⟨hb1l, hb1u⟩ := abs_le_three_of_sq_sum a0 a2 a3 a1 (by linarith)
  obtain ⟨hb2l, hb2u⟩ := abs_le_three_of_sq_sum a0 a1 a3 a2 (by linarith)
  obtain ⟨hb3l, hb3u⟩ := abs_le_three_of_sq_sum a0 a1 a2 a3 (by linarith)
  have hcheck : ∀ x0 ∈ Finset.Icc (-3 : ℤ) 3, ∀ x1 ∈ Finset.Icc (-3 : ℤ) 3,
      ∀ x2 ∈ Finset.Icc (-3 : ℤ) 3, ∀ x3 ∈ Finset.Icc (-3 : ℤ) 3,
      x0 % 2 = 1 → x1 % 2 = 0 → x2 % 2 = 0 → x3 % 2 = 0 → 0 < x0 →
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 13 → (x0, x1, x2, x3) ∈ reps135 := by
    decide
  exact hcheck a0 (by simp [Finset.mem_Icc]; exact ⟨hb0l, hb0u⟩)
    a1 (by simp [Finset.mem_Icc]; exact ⟨hb1l, hb1u⟩)
    a2 (by simp [Finset.mem_Icc]; exact ⟨hb2l, hb2u⟩)
    a3 (by simp [Finset.mem_Icc]; exact ⟨hb3l, hb3u⟩)
    ho h1 h2 h3 h0 hsum

/-- 14 матриц-генераторов X^{13,5} над ZMod 5 (i = 2, i² = −1) по решениям
Якоби p = 13 (порядок согласован с `reps135`). -/
def genMats135 : List (Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
  [matOf5 1 2 2 2, matOf5 1 2 2 (-2), matOf5 1 2 (-2) 2, matOf5 1 2 (-2) (-2),
   matOf5 1 (-2) 2 2, matOf5 1 (-2) 2 (-2), matOf5 1 (-2) (-2) 2, matOf5 1 (-2) (-2) (-2),
   matOf5 3 2 0 0, matOf5 3 (-2) 0 0, matOf5 3 0 2 0, matOf5 3 0 (-2) 0,
   matOf5 3 0 0 2, matOf5 3 0 0 (-2)]

theorem genMats135_length : genMats135.length = 14 := by decide

/-- Детерминант всех 14 генераторов: Σaᵢ² = 13 ≡ 3 (mod 5) ≠ 0 — лежат в GL(2,5). -/
theorem genMats135_det : ∀ M ∈ genMats135, M.det = 3 := by
  intro M hM
  simp only [genMats135, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [det_matOf5] <;> decide

/-- Ни один генератор не скалярен (в PGL(2,5) не равен 1). -/
theorem genMats135_ne_scalar : ∀ M ∈ genMats135, ∀ c : ZMod 5,
    M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  intro M hM c
  simp only [genMats135, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c <;> decide

/-- **Попарная непропорциональность 14 генераторов** (14 различных классов
PGL(2,5)). Детерминантный трюк: `det (M · (c·1)) = det M · c²`; из det = 3 ≠ 0
следует c² = 1, т.е. c = ±1 (ZMod 5); при c = 1 равенство — прямое, при c = −1
перебор ядром 14×14 пар даёт противоречие (у наших четвёрок a₀ ∈ {1, 3} ≠ −1, −3). -/
theorem genMats135_not_prop (M N : Matrix (Fin 2) (Fin 2) (ZMod 5))
    (hM : M ∈ genMats135) (hN : N ∈ genMats135) (c : ZMod 5)
    (h : M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = N) : M = N := by
  have hd : (M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)))).det = N.det := by rw [h]
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    genMats135_det M hM, genMats135_det N hN] at hd
  simp only [mul_one] at hd
  have hc : c = 1 ∨ c = 4 :=
    (by decide : ∀ c : ZMod 5, 3 * c ^ 2 = 3 → c = 1 ∨ c = 4) c hd
  rcases hc with rfl | rfl
  · simpa using h
  · simp only [genMats135, List.mem_cons, List.mem_nil_iff, or_false] at hM hN
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (exfalso; revert h; decide)

-- ============================================================
-- §7. МОСТ X^{13,5}: 14 ГЕНЕРАТОРОВ В PGL(2,5), 14-РЕГУЛЯРНОСТЬ, N = 120
-- ============================================================

/-- 14 генераторов как вектор `Fin 14 → Matrix` (вычислимая if-цепочка). -/
def genMat135 (i : Fin 14) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  if i = 0 then matOf5 1 2 2 2 else
  if i = 1 then matOf5 1 2 2 (-2) else
  if i = 2 then matOf5 1 2 (-2) 2 else
  if i = 3 then matOf5 1 2 (-2) (-2) else
  if i = 4 then matOf5 1 (-2) 2 2 else
  if i = 5 then matOf5 1 (-2) 2 (-2) else
  if i = 6 then matOf5 1 (-2) (-2) 2 else
  if i = 7 then matOf5 1 (-2) (-2) (-2) else
  if i = 8 then matOf5 3 2 0 0 else
  if i = 9 then matOf5 3 (-2) 0 0 else
  if i = 10 then matOf5 3 0 2 0 else
  if i = 11 then matOf5 3 0 (-2) 0 else
  if i = 12 then matOf5 3 0 0 2 else
    matOf5 3 0 0 (-2)

theorem genMat135_mem (i : Fin 14) : genMat135 i ∈ genMats135 := by
  fin_cases i <;> decide

theorem genMat135_det (i : Fin 14) : (genMat135 i).det = 3 :=
  genMats135_det _ (genMat135_mem i)

/-- Единица 3 ∈ (ZMod 5)ˣ (det генераторов X^{13,5}). -/
def u3 : (ZMod 5)ˣ := ZMod.unitOfCoprime 3 (by decide)

theorem u3_coe : ((u3 : (ZMod 5)ˣ) : ZMod 5) = 3 := ZMod.coe_unitOfCoprime 3 _

theorem three_isUnit : IsUnit (3 : ZMod 5) := ⟨u3, u3_coe⟩

/-- Мост X^{13,5}: матрица с det = 3 ↦ элемент GL(2,5). -/
noncomputable def genGL135 (i : Fin 14) : GL (Fin 2) (ZMod 5) :=
  GeneralLinearGroup.mk'' (genMat135 i) (by rw [genMat135_det i]; exact three_isUnit)

theorem genGL135_coe (i : Fin 14) :
    ((genGL135 i : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      genMat135 i :=
  rfl

/-- Скалярная единица GL(2,5) как матрица: `↑(scalar u) = u • 1`. -/
theorem coe_scalar_smul5 (u : (ZMod 5)ˣ) :
    ((GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (u : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, smul_one_eq_diagonal]

/-- Мост X^{13,5}: класс матрицы в PGL(2,5). -/
def genPGL135 (i : Fin 14) : PGL(2, ZMod 5) := ProjGenLinGroup.mk (genGL135 i)

/-- Инъективность моста X^{13,5}: 14 различных классов PGL(2,5). -/
theorem genPGL135_injective : Function.Injective genPGL135 := by
  intro i j hij
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hij
  have hmat : genMat135 i * ((u : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))) =
      genMat135 j := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 5) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5))) hu
    rw [GeneralLinearGroup.coe_mul, genGL135_coe, coe_scalar_smul5] at h2
    exact h2
  have heq : genMat135 i = genMat135 j :=
    genMats135_not_prop _ _ (genMat135_mem i) (genMat135_mem j) (u : ZMod 5) hmat
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert heq; decide)

/-- Пары «t ↔ −t» для 14 генераторов X^{13,5} (0↔7, 1↔6, 2↔5, 3↔4, 8↔9,
10↔11, 12↔13). -/
def invIdx135 (i : Fin 14) : Fin 14 :=
  if i = 0 then 7 else
  if i = 1 then 6 else
  if i = 2 then 5 else
  if i = 3 then 4 else
  if i = 4 then 3 else
  if i = 5 then 2 else
  if i = 6 then 1 else
  if i = 7 then 0 else
  if i = 8 then 9 else
  if i = 9 then 8 else
  if i = 10 then 11 else
  if i = 11 then 10 else
  if i = 12 then 13 else 12

theorem genMat135_mul_invIdx (i : Fin 14) :
    genMat135 i * genMat135 (invIdx135 i) =
      (3 : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
  fin_cases i <;> decide

theorem genGL135_mul_invIdx (i : Fin 14) :
    genGL135 i * genGL135 (invIdx135 i) = GeneralLinearGroup.scalar (Fin 2) u3 := by
  apply Units.ext
  simp only [Units.val_mul, genGL135_coe, coe_scalar_smul5, u3_coe]
  exact genMat135_mul_invIdx i

theorem genPGL135_mul_invIdx (i : Fin 14) : genPGL135 i * genPGL135 (invIdx135 i) = 1 := by
  have h : genPGL135 i * genPGL135 (invIdx135 i) =
      ProjGenLinGroup.mk (genGL135 i * genGL135 (invIdx135 i)) := by
    simp [genPGL135]
  rw [h, genGL135_mul_invIdx i, ProjGenLinGroup.mk_scalar]

theorem genPGL135_inv_eq (i : Fin 14) : (genPGL135 i)⁻¹ = genPGL135 (invIdx135 i) :=
  (eq_inv_of_mul_eq_one_right (genPGL135_mul_invIdx i)).symm

/-- Множество 14 генераторов в PGL(2,5) (DecidableEq — классический, явно). -/
def genSet135 : Finset (PGL(2, ZMod 5)) :=
  @Finset.image (Fin 14) (PGL(2, ZMod 5)) (Classical.decEq _) genPGL135 Finset.univ

theorem one_not_mem_genSet135 : (1 : PGL(2, ZMod 5)) ∉ genSet135 := by
  classical
  intro h
  rw [genSet135, Finset.mem_image] at h
  obtain ⟨i, -, hi⟩ := h
  have hcen : genGL135 i ∈ Subgroup.center (GL (Fin 2) (ZMod 5)) := by
    rw [← ProjGenLinGroup.mk_eq_one]
    exact hi
  rw [GeneralLinearGroup.center_eq_range_scalar] at hcen
  obtain ⟨u, hu⟩ := hcen
  have hmat : genMat135 i = (u : ZMod 5) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    have h2 := congrArg (fun g : GL (Fin 2) (ZMod 5) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5))) hu
    rw [genGL135_coe, coe_scalar_smul5] at h2
    exact h2.symm
  exact genMats135_ne_scalar _ (genMat135_mem i) _ hmat

theorem genSet135_inv_mem : ∀ x ∈ genSet135, x⁻¹ ∈ genSet135 := by
  classical
  intro x hx
  rw [genSet135, Finset.mem_image] at hx
  obtain ⟨i, -, rfl⟩ := hx
  rw [genSet135, Finset.mem_image]
  exact ⟨invIdx135 i, Finset.mem_univ _, (genPGL135_inv_eq i).symm⟩

theorem genSet135_card : genSet135.card = 14 := by
  classical
  rw [genSet135, Finset.card_image_of_injective _ genPGL135_injective, Finset.card_univ,
    Fintype.card_fin]

instance instFinitePGL25 : Finite (PGL(2, ZMod 5)) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

noncomputable instance instFintypePGL25 : Fintype (PGL(2, ZMod 5)) := Fintype.ofFinite _

noncomputable instance instFintypeNeighborCayley135 (S : Finset (PGL(2, ZMod 5)))
    (v : PGL(2, ZMod 5)) :
    Fintype ((SimpleGraph.mulCayley (S : Set (PGL(2, ZMod 5)))).neighborSet v) :=
  Fintype.ofFinite _

/-- **Инстанция 14-регулярности X^{13,5}:** граф Кэли на PGL(2,5) (N = 120)
с 14 генераторами 14-регулярен. -/
theorem lps135_cayley_14reg (v : PGL(2, ZMod 5)) :
    (SimpleGraph.mulCayley (genSet135 : Set (PGL(2, ZMod 5)))).degree v = 14 := by
  rw [degree_mulCayley genSet135 one_not_mem_genSet135 genSet135_inv_mem v, genSet135_card]

/-- **СВОДКА X^{13,5} (мост):** N = |PGL(2,5)| = 120, |S| = 14, 1 ∉ S, S = S⁻¹,
мост инъективен, граф Кэли 14-регулярен. -/
theorem lps135_pgl_showcase :
    Nat.card (PGL(2, ZMod 5)) = 120 ∧
      genSet135.card = 14 ∧
      (1 : PGL(2, ZMod 5)) ∉ genSet135 ∧
      (∀ x ∈ genSet135, x⁻¹ ∈ genSet135) ∧
      Function.Injective genPGL135 ∧
      (∀ v : PGL(2, ZMod 5),
        (SimpleGraph.mulCayley (genSet135 : Set (PGL(2, ZMod 5)))).degree v = 14) :=
  ⟨card_PGL_2_5, genSet135_card, one_not_mem_genSet135, genSet135_inv_mem,
    genPGL135_injective, lps135_cayley_14reg⟩

-- ============================================================
-- §8. СВОДНАЯ ВИТРИНА LPS-2
-- ============================================================

/-- Итог LPS-2: обе витрины LPS пропущены через мост «матрица ↦ PGL»:
X^{5,13} — 2184 вершины, 6 генераторов, степень 6; X^{13,5} — 120 вершин,
14 генераторов, степень 14; плюс спектральные границы (4.2497 ∈ (0.95, 0.9503)·2√5;
4 ∈ (0.5546, 0.5548)·2√13) и мосты к Рамануджану. -/
theorem lps2_showcase :
    (Nat.card (PGL(2, ZMod 13)) = 2184 ∧ genSet.card = 6 ∧
      (∀ v : PGL(2, ZMod 13),
        (SimpleGraph.mulCayley (genSet : Set (PGL(2, ZMod 13)))).degree v = 6)) ∧
    (Nat.card (PGL(2, ZMod 5)) = 120 ∧ genSet135.card = 14 ∧
      (∀ v : PGL(2, ZMod 5),
        (SimpleGraph.mulCayley (genSet135 : Set (PGL(2, ZMod 5)))).degree v = 14)) ∧
    ((42497 / 10000 : ℝ) ≤ 2 * Real.sqrt 5 ∧
      (∀ m : ℝ, m ≤ 42497 / 10000 → RamanujanD 6 m)) ∧
    ((5546 / 10000 : ℝ) * (2 * Real.sqrt 13) < 4 ∧
      (∀ m : ℝ, m ≤ 4 → RamanujanD 14 m)) :=
  ⟨⟨card_PGL_2_13, genSet_card, lps513_cayley_6reg⟩,
   ⟨card_PGL_2_5, genSet135_card, lps135_cayley_14reg⟩,
   ⟨lps513_bound, lps513_ramanujan_of_measured⟩,
   ⟨lps135_ratio_gt, lps135_ramanujan_of_measured⟩⟩

end LPS2