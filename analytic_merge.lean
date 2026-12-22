import analytic_L
import x_alt_hminus
import x_alt_numerator
import x_alt_convolve
import x_alt_master

/-!
# analytic_merge.lean — E-D «СШИВКА»: X(n/P) = −(n/p)·(b+1)·h(−p) = −(n/p)·(b+1)·classNumber(ℚ(√−p))
(namespace `AnalyticMerge`; финальный этап ROADMAP_MULTIMACHINE.md «Этап 3», блок E-D)

Этот файл — КАРКАС-ПОДГОТОВКА финального шага дорожной карты (см. ath/docs/ROADMAP_MULTIMACHINE.md
§1 БЛОК E и §4 «Этап 3»; ath/docs/SWARM_HANDOFF_v2_20260908.md §5б W-E5/W-F; ath/docs/theorems.md
XI «LEAN-СТАТУС»): здесь (1) ПОЛНАЯ КАРТА сшивки в комментариях, (2) формулировки-цели
(`glueFull`, `glueFullFinal`, `glue_final` — Prop-def'ы БЕЗ доказательств, тела проверены Lean'ом),
(3) ЛЁГКИЕ доказанные леммы (rfl-переформулировки, мост сумм ℤ↔ℂ, «последняя миля»-сборка
`master_classNumber`). ТЯЖЁЛЫЕ утверждения (примитивность χ_p — E-B; ζ_K = ζ·L — E-A;
residue и L(1,χ_p) = π·h/√p — E-C) НЕ доказываются: их зоны — analytic_L.lean (E-B),
analytic_ground.lean (E-A), analytic_special.lean (E-C, если появился); здесь они только
фигурируют в гипотезах целей (по образцу analytic_L.lean §3).

## ПОЛНАЯ КАРТА СШИВКИ (что собрано в этом файле — куда)

**ШАГ 1 (уже DONE, x_alt_master.lean):**  X(n/P) = −(n/p)·(b+1)·h₋(p)
  `XAltMaster.xam_master (p b n) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
     (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p − 1) (hn1 : 1 ≤ n) (hnp : n < p) :
     XAltNumerator.xn_X p b n = −(legendreSym p (n : ℤ)) · ((b : ℤ) + 1) · XAltHminus.hminus p`
  где xn_X — знакопеременная сумма цифр периода n/p, hminus p = −(dirichletSum p)/(p : ℤ)
  (XAltHminus.hminus; dirichletSum = Σ_{a=0}^{p−1} (a/p)·a). Сборка: xn_main (X(n)=(n/p)·X(1),
  x_alt_numerator.lean) → xam_bridge1 (X(1) = s3_X) → xac_main (s3_X = −(b+1)·h₋,
  x_alt_convolve.lean) → ring.

**ШАГ 2 (E-D-цель):** h₋(p) = classNumber(ℚ(√−p))  —  три звена:
  (2a) АРИФМЕТИЧЕСКАЯ форма: h₋(p) = −(1/p)·Σ_{a=1}^{p−1} (a/p)·a = −(dirichletSum p)/(p : ℤ)
       (XAltHminus.hminus, def; целость p ∣ dirichletSum при p ≥ 5: a1_divisibility /
       XAltConvolve.xac_hminus). В χ-форме (AnalyticL): `AnalyticL.hminusDirichlet p (AnalyticL.chi_p p)`
       = −(1/p)·Σ_{a mod p} χ_p(a)·a  (тип ℂ). МОСТ ℤ↔ℂ (сумма по range p ↔ сумма по ZMod p,
       legendreSym ↔ quadraticChar): доказан ЗДЕСЬ — `hminus_complex_eq`.
  (2b) СПЕЦЗНАЧЕНИЕ [E-C]: L(1, χ_p) = π·h(−p)/√p  (`AnalyticL.specialValueGoal`): маршрут
       ζ_K = ζ·L(χ_p) на Re s > 1 (E-A: `AnalyticL.zetaFactorGoal`, эйлеровы произведения)
       → residue ζ_K при s→1⁺ (умножение пределов: `tendsto_sub_one_mul_dedekindZeta_nhdsGT`
       и residue ζ(s) = 1) → `AnalyticL.residueGoal` (подстановка r₁=0, r₂=1, reg=1, torsion=2,
       discr=−p в `NumberField.dedekindZeta_residue_def`). Формулировка на χ-форме уже есть:
       `AnalyticL.specialValueGoal p K` (h₋-эквивалент — `AnalyticL.glueGoal`:
       hminusDirichlet = (√p/π)·L(1,χ_p)). Зона E-C = файл analytic_special.lean (если появился).
  (2c) ИТОГ шага 2: hminusDirichlet = classNumber (E-D: `AnalyticL.glueGoalFinal`), а на нашей
       ℤ-форме — `AnalyticMerge.glueFullFinal`/`glue_final` (ниже): при hp5 мост (2a) переводит
       glueGoal в `glueFull` (h₋ : ℂ) = (√p/π)·L(1,χ_p), теорема `glueFull_of_glueGoal`).
       Полный вывод «h₋ = classNumber» из glueGoal + specialValueGoal — `master_classNumber_analytic`
       (см. §5; доказательство — полевая алгебра, hp5-мост + два шага 2b/2c; уже доказана
       относительно этих гипотез).

**ШАГ 3 (ИТОГ, эта теорема):**  X(n/P) = −(n/p)·(b+1)·h(−p) = −(n/p)·(b+1)·classNumber(ℚ(√−p))
  `AnalyticMerge.glue_final p b n K` (формулировка-цель) и доказанная «последняя миля»
  `master_classNumber`: xam_master-равенство (шаг 1) + мост (hminus : ℂ) = (classNumber K : ℂ)
  (шаг 2) ⟹ равенство в ℤ с `(NumberField.classNumber K : ℤ)` (classNumber K : ℕ — определение
  mathlib, NumberField.ClassNumber; касты ℕ→ℤ/ℂ проверены в §1).

## Свидетели сшивки для конкретных p (НЕ импортируются, только ссылки)
  * p = 7:  witness_p7.lean (`witness7_classNumber_one : NumberField.classNumber K7 = 1`) +
    wh_main7 / x_alt_class_number.lean (`xcn_X7`); GIRSTMAIR_DEMO.lean (`gd_hminus_eq_classNumber7`).
  * p = 19: witness_p19.lean (`witness19_classNumber_one`) + xcn_X19 / gd_hminus_eq_classNumber19.
  * p = 23: witness_p23.lean (integral_basis23, discr_K23); classNumber K23 = 3 — задача A2
    (ROADMAP); x_alt_master_cn.lean — ЕСЛИ появится (classNumber-инстансы p=7/19/23): ссылаться
    здесь, содержимое не дублировать.
  * Численные свидетели h₋: witness_hminus.lean / witness_hminus2.lean (wh_main7/19/23,
    wh2_main47/59/167/223), conv_witness.lean (cw_main7/19/23).

Правило имён: ПОЛНЫЕ имена (без open чужих namespace). 0 sorry/axiom/admit/unsafe.
-/

noncomputable section

open scoped BigOperators

namespace AnalyticMerge

-- =====================================================================
-- §1. ПРОВЕРКА ТИПОВ (в): classNumber K : ℕ, касты ℂ/ℤ, сигнатуры источников
-- =====================================================================
#check NumberField.classNumber
#check fun (K : Type) [Field K] [NumberField K] => (NumberField.classNumber K : ℕ)
#check fun (K : Type) [Field K] [NumberField K] => (NumberField.classNumber K : ℤ)
#check fun (K : Type) [Field K] [NumberField K] => (NumberField.classNumber K : ℂ)
#check XAltHminus.hminus
#check XAltHminus.dirichletSum
#check XAltHminus.a1_sum_range_zmod
#check XAltConvolve.xac_hminus
#check XAltNumerator.xn_X
#check AnalyticL.chi_p
#check AnalyticL.chi_p_apply
#check AnalyticL.hminusDirichlet
#check AnalyticL.glueGoal
#check AnalyticL.glueGoalFinal
#check AnalyticL.specialValueGoal
#check AnalyticL.zetaFactorGoal
#check DirichletCharacter.LFunction

-- инстансы: из [Fact p.Prime] выводятся [NeZero p] и [Fintype (ZMod p)] (проверено):
example (p : ℕ) [Fact p.Prime] : NeZero p := inferInstance
example (p : ℕ) [Fact p.Prime] : Fintype (ZMod p) := inferInstance

-- =====================================================================
-- §2. ЛЁГКИЕ ЛЕММЫ (а): h₋-переформулировки (rfl-уровень по определениям)
-- =====================================================================

/-- h₋(p) = −(dirichletSum p)/(p : ℤ) — rfl-развёртка определения XAltHminus.hminus
(x_alt_hminus.lean: `hminus p := -dirichletSum p / (p : ℤ)`). -/
theorem hminus_eq_neg_dirichletSum_div (p : ℕ) [Fact p.Prime] :
    XAltHminus.hminus p = -XAltHminus.dirichletSum p / (p : ℤ) := rfl

/-- h₋ в χ-форме (AnalyticL): hminusDirichlet = −(1/p)·Σ_{a mod p} χ(a)·a — rfl-развёртка
определения AnalyticL.hminusDirichlet (это «наша h₋» в ℂ; χ = AnalyticL.chi_p p). -/
theorem hminusDirichlet_eq_neg_inv_mul_sum (p : ℕ) [NeZero p]
    (χ : DirichletCharacter ℂ p) :
    AnalyticL.hminusDirichlet p χ =
      -((p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ)) := rfl

/-- Целостность в форме умножения (переформулировка XAltConvolve.xac_hminus, x_alt_convolve.lean:
при p ≥ 5 сумма Дирихле делится на p: dirichletSum p = −(p : ℤ)·h₋(p); источник — a1_divisibility /
a1_hminus_int в x_alt_hminus.lean). -/
theorem dirichletSum_eq_neg_mul_hminus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
  exact XAltConvolve.xac_hminus p hp5

-- =====================================================================
-- §3. МОСТ СУММ ℤ ↔ ℂ: dirichletSum (range p, legendreSym) = Σ_{x : ZMod p} χ_p(x)·x
-- (связывает арифметическую h₋ из x_alt_hminus.lean с χ-формой hminusDirichlet из analytic_L;
-- биекция range p ↔ ZMod p — XAltHminus.a1_sum_range_zmod)
-- =====================================================================

/-- Каст суммы Дирихле в ℂ равен сумме по ZMod p значений χ_p (AnalyticL.chi_p):
каждое слагаемое: (a/p)·a = χ_p(a mod p)·(a mod p) (legendreSym = quadraticChar; val-подъём). -/
theorem cast_dirichletSum_eq_chi_sum (p : ℕ) [Fact p.Prime] :
    (XAltHminus.dirichletSum p : ℂ) =
      ∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ) := by
  classical
  calc
    (XAltHminus.dirichletSum p : ℂ)
        = ∑ a ∈ Finset.range p, ((legendreSym p (a : ℤ) : ℤ) : ℂ) * ((a : ℤ) : ℂ) := by
          unfold XAltHminus.dirichletSum
          simp
    _ = ∑ a ∈ Finset.range p, AnalyticL.chi_p p (a : ZMod p) * ((a : ZMod p).val : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          have hap : a < p := Finset.mem_range.mp ha
          have hval : (a : ZMod p).val = a := ZMod.val_natCast_of_lt hap
          simp [legendreSym, hval, Int.cast_natCast]
    _ = ∑ x : ZMod p, AnalyticL.chi_p p x * (x.val : ℂ) := by
          exact XAltHminus.a1_sum_range_zmod (p := p)
            (G := fun x : ZMod p => AnalyticL.chi_p p x * (x.val : ℂ))

/-- **МОСТ ℤ ↔ ℂ (W-E5-арифметика)**: (h₋(p) : ℂ) = hminusDirichlet p (χ_p) при p ≥ 5.
Доказательство: hminusDirichlet = −p⁻¹·Σ_{ZMod} χ·x = −p⁻¹·(dirichletSum : ℂ) [cast_dirichletSum_eq_chi_sum]
= −p⁻¹·(−(p:ℂ)·(hminus:ℂ)) [dirichletSum_eq_neg_mul_hminus] = (hminus : ℂ). -/
theorem hminus_complex_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (XAltHminus.hminus p : ℂ) = AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) := by
  have hpC : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hS : (XAltHminus.dirichletSum p : ℂ) = -(p : ℂ) * (XAltHminus.hminus p : ℂ) := by
    rw [dirichletSum_eq_neg_mul_hminus p hp5]
    simp
  unfold AnalyticL.hminusDirichlet
  rw [← cast_dirichletSum_eq_chi_sum p]
  rw [hS]
  field_simp [hpC]

-- =====================================================================
-- §4. ЦЕЛИ-ФОРМУЛИРОВКИ (Prop-def'ы, БЕЗ доказательств — тяжёлые звенья E-C/E-D)
-- =====================================================================

/-- **E-D (шаг 2b на нашей ℤ-форме h₋)**: (h₋(p) : ℂ) = (√p/π)·L(1, χ_p) — «hres».
Это ровно `AnalyticL.glueGoal` после моста §3 (`hminus_complex_eq`; эквивалентность
зафиксирована теоремой `glueFull_of_glueGoal` ниже). Звено 2b — E-C-зона
(`AnalyticL.specialValueGoal` даёт L(1,χ_p) = π·classNumber/√p, откуда hres превращается
в «h₋ = classNumber»). -/
def glueFull (p : ℕ) [Fact p.Prime] : Prop :=
  (XAltHminus.hminus p : ℂ) =
    (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
      DirichletCharacter.LFunction (AnalyticL.chi_p p) 1

/-- **E-D (шаг 2c)**: «h₋ = classNumber» на нашей ℤ-форме: при discr K = −p
(h₋(p) : ℂ) = (classNumber K : ℂ). Зеркало `AnalyticL.glueGoalFinal` (там χ-форма
hminusDirichlet; мост — `hminus_complex_eq`). -/
def glueFullFinal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →
    (XAltHminus.hminus p : ℂ) = (NumberField.classNumber K : ℂ)

/-- **ИТОГ (шаг 3, «полная теорема machine-checked»)**: для full-reptend простого
p ≡ 3 (mod 4), p ≥ 7, первообразного корня b по модулю p, 1 ≤ n < p, и K = ℚ(√−p)
(NumberField K с discr K = −p):
    X(n/P) = −(n/p)·(b+1)·classNumber(ℚ(√−p))
(в ℤ-записи, classNumber : ℕ). Гипотезы: (1..7) — шаг 1 (`XAltMaster.xam_master`,
DONE); (8) hres = `glueFull` — шаг 2b (h₋ = (√p/π)·L(1,χ_p); из E-C/E-D: glueGoal +
мост §3); (9) `AnalyticL.specialValueGoal` — E-C (L(1,χ_p) = π·classNumber(K)/√p).
Вывод после E-C/E-D — тем же путём, что в §5: glueFull + specialValueGoal + discr ⟹
hbridge («h₋ = classNumber») ⟹ `master_classNumber` (при hxam := `XAltMaster.xam_master`);
готовые сборки §5 (`master_classNumber`, `master_classNumber_analytic`) уже доказаны
относительно своих гипотез-мостов. -/
def glue_final (p b n : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] : Prop :=
  NumberField.discr K = -((p : ℤ)) →  -- (0) K = ℚ(√−p)
    (7 ≤ p) → (p % 4 = 3) → Nat.Coprime b p → orderOf (b : ZMod p) = p - 1 →
      (1 ≤ n) → (n < p) →  -- (1..7) шаг 1: гипотезы xam_master
        glueFull p →  -- (8) hres: h₋ = (√p/π)·L(1, χ_p)  [шаг 2b; из AnalyticL.glueGoal + мост]
          AnalyticL.specialValueGoal p K →  -- (9) E-C: L(1, χ_p) = π·classNumber(K)/√p
            XAltNumerator.xn_X p b n =
              -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * (NumberField.classNumber K : ℤ)

/-- Эквивалентность форм «hres»: glueFull получается из `AnalyticL.glueGoal` мостом §3
(нужен p ≥ 5; в шаге 1 уже p ≥ 7). -/
theorem glueFull_of_glueGoal (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hglue : AnalyticL.glueGoal p) : glueFull p := by
  unfold glueFull
  calc
    (XAltHminus.hminus p : ℂ) = AnalyticL.hminusDirichlet p (AnalyticL.chi_p p) :=
      hminus_complex_eq p hp5
    _ = (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 := hglue

-- =====================================================================
-- §5. «ПОСЛЕДНЯЯ МИЛЯ» (доказанные сборки; мосты — гипотезы, тяжёлое не дублируется)
-- =====================================================================

/-- СБОРКА-1: xam_master-равенство (шаг 1, гипотеза `hxam` — его ровно даёт
`XAltMaster.xam_master`) + мост «h₋ = classNumber» в ℂ (шаг 2, гипотеза `hbridge` —
его даёт glueGoal + specialValueGoal + discr, см. `glueFullFinal`) ⟹
X(n/P) = −(n/p)·(b+1)·classNumber(K) в ℤ (каст ℂ→ℤ инъективен: Int.cast_injective). -/
theorem master_classNumber (p b n : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    (hxam : XAltNumerator.xn_X p b n =
      -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p)
    (hbridge : (XAltHminus.hminus p : ℂ) = (NumberField.classNumber K : ℂ)) :
    XAltNumerator.xn_X p b n =
      -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * (NumberField.classNumber K : ℤ) := by
  have hZ : XAltHminus.hminus p = (NumberField.classNumber K : ℤ) := by
    apply (Int.cast_injective (α := ℂ))
    push_cast
    exact hbridge
  calc
    XAltNumerator.xn_X p b n
        = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p := hxam
    _ = -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * (NumberField.classNumber K : ℤ) := by
          rw [hZ]

/-- СБОРКА-2 (полный E-D-путь до ℤ-формулы): гипотезы шага 1 (как в `XAltMaster.xam_master`)
+ discr K = −p + E-D-ядро `AnalyticL.glueGoal` (hminusDirichlet = (√p/π)·L(1,χ_p))
+ E-C `AnalyticL.specialValueGoal` (L(1,χ_p) = π·classNumber(K)/√p) ⟹
X(n/P) = −(n/p)·(b+1)·classNumber(K).
Доказательство: hxam := xam_master (шаг 1); мост §3 (hp5, из hp7) переводит glueGoal в glueFull;
glueFull + specialValueGoal + discr дают hbridge (полевая алгебра: √p ≠ 0, π ≠ 0);
финал — `master_classNumber`. -/
theorem master_classNumber_analytic (p b n : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) (hcop : Nat.Coprime b p)
    (hord : orderOf (b : ZMod p) = p - 1) (hn1 : 1 ≤ n) (hnp : n < p)
    (hdiscr : NumberField.discr K = -((p : ℤ)))
    (hglue : AnalyticL.glueGoal p) (hspec : AnalyticL.specialValueGoal p K) :
    XAltNumerator.xn_X p b n =
      -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * (NumberField.classNumber K : ℤ) := by
  have hxam : XAltNumerator.xn_X p b n =
      -(legendreSym p (n : ℤ)) * ((b : ℤ) + 1) * XAltHminus.hminus p :=
    XAltMaster.xam_master p b n hp7 hp4 hcop hord hn1 hnp
  have hp5 : 5 ≤ p := by omega
  have hfull : glueFull p := glueFull_of_glueGoal p hp5 hglue
  have hL : DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      ((Real.pi : ℂ) * (NumberField.classNumber K : ℂ)) / (Real.sqrt (p : ℝ) : ℂ) :=
    hspec hdiscr
  have hbridge : (XAltHminus.hminus p : ℂ) = (NumberField.classNumber K : ℂ) := by
    have hpR : 0 < (p : ℝ) := by exact_mod_cast (Nat.Prime.pos (Fact.out : p.Prime))
    have hsqrt : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
      intro h
      exact (Real.sqrt_pos.2 hpR).ne' (Complex.ofReal_injective h)
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      intro h
      exact Real.pi_ne_zero (Complex.ofReal_injective h)
    calc
      (XAltHminus.hminus p : ℂ)
          = (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
              DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 := hfull
      _ = (Real.sqrt (p : ℝ) : ℂ) / (Real.pi : ℂ) *
            (((Real.pi : ℂ) * (NumberField.classNumber K : ℂ)) /
              (Real.sqrt (p : ℝ) : ℂ)) := by rw [hL]
      _ = (NumberField.classNumber K : ℂ) := by
            field_simp [hsqrt, hpi]
  exact master_classNumber p b n K hxam hbridge

/-!
# ИТОГ (4): что осталось для E-D-завершения (см. карту в шапке)

Доказанное в этом файле: (а) rfl-переформулировки h₋ (§2); (б) мост сумм ℤ↔ℂ:
`cast_dirichletSum_eq_chi_sum` + `hminus_complex_eq` (h₋ ↔ hminusDirichlet, p ≥ 5 — §3);
(в) эквивалентность «hres»-форм `glueFull_of_glueGoal`; (г) «последняя миля»
`master_classNumber` (шаг 3 из xam-равенства + ℂ-моста h₋ = classNumber, §5).
Формулировки-цели (Prop-def'ы): `glueFull`, `glueFullFinal`, `glue_final` (шаги 2b/2c/3).

Осталось (внешние зоны, НЕ этот файл):
  1. E-B (analytic_L.lean / рабочие файлы E-блока): примитивность `IsPrimitive (chi_p p)`
     для простого p (W-B3) и ФУ (нужны для аналитического маршрута special value).
  2. E-A (analytic_ground.lean): `zetaFactorGoal` — ζ_{K}(s) = ζ(s)·L(s, χ_p) на Re s > 1
     (эйлеровы произведения; коэффициенты a_n = Σ_{d|n} χ_p(d)).
  3. E-C (analytic_special.lean — если появился; иначе следующий файл E-зоны):
     `residueGoal` (подстановка r₁=0, r₂=1, reg=1, torsion=2, discr=−p в
     `dedekindZeta_residue_def`; данные для K11 уже частично в analytic_ground.lean:
     nrRealPlaces_zero11/nrComplexPlaces_one11/discr_K11; для K7/K19/K23 — в witness_p*)
     → `specialValueGoal` (умножение пределов: `tendsto_sub_one_mul_dedekindZeta_nhdsGT`
     + `riemannZeta_residue_one` по zetaFactorGoal) ⟹ L(1, χ_p) = π·classNumber(K)/√p.
  4. E-D-финал (поверх настоящего файла): доказать `AnalyticL.glueGoal`
     (hminusDirichlet = (√p/π)·L(1,χ_p) — прямое следствие specialValueGoal: умножить на
     √p/π) и `AnalyticL.glueGoalFinal` (h₋ = classNumber). После этого (при discr K = −p)
     доказанная в §5 сборка `master_classNumber_analytic` (гипотезы: glueGoal +
     specialValueGoal + xam_master-условия) даёт `glue_final` — полную теорему.
  5. Классы конкретных полей (для свидетелей, НЕ для общей теоремы): witness_p7/p19 —
     DONE (classNumber = 1, 1); K23 = 3 — A2/ROADMAP; сшивка-свидетели X = −(b+1)·classNumber
     для p = 7, 19 уже в x_alt_class_number.lean (xcn_X7/xcn_X19) и GIRSTMAIR_DEMO.lean.
-/

end AnalyticMerge
