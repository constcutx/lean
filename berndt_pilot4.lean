import berndt_pilot3
import berndt_pilot2
import variance_th2
import k2p_final
import k5p_final

/-!
# berndt_pilot4.lean — BERNDT-LEAN-4: кирпич №4 — класс-числовые мосты B-чисел
`B_{χψ₈} = −h(−2p)` и `B_{χψ₅} = −h(−5p)`

Четвёртый Lean-кирпич формализации интервальных сумм Лежандра по Берндту
(B. C. Berndt, *Classical theorems on quadratic residues*, L'Enseign. Math. (2) **22** (1976),
261–304: интервалы k/8 — гл. 7, h/10 — гл. 8). Продолжение `berndt_pilot3.lean`;
это КИРПИЧ 4 плана отчёта `ath/research/berndt_lean3_report.md` §5 (мост
`B_{χψ₈} = −h(−2p)`), расширенный вторым мостом той же природы
(`B_{χψ₅} = −h(−5p)`, пункт 6 плана §6 обзора `berndt_interval_sums.md`).

## Зачем это нужно (место в сборке Th 8.1)

Формула (B1) обзора (SUZ'95 Eq. (6), эквивалент Th 8.1/7.1 Берндта):

    γ_{b,k} = −B_χ + (χ(b)/φ(b))·Σ_{ψ∈X_b⁺} ψ̄(kp)·B_{χψ},     (b,k) = 1,

требует от «характерного блока» ровно двух типов входов: (а) **класс-числовые значения**
`B_{χψ} = −h(−bp)` для квадратичных ψ (мосты!), и (б) сам E-блок (аналитика Фурье/гауссовых
сумм, маршрут (i) `frequencies_plan.md` §3.2 — это будущий research-кирпич). Этот файл
закрывает (а) для обеих квадратичных ψ, нужных в базах b = 8 и b = 5/10:

* `B_{χψ₈} = −h(−2p) = −classNumber ℚ(√−2p)` — вспомогательный мост базы 8
  (используется в (B1) для b = 8 и в γ-специализациях Th 7.1);
* `B_{χψ₅} = −h(−5p) = −classNumber ℚ(√−5p)` — мост базы 5 (нужен для γ_{5,1}, γ_{5,2},
  а через редукцию (B4) — для чётных γ базы 10: γ_{10,2}, γ_{10,4}).

Оба моста получены композицией двух уже имеющихся безусловных слоёв:
1. **суммовый слой** — `VarianceTh2.BchiPsi` (формула (4) SUZ'95: прямое суммирование
   `(1/(bp))·Σ k·χ_p(k)·ψ(k)`) переписывается в ℤ-сумму Лежандра (`sum_chi8_eq_zsum`,
   `sum_chi5_eq_zsum`);
2. **класс-числовой слой** — конвейеры 🏆 `K2pFinal.main_theorem_K2p` (`h(−2p) = −S2/(8p)`)
   и 🏆 `K5pFinal.main_theorem_K5p` (`h(−5p) = −S5/(5p)`):
   `classNumber = hMinus` даёт `B_{χψ} = −hMinus = −classNumber`.

## Что формализовано (0 sorry/axiom/admit)

* §0 `BchiPsi8`, `BchiPsi5` — сокращения предмета (B-числа для ψ₈ = χ₈, ψ₅ = (·/5));
* §1 значения характеров на натуральных кастах: `OctalSpike.chiP` ↔ символ Лежандра,
  `K2pFinal.chi8C` ↔ `ZMod.χ₈` (нулевые классы согласованы автоматически);
* §2 почленное тождество сумм и мосты сумм: IIcc-сумма `BchiPsi` = ℤ-сумма `S2`/`S5`
  (диапазон `Icc 1 (bp−1)` ↔ `range (bp)`, нулевой член = 0);
* §3 **главные мосты** (для всех простых p; ψ₅-часть — p ≡ 3 mod 4):
  - `BchiPsi_eight_eq_neg_hMinus2P` : `B_{χψ₈} = −hMinus2P` (= `+S2/(8p)`);
  - `BchiPsi_eight_eq_neg_classNumber` : `B_{χψ₈} = −classNumber ℚ(√−2p)`;
  - `BchiPsi_eight_eq_neg_h2` : `B_{χψ₈} = −h₂` (координаты `berndt_pilot2`);
  - `BchiPsi_five_eq_neg_hMinus5P` / `..._classNumber` / `..._h2` : те же формы для ψ₅
    (`h₅ = h(−5p)` = `OctalClose.h2`);
* §4 витрины: p = 3, 7, 19, 31, 67 — численные значения B-чисел, полученные ЧЕРЕЗ мосты
  (`B_{χψ₈} = −2, −4, −6, −8, −14`; `B_{χψ₅} = −2, −2, −8, −4, −18`), плюс ядровые
  `decide`-суммы `S2(p)`, `S5(p)` для p = 31, 67 (новые точки конвейера; для p = 67
  `B_{χψ₅} = −18` согласуется с `h₅(67) = 18` из витрин `berndt_pilot3`).

## Честные оговорки (что НЕ закрыто)

1. Мосты дают только **класс-числовые значения** B-чисел. Сам E-блок (B1) — тождество
   `γ_{b,k} = −B_χ + (χ(b)/φ(b))Σ ψ̄(kp)B_{χψ}` — по-прежнему НЕ формализован (это
   research-кирпич 6 плана: character analogues of Poisson summation + Washington/Hasse).
   Поэтому Th 8.1 (`BerndtTh81_b10`) и Th 7.1 (`BerndtTh71_b8`) остаются условными входами.
2. Не формализованы правила лифтов (B3) `B_{χψ₀} = (1−χ(2))(1−χ(5))·B_χ` для тривиального
   ψ₀ (b = 8, 10) — это кирпич 5 плана (энумерация X₈⁺/X₁₀⁺ и лифты); для сборки (B1)
   он также необходим (вклад ψ₀).
3. ψ₅-мост работает с `K5pFinal.hMinus5P` (форма Дирихле) — то есть использует
   безусловный конвейер K5p; для p = 3 особый случай покрыт (h(−15) = 2).
4. `BchiPsi` в `variance_th2` определён для произвольного ψ; здесь проверены только
   квадратичные ψ (для них ожидается вещественность B и связь с числом классов).
   Комплексные/круговые ψ (напр. характер порядка 4 mod 5 в другой нормировке) не
   рассматривались.

Сборка (cwd = ath/lean; olean-цепочка включает k2p_final, k5p_final, variance_th2,
berndt_pilot3):
  python3 m2_compile.py berndt_pilot4.lean --olean --timeout 1800
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

noncomputable section

open scoped BigOperators

namespace BerndtPilot4

-- ============================================================
-- §0. ПРЕДМЕТ: B-ЧИСЛА B_{χψ₈} И B_{χψ₅} (формула (4) SUZ'95)
-- ============================================================

/-- `B_{χψ₈}` — обобщённое число Бернулли пары χ = (·/p), ψ₈ = χ₈ (mod 8):
`(1/(8p))·Σ_{k=1}^{8p−1} k·χ_p(k)·χ₈(k)` (определение `VarianceTh2.BchiPsi`,
значения `OctalSpike.chiP` = χ_p, `K2pFinal.chi8C` = χ₈). -/
abbrev BchiPsi8 (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 8 (OctalSpike.chiP p) K2pFinal.chi8C

/-- `B_{χψ₅}` — обобщённое число Бернулли пары χ = (·/p), ψ₅ = (·/5) (mod 5):
`(1/(5p))·Σ_{k=1}^{5p−1} k·χ_p(k)·(k/5)`. -/
abbrev BchiPsi5 (p : ℕ) [Fact p.Prime] : ℂ :=
  VarianceTh2.BchiPsi p 5 (OctalSpike.chiP p) (OctalSpike.chiP 5)

-- ============================================================
-- §1. ЗНАЧЕНИЯ ХАРАКТЕРОВ НА НАТУРАЛЬНЫХ КАСТАХ
-- ============================================================

/-- χ_p на натуральном касте = символ Лежандра (мост `OctalSpike.chiP` ↔ Лежандр;
`chiP` = `AnalyticL.chi_p`, `chiNat` = его ℕ-версия). -/
lemma chiP_apply_legendre (p : ℕ) [Fact p.Prime] (k : ℕ) :
    OctalSpike.chiP p ((k : ℕ) : ZMod p) = (legendreSym p (k : ℤ) : ℂ) :=
  AnalyticFactor.chiNat_eq_legendreSym p k

/-- χ₈ на натуральном касте: `chi8C ↑k = ↑(ZMod.χ₈ ↑k : ℤ)` (готовый мост K2p). -/
lemma chi8C_apply (k : ℕ) :
    K2pFinal.chi8C ((k : ℕ) : ZMod 8) = ((ZMod.χ₈ (k : ℤ) : ℤ) : ℂ) :=
  K2pFinal.chi8C_natCast_eq k

-- ============================================================
-- §2. ПОЧЛЕННЫЕ ТОЖДЕСТВА И СУММОВЫЕ МОСТЫ (IIcc-сумма ↔ range-сумма)
-- ============================================================

/-- `range N = insert 0 (Icc 1 (N−1))` при `1 ≤ N` — нормализация диапазона
(нулевой член B-сумм равен нулю, поэтому добавление `k = 0` не меняет сумму). -/
private lemma range_eq_insert_Icc {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N : Finset ℕ) = insert 0 (Finset.Icc 1 (N - 1)) := by
  ext r
  constructor
  · intro hmem
    have hrp : r < N := Finset.mem_range.mp hmem
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst r
      simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [Finset.mem_Icc]
      omega
  · intro hmem
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hmem with h0mem | hicc
    · subst r; omega
    · rw [Finset.mem_Icc] at hicc; omega

/-- **Почленно (b = 8):** `k·χ_p(k)·χ₈(k) = ↑(χ_{−8p}(k)·k)` — обе стороны
совпадают как значения: χ_p = Лежандр, χ₈ = `ZMod.χ₈`, `chi2p = χ₈·(·/p)`. -/
private lemma term_chi8 (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K2pFinal.chi8C (k : ZMod 8))
      = ((K2pGround.chi2p p (k : ℤ) * (k : ℤ) : ℤ) : ℂ) := by
  rw [chiP_apply_legendre p k, chi8C_apply k]
  unfold K2pGround.chi2p
  push_cast
  ring

/-- **Почленно (b = 5):** `k·χ_p(k)·(k/5) = ↑(χ_{−5p}(k)·k)`. -/
private lemma term_chi5 (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5))
      = ((K5pGround.chi5p p (k : ℤ) * (k : ℤ) : ℤ) : ℂ) := by
  rw [chiP_apply_legendre p k, chiP_apply_legendre 5 k]
  unfold K5pGround.chi5p
  push_cast
  ring

/-- **Суммовый мост (b = 8):** IIcc-сумма определения `BchiPsi` совпадает
с ℤ-суммой `S2 = Σ_{i<8p} χ_{−8p}(i)·i` (при k = 0 подынтегральное выражение 0). -/
theorem sum_chi8_eq_zsum (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ (Finset.Icc 1 (8 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * K2pFinal.chi8C (k : ZMod 8)))
      = (((∑ i ∈ Finset.range (8 * p),
            K2pGround.chi2p p (i : ℤ) * (i : ℤ)) : ℤ) : ℂ) := by
  have hcast : (((∑ i ∈ Finset.range (8 * p),
        K2pGround.chi2p p (i : ℤ) * (i : ℤ)) : ℤ) : ℂ)
      = ∑ i ∈ Finset.range (8 * p),
          ((K2pGround.chi2p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K2pGround.chi2p p (i : ℤ) * (i : ℤ)) (Finset.range (8 * p)))
  have h8p : 1 ≤ 8 * p := by
    have hp2 := (Fact.out : p.Prime).two_le
    omega
  rw [hcast, range_eq_insert_Icc (N := 8 * p) h8p, Finset.sum_insert (by simp)]
  rw [show ((K2pGround.chi2p p ((0 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) : ℤ) : ℂ) = 0 by simp,
    zero_add]
  exact Finset.sum_congr rfl (fun k _ => term_chi8 p k)

/-- **Суммовый мост (b = 5):** IIcc-сумма `BchiPsi` = ℤ-сумма
`S5 = Σ_{i<5p} χ_{−5p}(i)·i`. -/
theorem sum_chi5_eq_zsum (p : ℕ) [Fact p.Prime] :
    (∑ k ∈ (Finset.Icc 1 (5 * p - 1) : Finset ℕ),
        (k : ℂ) * (OctalSpike.chiP p (k : ZMod p) * OctalSpike.chiP 5 (k : ZMod 5)))
      = (((∑ i ∈ Finset.range (5 * p),
            K5pGround.chi5p p (i : ℤ) * (i : ℤ)) : ℤ) : ℂ) := by
  have hcast : (((∑ i ∈ Finset.range (5 * p),
        K5pGround.chi5p p (i : ℤ) * (i : ℤ)) : ℤ) : ℂ)
      = ∑ i ∈ Finset.range (5 * p),
          ((K5pGround.chi5p p (i : ℤ) * (i : ℤ) : ℤ) : ℂ) := by
    simpa using (map_sum (Int.castRingHom ℂ)
      (fun i : ℕ => K5pGround.chi5p p (i : ℤ) * (i : ℤ)) (Finset.range (5 * p)))
  have h5p : 1 ≤ 5 * p := by
    have hp2 := (Fact.out : p.Prime).two_le
    omega
  rw [hcast, range_eq_insert_Icc (N := 5 * p) h5p, Finset.sum_insert (by simp)]
  rw [show ((K5pGround.chi5p p ((0 : ℕ) : ℤ) * ((0 : ℕ) : ℤ) : ℤ) : ℂ) = 0 by simp,
    zero_add]
  exact Finset.sum_congr rfl (fun k _ => term_chi5 p k)

-- ============================================================
-- §3. ГЛАВНЫЕ МОСТЫ: B_{χψ₈} = −h(−2p), B_{χψ₅} = −h(−5p)
-- ============================================================

/-- **МОСТ (b = 8).** `B_{χψ₈} = −h(−2p) = +S2/(8p)` — композиция суммового моста
и конвейера 🏆 `K2pFinal` (`h(−2p) = h(−8p) = −S2/(8p)`). -/
theorem BchiPsi_eight_eq_neg_hMinus2P (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    BchiPsi8 p = -K2pFinal.hMinus2P p hp2 := by
  unfold BchiPsi8 VarianceTh2.BchiPsi
  rw [Nat.mul_comm p 8, sum_chi8_eq_zsum p]
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum p hp2, div_eq_mul_inv]
  ring

/-- **МОСТ (b = 5).** `B_{χψ₅} = −h(−5p) = +S5/(5p)` — композиция суммового моста
и конвейера 🏆 `K5pFinal` (`h(−5p) = −S5/(5p)`). -/
theorem BchiPsi_five_eq_neg_hMinus5P (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    BchiPsi5 p = -K5pFinal.hMinus5P p hp3 := by
  unfold BchiPsi5 VarianceTh2.BchiPsi
  rw [Nat.mul_comm p 5, sum_chi5_eq_zsum p]
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum p (K5pGround.p_ne_five hp3), div_eq_mul_inv]
  ring

/-- **МОСТ (b = 8, classNumber-форма).** `B_{χψ₈} = −classNumber ℚ(√−2p)` —
безусловно для всех простых p ≡ 3 (mod 4). -/
theorem BchiPsi_eight_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BchiPsi8 p = -(NumberField.classNumber (K2pGround.K2P p) : ℂ) := by
  simpa only [K2pFinal.main_theorem_K2p p]
    using BchiPsi_eight_eq_neg_hMinus2P p
      (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3))

/-- **МОСТ (b = 5, classNumber-форма).** `B_{χψ₅} = −classNumber ℚ(√−5p)`. -/
theorem BchiPsi_five_eq_neg_classNumber (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BchiPsi5 p = -(NumberField.classNumber (K5pGround.K5P p) : ℂ) := by
  simpa only [K5pFinal.main_theorem_K5p p]
    using BchiPsi_five_eq_neg_hMinus5P p (Fact.out : p % 4 = 3)

/-- **МОСТ (b = 8, ℚ-форма `berndt_pilot2`).** `B_{χψ₈} = −h₂`, h₂ = h(−2p) —
координаты входа `BerndtTh71_b8`. -/
theorem BchiPsi_eight_eq_neg_h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BchiPsi8 p = -((BerndtPilot2.h2 p : ℚ) : ℂ) := by
  simpa only [BerndtPilot2.h2_eq_hMinus2P p]
    using BchiPsi_eight_eq_neg_hMinus2P p
      (K2pGround.p_ne_two_of_mod_four (Fact.out : p % 4 = 3))

/-- **МОСТ (b = 5, ℚ-форма `octal_close`).** `B_{χψ₅} = −h₅`, h₅ = h(−5p) —
координаты входа `BerndtTh81_b10`. -/
theorem BchiPsi_five_eq_neg_h2 (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 3)] :
    BchiPsi5 p = -((OctalClose.h2 p : ℚ) : ℂ) := by
  simpa only [OctalClose.h2_eq_hMinus5P p]
    using BchiPsi_five_eq_neg_hMinus5P p (Fact.out : p % 4 = 3)

-- ============================================================
-- §4. ВИТРИНЫ: численные значения B-чисел через мосты
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (3 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (7 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (19 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
local instance : Fact (31 % 4 = 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩
local instance : Fact (67 % 4 = 3) := ⟨by norm_num⟩

-- p = 3 ------------------------------------------------------------------

/-- `h(−2p) = h(−24) = 2` (для произвольного доказательства `3 ≠ 2`). -/
theorem hMinus2P_three_gen (h : (3 : ℕ) ≠ 2) : K2pFinal.hMinus2P 3 h = 2 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 3 h, K2pFinal.ssum_three]
  norm_num

/-- `h(−5p) = h(−15) = 2`. -/
theorem hMinus5P_three_gen (h : (3 : ℕ) % 4 = 3) : K5pFinal.hMinus5P 3 h = 2 := by
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum 3 (K5pGround.p_ne_five h), K5pFinal.ssum_three]
  norm_num

/-- ВИТРИНА p = 3: `B_{χψ₈} = −2 = −h(−24)`. -/
theorem BchiPsi8_three : BchiPsi8 3 = -2 := by
  have h : (3 : ℕ) ≠ 2 := by norm_num
  rw [BchiPsi_eight_eq_neg_hMinus2P 3 h]
  exact congrArg Neg.neg (hMinus2P_three_gen h)

/-- ВИТРИНА p = 3: `B_{χψ₅} = −2 = −h(−15)`. -/
theorem BchiPsi5_three : BchiPsi5 3 = -2 := by
  have h : (3 : ℕ) % 4 = 3 := by norm_num
  rw [BchiPsi_five_eq_neg_hMinus5P 3 h]
  exact congrArg Neg.neg (hMinus5P_three_gen h)

-- p = 7 ------------------------------------------------------------------

/-- `h(−2p) = h(−56) = 4`. -/
theorem hMinus2P_seven_gen (h : (7 : ℕ) ≠ 2) : K2pFinal.hMinus2P 7 h = 4 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 7 h, K2pFinal.ssum_seven]
  norm_num

/-- `h(−5p) = h(−35) = 2`. -/
theorem hMinus5P_seven_gen (h : (7 : ℕ) % 4 = 3) : K5pFinal.hMinus5P 7 h = 2 := by
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum 7 (K5pGround.p_ne_five h), K5pFinal.ssum_seven]
  norm_num

/-- ВИТРИНА p = 7: `B_{χψ₈} = −4 = −h(−56)`. -/
theorem BchiPsi8_seven : BchiPsi8 7 = -4 := by
  have h : (7 : ℕ) ≠ 2 := by norm_num
  rw [BchiPsi_eight_eq_neg_hMinus2P 7 h]
  exact congrArg Neg.neg (hMinus2P_seven_gen h)

/-- ВИТРИНА p = 7: `B_{χψ₅} = −2 = −h(−35)`. -/
theorem BchiPsi5_seven : BchiPsi5 7 = -2 := by
  have h : (7 : ℕ) % 4 = 3 := by norm_num
  rw [BchiPsi_five_eq_neg_hMinus5P 7 h]
  exact congrArg Neg.neg (hMinus5P_seven_gen h)

-- p = 19 -----------------------------------------------------------------

/-- `h(−2p) = h(−152) = 6`. -/
theorem hMinus2P_nineteen_gen (h : (19 : ℕ) ≠ 2) : K2pFinal.hMinus2P 19 h = 6 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 19 h, K2pFinal.ssum_nineteen]
  norm_num

/-- `h(−5p) = h(−95) = 8`. -/
theorem hMinus5P_nineteen_gen (h : (19 : ℕ) % 4 = 3) : K5pFinal.hMinus5P 19 h = 8 := by
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum 19 (K5pGround.p_ne_five h), K5pFinal.ssum_nineteen]
  norm_num

/-- ВИТРИНА p = 19: `B_{χψ₈} = −6 = −h(−152)`. -/
theorem BchiPsi8_nineteen : BchiPsi8 19 = -6 := by
  have h : (19 : ℕ) ≠ 2 := by norm_num
  rw [BchiPsi_eight_eq_neg_hMinus2P 19 h]
  exact congrArg Neg.neg (hMinus2P_nineteen_gen h)

/-- ВИТРИНА p = 19: `B_{χψ₅} = −8 = −h(−95)`. -/
theorem BchiPsi5_nineteen : BchiPsi5 19 = -8 := by
  have h : (19 : ℕ) % 4 = 3 := by norm_num
  rw [BchiPsi_five_eq_neg_hMinus5P 19 h]
  exact congrArg Neg.neg (hMinus5P_nineteen_gen h)

-- p = 31 (новая точка конвейера) -----------------------------------------

set_option maxRecDepth 60000 in
/-- `S2(31) = Σ_{a<248} χ_{−248}(a)·a = −1984` (ядро Lean). -/
theorem ssum_chi2p_thirtyone :
    (∑ i ∈ Finset.range (8 * 31), K2pGround.chi2p 31 (i : ℤ) * (i : ℤ)) = -1984 := by
  decide

/-- `h(−2p) = h(−248) = 8`. -/
theorem hMinus2P_thirtyone_gen (h : (31 : ℕ) ≠ 2) : K2pFinal.hMinus2P 31 h = 8 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 31 h, ssum_chi2p_thirtyone]
  norm_num

set_option maxRecDepth 60000 in
/-- `S5(31) = Σ_{a<155} χ_{−155}(a)·a = −620` (ядро Lean). -/
theorem ssum_chi5p_thirtyone :
    (∑ i ∈ Finset.range (5 * 31), K5pGround.chi5p 31 (i : ℤ) * (i : ℤ)) = -620 := by
  decide

/-- `h(−5p) = h(−155) = 4`. -/
theorem hMinus5P_thirtyone_gen (h : (31 : ℕ) % 4 = 3) : K5pFinal.hMinus5P 31 h = 4 := by
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum 31 (K5pGround.p_ne_five h), ssum_chi5p_thirtyone]
  norm_num

/-- ВИТРИНА p = 31: `B_{χψ₈} = −8 = −h(−248)`. -/
theorem BchiPsi8_thirtyone : BchiPsi8 31 = -8 := by
  have h : (31 : ℕ) ≠ 2 := by norm_num
  rw [BchiPsi_eight_eq_neg_hMinus2P 31 h]
  exact congrArg Neg.neg (hMinus2P_thirtyone_gen h)

/-- ВИТРИНА p = 31: `B_{χψ₅} = −4 = −h(−155)` (ср. h₅(31) = 4 в `berndt_pilot3`). -/
theorem BchiPsi5_thirtyone : BchiPsi5 31 = -4 := by
  have h : (31 : ℕ) % 4 = 3 := by norm_num
  rw [BchiPsi_five_eq_neg_hMinus5P 31 h]
  exact congrArg Neg.neg (hMinus5P_thirtyone_gen h)

-- p = 67 (новая точка конвейера; сверка с h₅(67) = 18 из pilot3) ----------

set_option maxRecDepth 60000 in
/-- `S2(67) = Σ_{a<536} χ_{−536}(a)·a = −7504` (ядро Lean). -/
theorem ssum_chi2p_sixtyseven :
    (∑ i ∈ Finset.range (8 * 67), K2pGround.chi2p 67 (i : ℤ) * (i : ℤ)) = -7504 := by
  decide

/-- `h(−2p) = h(−536) = 14`. -/
theorem hMinus2P_sixtyseven_gen (h : (67 : ℕ) ≠ 2) : K2pFinal.hMinus2P 67 h = 14 := by
  unfold K2pFinal.hMinus2P
  rw [K2pFinal.Ssum_chi2p_eq_zsum 67 h, ssum_chi2p_sixtyseven]
  norm_num

set_option maxRecDepth 60000 in
/-- `S5(67) = Σ_{a<335} χ_{−335}(a)·a = −6030` (ядро Lean; ср. `berndt_pilot3`,
где h₅(67) = 18 = 6030/335). -/
theorem ssum_chi5p_sixtyseven :
    (∑ i ∈ Finset.range (5 * 67), K5pGround.chi5p 67 (i : ℤ) * (i : ℤ)) = -6030 := by
  decide

/-- `h(−5p) = h(−335) = 18`. -/
theorem hMinus5P_sixtyseven_gen (h : (67 : ℕ) % 4 = 3) : K5pFinal.hMinus5P 67 h = 18 := by
  unfold K5pFinal.hMinus5P GlueM.hMinus5P
  rw [K5pFinal.Ssum_chi5p_eq_zsum 67 (K5pGround.p_ne_five h), ssum_chi5p_sixtyseven]
  norm_num

/-- ВИТРИНА p = 67: `B_{χψ₈} = −14 = −h(−536)`. -/
theorem BchiPsi8_sixtyseven : BchiPsi8 67 = -14 := by
  have h : (67 : ℕ) ≠ 2 := by norm_num
  rw [BchiPsi_eight_eq_neg_hMinus2P 67 h]
  exact congrArg Neg.neg (hMinus2P_sixtyseven_gen h)

/-- ВИТРИНА p = 67: `B_{χψ₅} = −18 = −h(−335)` — согласуется с h₅(67) = 18
витрин `berndt_pilot3` (`delta_ten_th1_three`, S5(67) = −6030). -/
theorem BchiPsi5_sixtyseven : BchiPsi5 67 = -18 := by
  have h : (67 : ℕ) % 4 = 3 := by norm_num
  rw [BchiPsi_five_eq_neg_hMinus5P 67 h]
  exact congrArg Neg.neg (hMinus5P_sixtyseven_gen h)

end Showcases

-- ============================================================
-- §5. АУДИТ ЗАВИСИМОСТЕЙ
-- ============================================================

#print axioms BerndtPilot4.BchiPsi_eight_eq_neg_classNumber
#print axioms BerndtPilot4.BchiPsi_five_eq_neg_classNumber
#print axioms BerndtPilot4.BchiPsi_eight_eq_neg_h2
#print axioms BerndtPilot4.BchiPsi_five_eq_neg_h2
#print axioms BerndtPilot4.BchiPsi8_sixtyseven
#print axioms BerndtPilot4.BchiPsi5_sixtyseven

end BerndtPilot4
