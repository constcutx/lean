import Mathlib

-- ============================================================
-- ramanujan_dft.lean — RAMDFT-LEAN (план LEANIFY §58, §60, §61; агент A5)
-- namespace RamanujanDFT; БЕЗ sorry/axiom/native_decide.
--
-- §58 (ПОЛНОСТЬЮ ЗАКРЫТО). DFT-дуальность сумм Рамануджана над ZMod q.
--     𝓕 = ZMod.dft (mathlib, Mathlib/Analysis/Fourier/ZMod.lean;
--     ядро ζ = ZMod.stdAddChar: j ↦ exp(2πi·j/q)).
--     unitInd q — индикатор единиц (ZMod q)ˣ; cU q n = Σ_{u ∈ (ZMod q)ˣ} ζ^{un}
--     — классическая сумма Рамануджана c_q(n) как функция на ZMod q;
--     cR q n = Σ_u ζ^{−un} («DFT-конвенция», cR q = cU q ∘ (−·), см. cU_eq_cR).
--     Доказаны:
--       dft_unitInd_cU : 𝓕[1_units] = c_q            (dft_units_eq_sum — поточечно);
--       dft_cU         : 𝓕[c_q] = q·1_units          (dft_cU_eq_sum — поточечно);
--       cR_even        : чётность c_q (из формулы обращения dft_dft);
--       cU_eq_cR       : две конвенции совпадают.
--     Инструменты: AddChar.sum_mulShift (ортогональность характеров),
--     ZMod.isPrimitive_stdAddChar, ZMod.card, ZMod.dft_dft, ZMod.dft_const_smul.
--     Численная сверка (откл. ~1e−13, q ≤ 32) — в отчёте
--     ath/research/ramanujan_dft_report.md (§58).
--
-- §60 (ПОЛНОСТЬЮ ЗАКРЫТО в форме тождества коэффициентов). q-ряд Ламберта
--       Σ_{q≥1} c_q(n)·x^q/(1−x^q) = Σ_{d | n} d·x^d.
--     Разложение X^q/(1−X^q) = Σ_{k≥1} X^{qk} даёт для коэффициента при X^m
--     в точности Σ_{q | m} c_q(n) (вклад даёт только q | m, ровно k = m/q);
--     поэтому тождество эквивалентно конечной δ-идентичности (§57 плана):
--       lambertCoeff_eq : Σ_{q | m} c_q(n) = m·[m | n]   (для всех m),
--     где lambertCoeff n m := Σ_{q ∈ m.divisors} cq q n — коэффициент «ламбертова
--     разложения», cq — форма Клюйвера c_q(n) = Σ_{d | gcd(q,n)} d·μ(q/d).
--     Путь доказательства (на ArithmeticFunction, без численных аксиом):
--       cq_eq_conv      : cq q n = (μ * h) q,  h(t) = t·[t | n]  (свёртка Дирихле);
--       sum_divisors_moebius : Σ_{d | m} μ(d) = [m = 1]  (из μ * ζ = 1);
--       lambertCoeff_eq : Σ_{q | m} cq q n = (ζ * μ * h)(m) = h(m) = m·[m | n].
--     Следствия: lambertCoeff_eq_zero_of_not_dvd, lambertCoeff_self, lambertCoeff_one.
--
-- §61 (TODO — не формализовано, точная цель ниже). Циклотомический мост
--       Σ_{n=1}^{q} c_q(n)·x^{n−1} = Φ_q'(x)·∏_{d | q, d < q} Φ_d(x)
--                                 = Φ_q'(x)·(x^q − 1)/Φ_q(x)      (q ≥ 1).
--     Проверено в sympy (q ≤ 36; см. отчёт, §61): произведение — по СОБСТВЕННЫМ
--     делителям (d | q, d < q); для q = 1 произведение пусто = 1.
--     Эквивалентная (бесделительная) форма: G_q(x)·Φ_q(x) = Φ_q'(x)·(x^q − 1),
--     где G_q(x) = Σ_{n=1}^q c_q(n)x^{n−1}. Схема Lean-доказательства:
--       (1) Polynomial.prod_cyclotomic_eq_X_pow_sub_one (∏_{d|q} Φ_d = X^q − 1);
--       (2) G_q = (X^q − 1)·Φ_q'/Φ_q — из c_q(n) = Σ_u ζ^{un} (конечная сумма
--           корней из единицы в ℂ, IsPrimitiveRoot) либо из μ-сумм;
--       (3) перенос тождества в ℤ[X] (кольцо-нейтрально, коэффициенты целые).
--     Шаги (1)–(3) требуют отдельной волны; см. TODO в отчёте.
-- ============================================================

noncomputable section

open scoped BigOperators

namespace RamanujanDFT

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Индикатор единиц кольца `ZMod q` (значения в ℂ): 1 на (ZMod q)ˣ, 0 иначе. -/
noncomputable def unitInd (q : ℕ) [NeZero q] (n : ZMod q) : ℂ :=
  if IsUnit n then 1 else 0

/-- Сумма Рамануджана в «DFT-конвенции» ζ^{−un}: `cR q n = Σ_u ζ^{−un}`,
`u` пробегает (ZMod q)ˣ. Совпадает с классической `cU q` (см. `cU_eq_cR`). -/
noncomputable def cR (q : ℕ) [NeZero q] (n : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (-((u : ZMod q) * n))

/-- Классическая сумма Рамануджана как функция на `ZMod q`:
`cU q n = Σ_{u ∈ (ZMod q)ˣ} ζ^{un}`. -/
noncomputable def cU (q : ℕ) [NeZero q] (n : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((u : ZMod q) * n)

/-- Форма Клюйвера суммы Рамануджана (переиспользуется в §60):
`cq q n = Σ_{d ∣ gcd(q,n)} d·μ(q/d)`. -/
noncomputable def cq (q n : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * ArithmeticFunction.moebius (q / d)

/-- «Правый множитель» тождества Ламберта: `h(t) = t·[t ∣ n]` как
арифметическая функция (для заданного `n`). -/
def hFn (n : ℕ) : ArithmeticFunction ℤ :=
  ZeroHom.mk (fun m => if m ∣ n then (m : ℤ) else 0) (by split_ifs <;> simp)

/-- Значение `hFn` (rfl-лемма; нужна, чтобы не разворачивать структуру вручную). -/
theorem hFn_apply (n m : ℕ) : hFn n m = if m ∣ n then (m : ℤ) else 0 := rfl

/-- Коэффициент при `X^m` «ламбертова разложения» `Σ_{q≥1} c_q(n)·X^q/(1−X^q)`:
после `X^q/(1−X^q) = Σ_{k≥1} X^{qk}` вклад в степень `m` дают ровно `q ∣ m`,
и такой `q` единственным образом даёт `k = m/q`; итого `Σ_{q ∣ m} c_q(n)`. -/
noncomputable def lambertCoeff (n m : ℕ) : ℤ :=
  ∑ q ∈ m.divisors, cq q n

-- ============================================================
-- §2. ПАРА «СУММА ПО ЕДИНИЦАМ ↔ СУММА С ИНДИКАТОРОМ IsUnit»
-- ============================================================

/-- Перенос суммирования с группы единиц на кольцо:
`Σ_{u : (ZMod q)ˣ} f ↑u = Σ_{j : ZMod q} [IsUnit j]·f j`.
Элементы кольца, являющиеся единицами, — это в точности образ вложения
`(ZMod q)ˣ ↪ ZMod q` (сумма по образу через `Finset.sum_bij`). -/
theorem sum_units_eq_sum_indicator (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : (ZMod q)ˣ, f (u : ZMod q)) = ∑ j : ZMod q, (if IsUnit j then f j else 0) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro j hj
    have hj' : IsUnit j := (Finset.mem_filter.mp hj).2
    exact ⟨hj'.unit, Finset.mem_univ _, hj'.unit_spec.symm⟩
  · intro u _
    rfl

/-- Точечная версия: `Σ_{u : (ZMod q)ˣ} [↑u = v]·c = [IsUnit v]·c`
(для каждой единицы ровно одно совпадение с `v`, если `v` — единица). -/
theorem sum_units_ite_eq (q : ℕ) [NeZero q] (v : ZMod q) (c : ℂ) :
    (∑ u : (ZMod q)ˣ, (if (u : ZMod q) = v then c else 0))
      = if IsUnit v then c else 0 := by
  classical
  by_cases hv : IsUnit v
  · have h : ((hv.unit : (ZMod q)ˣ) : ZMod q) = v := hv.unit_spec
    rw [if_pos hv]
    rw [Finset.sum_eq_single hv.unit]
    · rw [h, if_pos rfl]
    · intro u _ hu
      rw [if_neg (fun huv => hu (Units.ext (huv.trans h.symm)))]
    · intro hmem
      exact absurd (Finset.mem_univ hv.unit) hmem
  · rw [if_neg hv]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have hne : ((u : ZMod q)) ≠ v := fun h => hv (h ▸ u.isUnit)
    rw [if_neg hne]

-- ============================================================
-- §3. §58: DFT-ДУАЛЬНОСТЬ  𝓕[1_units] = c_q,  𝓕[c_q] = q·1_units
-- ============================================================

/-- §58, шаг: `Σ_j ζ^{−jk}·[IsUnit j] = Σ_j [IsUnit j]·ζ^{−jk}` — применяется
в форме разворачивания индикатора в множитель. -/
theorem sum_ite_comm (q : ℕ) [NeZero q] (k : ZMod q) :
    (∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) • unitInd q j)
      = ∑ j : ZMod q, (if IsUnit j then ZMod.stdAddChar (-(j * k)) else 0) := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [unitInd]
  split_ifs <;> simp [smul_eq_mul]

/-- §58 (первое тождество дуальности, поточечная форма):
`𝓕[1_units](k) = Σ_{u ∈ (ZMod q)ˣ} ζ^{−uk}` (совпадает с `c_q(k)` — см.
`dft_unitInd_cU`: классическая конвенция `Σ ζ^{uk}` восстанавливается чётностью). -/
theorem dft_units_eq_sum (q : ℕ) [NeZero q] (k : ZMod q) :
    ZMod.dft (unitInd q) k = ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (-((u : ZMod q) * k)) := by
  rw [ZMod.dft_apply, sum_ite_comm]
  rw [← sum_units_eq_sum_indicator (f := fun j : ZMod q => ZMod.stdAddChar (-(j * k)))]

/-- §58: `𝓕[1_units] = c_q` (в DFT-конвенции, `cR`). -/
theorem dft_unitInd (q : ℕ) [NeZero q] :
    ZMod.dft (unitInd q) = cR q := by
  funext k
  rw [dft_units_eq_sum, cR]

/-- §58 (ключевая выкладка): `𝓕[c_q](k) = q·[IsUnit k]`.
`𝓕[c_q](k) = Σ_j ζ^{−jk} Σ_u ζ^{−uj} = Σ_u Σ_j ζ^{−j(u+k)} = Σ_u q·[u = −k]`
(ортогональность: `AddChar.sum_mulShift` + `ZMod.isPrimitive_stdAddChar`);
`[u = −k]` даёт `[IsUnit k]` (индикатор единиц чётен: `IsUnit.neg_iff`). -/
theorem dft_cR (q : ℕ) [NeZero q] :
    ZMod.dft (cR q) = fun k : ZMod q => (q : ℂ) * unitInd q k := by
  funext k
  rw [ZMod.dft_apply]
  have h1 : (∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) • cR q j)
      = ∑ u : (ZMod q)ˣ, ∑ j : ZMod q,
          ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-((u : ZMod q) * j)) := by
    have e1 : (∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) • cR q j)
        = ∑ j : ZMod q, ∑ u : (ZMod q)ˣ,
            ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-((u : ZMod q) * j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [cR, smul_eq_mul, Finset.mul_sum]
    rw [e1, Finset.sum_comm]
  rw [h1]
  have h2 : ∀ u : (ZMod q)ˣ,
      (∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-((u : ZMod q) * j)))
        = if (-((u : ZMod q) + k)) = 0 then (q : ℂ) else 0 := by
    intro u
    have hchar : ∀ j : ZMod q,
        ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-((u : ZMod q) * j))
          = ZMod.stdAddChar (j * (-((u : ZMod q) + k))) := by
      intro j
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [hchar]
    rw [AddChar.sum_mulShift (-((u : ZMod q) + k)) (ZMod.isPrimitive_stdAddChar q)]
    rw [ZMod.card]
    split_ifs <;> simp
  simp only [h2, neg_eq_zero, add_eq_zero_iff_eq_neg]
  rw [sum_units_ite_eq q (-k) (q : ℂ)]
  simp only [IsUnit.neg_iff, unitInd]
  by_cases h : IsUnit k <;> simp [h]

/-- §58: `𝓕[c_q] = q·1_units` (в виде `(q:ℂ) • 1_units`). -/
theorem dft_cR_eq_smul (q : ℕ) [NeZero q] :
    ZMod.dft (cR q) = (q : ℂ) • unitInd q := by
  rw [dft_cR]
  rfl

/-- §58: чётность суммы Рамануджана: `c_q(−n) = c_q(n)`.
Вывод из формулы обращения `ZMod.dft_dft`: `𝓕(𝓕 cR) = q • cR` двумя способами
(`dft_cR` + `dft_const_smul` + `dft_unitInd`), затем сокращение на `q ≠ 0`. -/
theorem cR_even (q : ℕ) [NeZero q] (n : ZMod q) : cR q (-n) = cR q n := by
  have h1 : ZMod.dft (ZMod.dft (cR q)) = fun j : ZMod q => (q : ℂ) • cR q (-j) :=
    ZMod.dft_dft (cR q)
  have h2 : ZMod.dft (ZMod.dft (cR q)) = (q : ℂ) • cR q := by
    rw [dft_cR_eq_smul, ZMod.dft_const_smul, dft_unitInd]
  have h3 : (fun j : ZMod q => (q : ℂ) • cR q (-j)) = (q : ℂ) • cR q :=
    h1.symm.trans h2
  have h4 : (q : ℂ) * cR q (-n) = (q : ℂ) * cR q n := by
    simpa [smul_eq_mul] using congrFun h3 n
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  exact mul_left_cancel₀ hq h4

/-- §58: обе конвенции совпадают: классическая `c_q(n) = Σ_u ζ^{un}` равна
`cR q n = Σ_u ζ^{−un}` (подстановка `u ↦ −u` для `cR q (−n)` + чётность `cR_even`). -/
theorem cU_eq_cR (q : ℕ) [NeZero q] (n : ZMod q) : cU q n = cR q n := by
  have h : cR q (-n) = cU q n := by
    rw [cR, cU]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    ring
  rw [← h, cR_even]

/-- §58: `𝓕[c_q] = q·1_units` в классической конвенции (`cU`). -/
theorem dft_cU (q : ℕ) [NeZero q] :
    ZMod.dft (cU q) = fun k : ZMod q => (q : ℂ) * unitInd q k := by
  have h : cU q = cR q := funext (fun n => cU_eq_cR q n)
  rw [h, dft_cR]

/-- §58 (второе тождество дуальности): `𝓕[c_q] = q·1_units`, поточечно. -/
theorem dft_cU_eq_sum (q : ℕ) [NeZero q] (k : ZMod q) :
    ZMod.dft (cU q) k = (q : ℂ) * (if IsUnit k then 1 else 0) := by
  rw [dft_cU]
  simp [unitInd]

/-- §58: `𝓕[1_units] = c_q` в классической конвенции (`cU`). -/
theorem dft_unitInd_cU (q : ℕ) [NeZero q] :
    ZMod.dft (unitInd q) = cU q := by
  have h : cU q = cR q := funext (fun n => cU_eq_cR q n)
  rw [dft_unitInd, ← h]

-- ============================================================
-- §4. §60: q-РЯД ЛАМБЕРТА  Σ_q c_q(n)x^q/(1−x^q) = Σ_{d|n} d·x^d
-- ============================================================

/-- Фильтр делителей `q` по делимости `n` — это делители `gcd(q,n)`:
`q.divisors.filter (· ∣ n) = (gcd q n).divisors` (при `q ≠ 0`). -/
theorem divisors_filter_dvd_eq_gcd (q n : ℕ) (hq : q ≠ 0) :
    q.divisors.filter (fun d => d ∣ n) = (Nat.gcd q n).divisors := by
  have hcongr : q.divisors.filter (fun d => d ∣ n)
      = q.divisors.filter (fun d => d ∣ Nat.gcd q n) := by
    refine Finset.filter_congr (fun d hd => ?_)
    have hd' : d ∣ q ∧ q ≠ 0 := Nat.mem_divisors.mp hd
    exact ⟨fun hdn => Nat.dvd_gcd hd'.1 hdn,
      fun hdg => hdg.trans (Nat.gcd_dvd_right q n)⟩
  rw [hcongr, Nat.divisors_filter_dvd_of_dvd hq (Nat.gcd_dvd_left q n)]

/-- Форма Клюйвера — свёртка Дирихле: `cq q n = (μ * h)(q)`, `h(t) = t·[t | n]`.
Проверка: `(μ * h)(q) = Σ_{e | q} μ(q/e)·h(e) = Σ_{e | gcd(q,n)} e·μ(q/e)`
(ненулевые слагаемые — ровно `e | n`; переиндексация через
`Nat.sum_divisorsAntidiagonal'` и `divisors_filter_dvd_eq_gcd`). -/
theorem cq_eq_conv (q n : ℕ) (hq : q ≠ 0) :
    cq q n = (ArithmeticFunction.moebius * hFn n) q := by
  rw [ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal'
    (fun a b => ArithmeticFunction.moebius a * hFn n b)]
  unfold cq
  simp only [hFn_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, divisors_filter_dvd_eq_gcd q n hq]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [mul_comm]

/-- Σ_{d | m} μ(d) = [m = 1] — из `μ * ζ = 1` (Мёбиус mathlib) и
`coe_mul_zeta_apply` (свёртка с ζ = сумма по делителям). -/
theorem sum_divisors_moebius (m : ℕ) :
    (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
    (ArithmeticFunction.moebius_mul_coe_zeta)
  rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h

/-- §60 (главное тождество, форма коэффициентов Ламберта):
`Σ_{q | m} c_q(n) = m·[m | n]` для всех `m` (значение 0 при `m = 0`).
Доказательство: `cq = μ * h`, значит `Σ_{q | m} cq q n = (ζ * (μ * h))(m)
= ((ζ * μ) * h)(m) = h(m) = m·[m | n]`. Эквивалентно тождеству
`Σ_{q≥1} c_q(n)·x^q/(1−x^q) = Σ_{d | n} d·x^d` для коэффициентов. -/
theorem lambertCoeff_eq (n m : ℕ) :
    lambertCoeff n m = if m ∣ n then (m : ℤ) else 0 := by
  unfold lambertCoeff
  have hζ : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ)
        * (ArithmeticFunction.moebius * hFn n)) = hFn n := by
    rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_moebius, one_mul]
  have hsum : (∑ q ∈ m.divisors, cq q n)
      = ((ArithmeticFunction.zeta : ArithmeticFunction ℤ)
          * (ArithmeticFunction.moebius * hFn n)) m := by
    rw [ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl
      (fun q hq => cq_eq_conv q n (Nat.pos_of_mem_divisors hq).ne')
  rw [hsum, hζ]
  rfl

/-- §60, следствие: коэффициенты Ламберта равны нулю вне `m | n`. -/
theorem lambertCoeff_eq_zero_of_not_dvd (n m : ℕ) (hm : ¬ m ∣ n) :
    lambertCoeff n m = 0 := by
  rw [lambertCoeff_eq, if_neg hm]

/-- §60, следствие (диагональ): `Σ_{q | n} c_q(n) = n`
(коэффициент при `x^n` в ряду Ламберта равен `n`). -/
theorem lambertCoeff_self (n : ℕ) : lambertCoeff n n = (n : ℤ) := by
  rw [lambertCoeff_eq, if_pos dvd_rfl]

/-- §60, следствие: `Σ_{q | 1} c_q(n) = c_1(n) = 1` (коэффициент при `x`). -/
theorem lambertCoeff_one (n : ℕ) : lambertCoeff n 1 = 1 := by
  rw [lambertCoeff_eq, if_pos (one_dvd n)]
  norm_num

-- ============================================================
-- §5. §61: ЦИКЛОТОМИЧЕСКИЙ МОСТ — TODO (без sorry; цель сформулирована точно)
-- ============================================================
--
-- ЦЕЛЬ (L2, P3; sympy-сверка q ≤ 36 — см. отчёт ath/research/ramanujan_dft_report.md):
--   theorem cyclotomic_bridge (q : ℕ) :
--       (∑ n ∈ Finset.Icc 1 q, Polynomial.C (cq q n) * Polynomial.X ^ (n - 1))
--         = Polynomial.derivative (Polynomial.cyclotomic q ℤ)
--           * ∏ d ∈ q.properDivisors, Polynomial.cyclotomic d ℤ
-- (произведение по собственным делителям q; при q = 1 пусто = 1).
-- Эквивалентная форма: G_q(X)·Φ_q(X) = Φ_q'(X)·(X^q − 1), G_q = Σ c_q(n)X^{n−1}.
--
-- ЧТО ГОТОВО для штурма (mathlib @5aedf732):
--   * Polynomial.cyclotomic / cyclotomic_one / cyclotomic_two / cyclotomic_prime;
--   * Polynomial.derivative, X, C; сравнение многочленов через ext/norm_num;
--   * ∏_{d | q} Φ_d = X^q − 1 — готовая лемма mathlib о произведении
--     циклотомических многочленов по делителям (X_pow_sub_one).
-- НЕ ХВАТАЕТ: тождества G_q = (X^q − 1)·Φ_q'/Φ_q. Возможные пути:
--   (a) через c_q(n) = Σ_{u ∈ (Z/q)ˣ} ζ^{un} (IsPrimitiveRoot / конечные суммы
--       корней из 1 в ℂ: Σ_{n=1}^q ζ^{un}x^{n−1} = ζ^u(1−x^q)/(1−ζ^u x), затем
--       логарифмическая производная ∏_u (1−ζ^u x) = ±Φ_q(x), знак (−1)^{φ(q)});
--   (b) чисто делительным счётом из Клюйвера (cq, §4 этого файла): равенство
--       коэффициентов G_q и Φ_q'·(X^q−1)/Φ_q при каждой степени n ≤ q.
-- Оценка: M (отдельная волна, ~300–500 строк с корнями из единиц).

end RamanujanDFT
