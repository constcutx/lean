import coeff_identity_final
import coeff_identity23_final
import coeff_identity7_final
import witness_p19
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
# param_audit.lean — АУДИТ ПАРАМЕТРИЗАЦИИ coeffIdentity-конвейеров (namespace `ParamAudit`)
(mathlib @5aedf732; проект ath/lean; 0 sorry/axiom/admit/unsafe; rc=0)

ЦЕЛЬ АУДИТА: оценить, насколько параметризованы существующие конвейеры
`coeff_identity_final.lean` (K11), `coeff_identity7_final.lean` (K7),
`coeff_identity23_final.lean` (K23), чтобы понять объём обобщения на ПРОИЗВОЛЬНЫЙ
простой p ≡ 3 (mod 4): K_p = ℚ(ω_p), ω_p² = ω_p − c_p, c_p = (p+1)/4 (т.е.
минимальный многочлен f_p = X²−X+c_p, дискриминант 1−4c_p = −p; K_p = ℚ(√−p),
и все четыре существующих поля 7, 11, 19, 23 ≡ 3 (mod 4) суть ЭТО семейство:
c₇ = 2, c₁₁ = 3, c₁₉ = 5, c₂₃ = 6).

Файл содержит ТОЛЬКО: #check-протокол (компилируемые проверки сигнатур),
def-цели (Prop-формулировки того, что нужно доказать — БЕЗ доказательств) и
ВЫВОДЫ-АУДИТА в комментариях PARAM_AUDIT ниже. Больших доказательств нет.

Компиляция (cwd = ath/lean):
  LEAN_PATH=/home/cc/src/wmw/ath/lean lake env lean -R . param_audit.lean
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open scoped BigOperators Polynomial NumberField
open Polynomial

namespace ParamAudit

-- =====================================================================
-- PARAM_AUDIT-ВЫВОДЫ (1): ЧТО УЖЕ ПАРАМЕТРИЧЕСКОЕ (переиспользовать как есть)
-- =====================================================================
--
-- (i) КАРКАС СЕМЕЙСТВА (analytic_ground.lean, ns `AnalyticGround`) УЖЕ ОБЩИЙ:
--   * `cOfP p = (p+1)/4 : ℚ`, `fQuad c = X²−X+C c`, `KQuad c = AdjoinRoot (fQuad c)`,
--     `omegaQuad c = AdjoinRoot.root (fQuad c)` — семейство построено для ПРОИЗВОЛЬНОГО c;
--   * `one_sub_four_cOfP p : 1 − 4·cOfP p = −p` (ℚ) и
--     `two_mul_omegaQuad_sub_one_sq c : (2·omegaQuad c − 1)² = 1 − 4c` — доказаны ОБЩЕ,
--     т.е. «(2ω−1)² = −p» в KQuad(cOfP p) УЖЕ в библиотеке;
--   * K11 = KQuad 3 заземлён в analytic_ground (discr_K11 = −11 и т.д.);
--     K7/K19/K23 — в witness_p7/witness_p19/witness_p23 (см. выводы (2)).
--
-- (ii) КОЭФФИЦИЕНТНЫЙ СЛОЙ (analytic_factor.lean, ns `AnalyticFactor`) УЖЕ ОБЩИЙ
--      по K и по p:
--   * `aK K n` / `zetaCoeff K n` — для ЛЮБОГО [Field K] [NumberField K]
--     (ζ_K = LSeries a_n — это определение mathlib, `dedekindZeta_eq_LSeries_zetaCoeff` — rfl);
--   * `chiNat p` (характер χ_p на ℕ), `dirichletConv p`, `chiNat_eq_legendreSym`,
--     `chiNat_pow`, `zetaCoeff_one`, `sum_negOne_pow_range` — все с p-параметром;
--   * `coeffIdentityK11` (Prop-цель) и редукция ζ_K11 = ζ·L(χ₁₁) из коэффициентов —
--     K11-конкретна, но МЕХАНИКА редукции (dirichletConv_eq_divisorSum,
--     LSeries_congr/convolution, LFunction_eq_LSeries) p/K-нейтральна.
--
-- (iii) KD-ТЕОРЕМА mathlib (Mathlib/NumberTheory/NumberField/Ideal/KummerDedekind.lean)
--       ПОЛНОСТЬЮ ОБЩАЯ — конвейеры НЕ изобретают KD, а лишь инстанцируют:
--   * `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod {K} [NumberField K]
--       {θ : 𝓞 K} {p} [Fact p.Prime] (hp : ¬ p ∣ exponent θ) :
--       primesOver (span {(p:ℤ)}) (𝓞 K) ≃ monicFactorsMod θ p`;
--   * `..._symm_apply_eq_span` (идеал = (p, Q(θ))), `inertiaDeg_..._symm_apply'`
--       (инерция = natDegree Q), `ramificationIdx_..._symm_apply` (в файле mathlib);
--   * `RingOfIntegers.exponent`, `exponent_eq_one_iff` (exponent θ = 1 ⟺ ℤ[θ] = 𝓞 K),
--     `RingOfIntegers.monicFactorsMod`.
--   Единственная per-p работа в §1/§1b конвейеров — ПЕРЕДАЧА аргументов
--   (K/θ/p/hp) + полиномиальная классификация факторов minpoly mod p —
--   а она в конвейерах УЖЕ сделана в p-ПАРАМЕТРИЧЕСКОЙ форме (все леммы
--   `PinertKD`, `PsplitA/B`, `inert_classify`, `split_classify`, `primesOver_inert_eq`,
--   `primesOver_split_eq`, `aK_split_pow_of_root`, `zetaCoeff_inert_pow_of_no_root`
--   имеют вид `{p : ℕ} [Fact p.Prime] (…корень/нет-корня в ZMod p…) → …`).
--
-- (iv) UFD-СЧЁТ (PowerCoeff): механика «идеалы нормы q^k» (инерция/разветвление/
--      расщепление) и мультипликативность a_{mn} = a_m·a_n при gcd=1 ПОЛНОСТЬЮ
--      НЕ ЗАВИСИТ от конкретного p: формулы-гипотезы суть (P : Ideal (𝓞 K)),
--      N(P) = q^d, покрытие простых над (q) — абстрактный интерфейс. Она
--      ТРОЙНО продублирована на конкретных кольцах: `AnalyticCoeff.PowerCoeff`
--      (𝓞 K11, analytic_coeff.lean), `AnalyticCoeff23.PowerCoeff23` (𝓞 K23,
--      analytic_coeff23.lean), `CoeffIdentity7Final.PowerCoeff7` (𝓞 K7,
--      coeff_identity7_final.lean §0c) — КОПИ-ПАСТА одного и того же.
--      Обобщение = замена `Ideal (𝓞 K7)` на параметр `O`/`Ideal (𝓞 K)`: чистая
--      абстракция, математики ноль.
--
-- (v) QR-МОСТ конвейеров УЖЕ p-ПАРАМЕТРИЧЕСКИЙ: `legendreSym_neg_eleven_eq`,
--      `legendreSym_neg_seven_eq`, `legendreSym_neg_twentythree_eq` имеют вид
--      `{p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : legendreSym p (−p0) = legendreSym p0 p`
--      (p0 = 11/7/23 — ЕДИНСТВЕННОЕ конкретное число; в общем виде это
--      лемма «(−p/q) = (q/p) для p ≡ 3 (mod 4)», см. def G2qrParam ниже).
--
-- (vi) ЗАЗЕМЛЕНИЕ NumberField: mathlib УЖЕ даёт
--      `instance {f : Polynomial ℚ} [Fact (Irreducible f)] : NumberField (AdjoinRoot f)`
--      (NumberField/Basic.lean:449) — поле K_p = AdjoinRoot (f_p) создаётся
--      автоматически; тип класса NumberField — Prop (charZero + finrank 2),
--      неприводимость f_p — единственное ручное условие (для p ≡ 3 mod 4
--      доказывается ОБЩЕ: рационального корня нет, т.к. (2x−1)² = −p < 0).

-- =====================================================================
-- PARAM_AUDIT-ВЫВОДЫ (2): ЧТО КОНКРЕТНОЕ (K11/K23/K7-специфика) И КАК ПАРАМЕТРИЗУЕТСЯ
-- =====================================================================
--
-- (a) РАЗВЕТВЛЁННЫЙ СЛУЧАЙ q = p0: в K11-конвейере разбор q=11 лежит в
--     analytic_coeff (localPowerCoeffGoal_K11_eleven), в K23 — в analytic_coeff23,
--     в K7 — §1c coeff_identity7_final (P7KD = (7, ω−4), q7a = X−4, f7 mod 7 = (X−4)²).
--     ПАРАМЕТРИЗАЦИЯ ОБЩАЯ (расчёт из постановки задачи, перепроверен):
--     в ZMod p: 4·c_p = p+1 ≡ 1, т.е. c_p ≡ 4⁻¹; r := (p+1)/2 (mod p) имеет
--     2r = p+1 ≡ 1 и r² − r + c_p ≡ 1/4 − 1/2 + 1/4 = 0 (4 обратим: p ≠ 2),
--     т.е. f_p mod p = (X−r)² — ЕДИНСТВЕННЫЙ корень кратности 2, r = (p+1)/2
--     (= 2⁻¹ в ZMod p). Def-цель: `G3ramified_double_root`. Для KD остаётся
--     один простой P над (p) инерции 1, нормы p ⟹ a_{p^k} = 1 = Σ χ_p(p)^i
--     (χ_p(p) = 0) — весь скелет готов (K7 §1c — образец, числа 7/4/X−4 —
--     единственное конкретное).
--
-- (b) q = 2: χ_p(2) = (2/p) = χ₈(p) (mathlib: `legendreSym.at_two`), p ≡ 3 (mod 4)
--     ⟹ p mod 8 ∈ {3, 7} — ДВЕ ВЕТВИ (в конвейерах зашиты три случая-образца):
--     * p ≡ 7 (mod 8): χ_p(2) = 1, 2 расщепляется: c_p чётно (K7: c=2, корни
--       0,1 mod 2; K23: c=6) — «root_mod_two»;
--     * p ≡ 3 (mod 8): χ_p(2) = −1, 2 инертен: c_p нечётно (K11: c=3,
--       f11 mod 2 = X²+X+1 неприводим) — «no_root_mod_two».
--     Обе ветви параметризуются ЛИНЕЙНОЙ заменой константы c_p ↦ (p+1)/4:
--     «существует корень у X²−X+c_p mod 2 ⟺ c_p чётно ⟺ p ≡ 7 mod 8»
--     (def-цели G2_two_split/G2_two_inert).
--
-- (c) КОНКРЕТНЫЕ ЗНАЧЕНИЯ χ_p(малых q) (K11: (3/11)=1, (5/11)=1, (7/11)=−1 —
--     analytic_factor/analytic_coeff W-D1-таблица; для K7/K23 НЕ вычислялись —
--     дихотомия `legendreSym.eq_one_or_neg_one` + QR-мост):
--     в ОБЩЕМ конвейере значения χ НЕ НУЖНЫ: localPowerCoeff_general уже
--     параметрическая (см. #check ниже) и обходится дихотомией + двумя ветвями
--     q = 2 и q = p0. Специальные значения (типа χ₁₁(3) = 1) — артефакт
--     РАННИХ версий (a_q по-простому перебору), в финальные файлы не вошли.
--
-- (d) ЗАЗЕМЛЕНИЕ 𝓞 K_p = ℤ[ω_p] (witness_p7/witness_p19/analytic_ground для K11;
--     ~300–450 строк РУЧНОЙ trace-формы на каждое p: integral_basis, sigma-сопряжение,
--     матрица следов, discr): в witness_p19 (и в analytic_ground для K11) уже есть
--     ОБЩИЙ скелет (minpolyQ через minpoly.eq_of_irreducible_of_monic; minpolyZ через
--     minpoly.isIntegrallyClosed_eq_field_fractions; exponent = 1 через
--     exponent_eq_one_iff + integral_basis_internal), но арифметика коэффициентов
--     (2·c vs (2ω−1)² = −p) пересчитывалась руками. Для семейства c_p = (p+1)/4
--     ВСЁ это доказывается ОДИН раз символически (trace(1) = 2, trace(ω) = 1,
--     trace(ω²) = 1 − 2c = −(p+1)/2 …; детерминант матрицы следов = 1−4c = −p;
--     целочисленность координат: v·(1−4c) ∈ ℤ и v ∈ ℤ т.к. |1−4c| = p … ) —
--     это def-цель `G1ground`/комментарий §param_ground.
--
-- (e) h(K_p) = 1-свидетели (classNumber K11/K7/K19/K23 = 1) — ВЫЧИСЛИТЕЛЬНЫЕ
--     (Минковский + KD для p = 2): для ОБЩЕГО p НЕВЕРНО (h(−p) > 1 при p ≥ 23,
--     h(−23) = 3!) — здесь конвейер РАСЩЕПЛЯЕТСЯ: коэффициентное тождество
--     a_n = Σ_{d|n} χ_p(d) НЕ требует h = 1 (UFD-счёт использует только
--     нормы/разложение идеалов 𝓞 K_p, а 𝓞 K_p — всегда дедекиндова, UFD не нужен:
--     PowerCoeff-механика на самом деле работает для ЛЮБОГО NumberField K;
--     конвейеры дублировали её на 𝓞 K11/K23/K7 лишь потому, что исходные версии
--     были написаны до появления общей, — см. вывод (iv)), а специальное значение
--     L(1,χ_p) = π·h(−p)/√p требует формулы номера класса (вне объёма, см. (4)).

-- =====================================================================
-- §A. #check-ПРОТОКОЛ 1: ОБЩИЙ каркас (переиспользовать как есть)
-- =====================================================================

/-- семейство: c_p = (p+1)/4 : ℕ (целая ветвь `AnalyticGround.cOfP` для p ≡ 3 mod 4) -/
def cNat (p : ℕ) : ℕ := (p + 1) / 4

/-- f_p = X² − X + c_p : ℤ[X] — минимальный многочлен ω_p (дискриминант 1−4c_p = −p) -/
def fpZ (p : ℕ) : ℤ[X] := X ^ 2 - X + (cNat p : ℤ[X])

/-- f_p как многочлен над ℚ (для AdjoinRoot/NumberField) -/
def fpQ (p : ℕ) : ℚ[X] := X ^ 2 - X + (cNat p : ℚ[X])

#check AnalyticGround.cOfP
#check AnalyticGround.one_sub_four_cOfP
#check AnalyticGround.fQuad
#check AnalyticGround.KQuad
#check AnalyticGround.omegaQuad
#check AnalyticGround.omegaQuad_sq_sub
#check AnalyticGround.two_mul_omegaQuad_sub_one_sq
#check AnalyticGround.conjQuad_root
#check AnalyticGround.discr_K11
#check AnalyticFactor.aK
#check AnalyticFactor.zetaCoeff
#check AnalyticFactor.chiNat
#check AnalyticFactor.dirichletConv
#check AnalyticFactor.dirichletConv_eq_divisorSum
#check AnalyticFactor.chiNat_eq_legendreSym
#check AnalyticFactor.chiNat_pow
#check AnalyticFactor.zetaCoeff_one
#check AnalyticFactor.sum_negOne_pow_range
#check AnalyticFactor.coeffIdentityK11

-- mathlib: NumberField из AdjoinRoot — автоматически ([Fact (Irreducible f)]):
#check (fun {f : Polynomial ℚ} [Fact (Irreducible f)] => (inferInstance : NumberField (AdjoinRoot f)))
#check NumberField.mk

-- mathlib: KD-биекция и её спутники (файл NumberField/Ideal/KummerDedekind.lean):
#check NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
#check NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply
#check NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
#check NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply
#check NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
#check RingOfIntegers.exponent
#check RingOfIntegers.exponent_eq_one_iff
#check RingOfIntegers.monicFactorsMod
#check NumberField.classNumber
#check NumberField.classNumber_eq_one_iff
#check RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
#check RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
#check NumberField.discr
#check NumberField.InfinitePlace.nrRealPlaces
#check NumberField.InfinitePlace.nrComplexPlaces
#check NumberField.Units.rank
#check NumberField.Units.regulator
#check NumberField.Units.torsionOrder

-- mathlib: заземление (minpoly/trace/discr/места) — используемые общие леммы:
#check minpoly.eq_of_irreducible_of_monic
#check minpoly.isIntegrallyClosed_eq_field_fractions
#check AdjoinRoot.root
#check AdjoinRoot.eval₂_root
#check AdjoinRoot.powerBasis
#check Algebra.trace
#check Algebra.discr
#check Polynomial.irreducible_of_degree_le_three_of_not_isRoot

-- mathlib: квадратичная взаимность и символы (уже p-параметрические):
#check legendreSym.quadratic_reciprocity'
#check legendreSym.at_neg_one
#check legendreSym.at_two
#check legendreSym.eq_one_iff
#check legendreSym.eq_one_or_neg_one
#check ZMod.χ₄
#check ZMod.χ₄_eq_neg_one_pow

-- =====================================================================
-- §B. #check-ПРОТОКОЛ 2: КОНВЕЙЕРНЫЕ ЛЕММЫ — какие УЖЕ p/q-параметрические
--      (переиспользовать после замены K11 ↦ KQuad (cOfP p) / ω11_int ↦ θ_p)
-- =====================================================================

-- K11: ГЛАВНАЯ лемма простых степеней — q-параметрическая ПОЛНОСТЬЮ
-- (χ₁₁-значения не вычисляются: дихотомия; конкретны только q = 11-ветвь и q = 2).
#check CoeffIdentityFinal.localPowerCoeff_general
#check CoeffIdentityFinal.primePow_identity
#check CoeffIdentityFinal.coeffIdentityK11_proved
#check CoeffIdentityFinal.legendreSym_neg_eleven_eq
#check CoeffIdentityFinal.f11_root_iff_legendreSym_11
#check CoeffIdentityFinal.PinertKD
#check CoeffIdentityFinal.zetaCoeff_inert_pow_of_no_root
#check CoeffIdentityFinal.aK_split_pow_of_root

-- K7 (самый полный образец: разветвление + q=2-расщепление + UFD-порт §0c):
#check CoeffIdentity7Final.localPowerCoeff_general
#check CoeffIdentity7Final.primePow_identity
#check CoeffIdentity7Final.coeffIdentityK7
#check CoeffIdentity7Final.coeffIdentityK7_proved
#check CoeffIdentity7Final.legendreSym_neg_seven_eq
#check CoeffIdentity7Final.PowerCoeff7.aK_inert_pow
#check CoeffIdentity7Final.PowerCoeff7.aK_inert_pow_odd
#check CoeffIdentity7Final.PowerCoeff7.aK_ramified_pow
#check CoeffIdentity7Final.PowerCoeff7.aK_split_pow
#check CoeffIdentity7Final.PowerCoeff7.zetaCoeff_inert_pow
#check CoeffIdentity7Final.PowerCoeff7.aK_mul_of_coprime
#check CoeffIdentity7Final.P7KD
#check CoeffIdentity7Final.aK_K7_seven_pow

-- K23:
#check CoeffIdentity23Final.localPowerCoeff_general
#check CoeffIdentity23Final.primePow_identity
#check CoeffIdentity23Final.coeffIdentityK23_proved
#check CoeffIdentity23Final.legendreSym_neg_twentythree_eq
#check CoeffIdentity23Final.aK_split_pow_general

-- K11-инфраструктура (analytic_coeff.lean: KD-база K11 + PowerCoeff-порт):
#check AnalyticCoeff.aK_mul_of_coprime
#check AnalyticCoeff.minpolyZ_omega11
#check AnalyticCoeff.exponent_omega11_one
#check AnalyticCoeff.pZ11_map
#check AnalyticCoeff.mem_primesOver_of_absNorm_prime
#check AnalyticCoeff.PowerCoeff.zetaCoeff_inert_pow

-- свидетели заземления/classNumber (конкретные, per-p ручные):
#check WitnessP7.integral_basis
#check WitnessP7.discr_neg_seven
#check WitnessP7.minkowski_bound_lt
#check WitnessP7.ringOfIntegers_PID
#check WitnessP7.witness7_classNumber_one
#check WitnessP19.integral_basis19
#check WitnessP19.ringOfIntegers_PID_galois
#check WitnessP19.witness19_classNumber_one

-- =====================================================================
-- §C. def-ЦЕЛИ ПАРАМЕТРИЧЕСКОГО КОНВЕЙЕРА (что доказывать; 0 доказательств здесь)
-- =====================================================================

/-- G0: c_p = (p+1)/4 целое и совпадает с `AnalyticGround.cOfP`, и 1−4·c_p = −p
(ℤ-версия `one_sub_four_cOfP`; используется всеми файлами param_*). -/
def G0cNat_eq_cOfP : Prop :=
  ∀ p : ℕ, (cNat p : ℚ) = AnalyticGround.cOfP p

/-- G1 (param_ground.lean, ~30 строк): f_p = X²−X+c_p неприводим над ℚ для
p ≡ 3 (mod 4) (рациональный корень x дал бы (2x−1)² = −p < 0 — не квадрат;
отсюда `[Fact (Irreducible (fpQ p))]` и NumberField (KQuad (cOfP p)) инстанс). -/
def G1fpQ_irreducible : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Irreducible (fpQ p)

/-- G1b (param_ground.lean, ~40 строк): f_p не имеет вещественных корней/мест:
(2ω_p−1)² = −p ⟹ нет вещественных вложений (образец: no_real_embedding* в
witness_p7/19 и analytic_ground — ОДИН раз для семейства через
two_mul_omegaQuad_sub_one_sq + one_sub_four_cOfP, ~20 строк), затем
nrRealPlaces = 0, nrComplexPlaces = 1 (card_add_two_mul_card_eq_rank + finrank = 2). -/
def G1bnrComplexPlaces : Prop :=
  ∀ p : ℕ, ∀ [Fact (Irreducible (AnalyticGround.fQuad (AnalyticGround.cOfP p)))],
    p.Prime → p % 4 = 3 →
      NumberField.InfinitePlace.nrComplexPlaces (AnalyticGround.KQuad (AnalyticGround.cOfP p)) = 1

/-- G2qrParam (param_qr.lean, ~80 строк): QR-МОСТ семейства — для p ≡ 3 (mod 4),
q ≠ 2, q ≠ p: корень f_p в ZMod q существует ⟺ (q/p) = 1.
Цепочка: корень ⟺ ∃c, c² = −p (c = 2x−1; обратно x = (1+c)/2, нужен q ≠ 2)
⟺ (−p/q) = 1 ⟺ (q/p) = 1, где «(−p/q) = (q/p)» — обобщение
legendreSym_neg_eleven/seven/twentythree_eq: (−1/q)·(q/p)-произведение гасится
χ₄(q)^{(p+1)/2} = 1 ((p+1)/2 чётно); mathlib: legendreSym.at_neg_one +
legendreSym.quadratic_reciprocity'. Ветви q = p и q = 2 исключены гипотезами. -/
def G2qrParam (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Prop :=
  p % 4 = 3 → q ≠ 2 → q ≠ p →
    (∃ x : ZMod q, x ^ 2 - x + (cNat p : ZMod q) = 0) ↔ legendreSym p (q : ℤ) = 1

/-- G2_two_split (q = 2, ветвь p ≡ 7 mod 8: c_p чётно, χ_p(2) = 1): 2 расщепляется. -/
def G2_two_split : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → p % 8 = 7 →
    ∃ x : ZMod 2, x ^ 2 - x + (cNat p : ZMod 2) = 0

/-- G2_two_inert (q = 2, ветвь p ≡ 3 mod 8: c_p нечётно, χ_p(2) = −1): 2 инертен. -/
def G2_two_inert : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → p % 8 = 3 →
    ¬ ∃ x : ZMod 2, x ^ 2 - x + (cNat p : ZMod 2) = 0

/-- G3ramified_double_root (param_kd.lean, ~25 строк): разветвлённый случай —
f_p mod p = (X − r)² с r = (p+1)/2 ≡ 2⁻¹ (mod p): 2r = p+1 ≡ 1 и
r² − r + c_p ≡ 1/4 − 1/2 + c_p = c_p − 1/4, а 4(c_p − 1/4) = p+1−1 = p ≡ 0,
4 обратим ⟹ корень кратности 2. (ОБЩИЙ расчёт; частные случаи: K7 §1c q7a = X−4,
K11: (X−6)² mod 11, K23 в analytic_coeff23.) -/
def G3ramified_double_root (p : ℕ) [Fact p.Prime] : Prop :=
  p % 4 = 3 → ∃ r : ZMod p,
    (2 : ZMod p) * r = 1 ∧
    (X : (ZMod p)[X]) ^ 2 - X + C (cNat p : ZMod p) = (X - C r) ^ 2

/-- G4local_power (param_kd.lean + param_identity.lean, ~60 строк): ГЛАВНАЯ ЛЕММА
ПРОСТЫХ СТЕПЕНЕЙ для произвольного p ≡ 3 (mod 4) и произвольного простого q:
zetaCoeff K (q^k) = Σ_{i=0}^k χ_p(q)^i. Разбор (скелет — КАК В КОНВЕЙЕРАХ):
q = p (разветвлено: G3 + KD ⟹ один идеал нормы q, a = 1 = Σ χ(p)^i, χ_p(p) = 0);
χ(q) = 1 (q = 2: G2_two_split; q ≠ 2: G2qrParam ⟹ корень ⟹ a_{q^k} = k+1 через
два KD-идеала P⁺/P⁻ нормы q);
χ(q) = −1 (q ≠ 2 автоматически при p ≡ 7 mod 8; q = 2: G2_two_inert;
q ≠ 2: G2qrParam ⟹ нет корня ⟹ инертный P нормы q² ⟹ a_{q^k} = (1+(−1)^k)/2);
дихотомия legendreSym.eq_one_or_neg_one; KD-инстанциирование — §1/§1b конвейеров
с θ = omegaQuad (cOfP p) (нужно: minpoly ℤ θ = fpZ p, exponent θ = 1 — цели G5). -/
def G4local_power (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : 𝓞 K),
    minpoly ℤ ω = fpZ p → RingOfIntegers.exponent ω = 1 →
    p % 4 = 3 → ∀ q : ℕ, q.Prime → ∀ k : ℕ,
      AnalyticFactor.zetaCoeff K (q ^ k) = ∑ i ∈ Finset.range (k + 1), (AnalyticFactor.chiNat p q) ^ i

/-- G5coeff_identity (param_identity.lean, ~120 строк): ИТОГ коэффициентного
конвейера для произвольного p ≡ 3 (mod 4):
∀ n ≠ 0: a_n(K) = Σ_{d|n} χ_p(d).
Сборка — КАК В §3 конвейеров (не зависит от p!):
(i) мультипликативность суммы по делителям: chiNat_p — гомоморфизм
(chiNat_mul_general УЖЕ общий в coeff_identity7/23_final), divisorSumChi_mul
через Nat.Coprime.divisors_mul — дословный перенос;
(ii) сильная индукция по n = m·q^e (Nat.exists_prime_and_dvd,
factorization-техника) + (iii) a_{mn} = a_m·a_n при gcd = 1 — из ОБЩЕГО
UFD-порта (вывод (iv)); (iv) G4 для простых степеней.
ЗАМЕЧАНИЕ: гипотеза IsPrincipalIdealRing НЕ нужна — см. PARAM_AUDIT (2e):
мультипликативность a_n доказывается разложением идеала на нормализованные
простые множители (UFD-структура normalizedFactors идеалов дедекиндовой
области 𝓞 K есть для ЛЮБОГО NumberField; в конвейерах она портирована на
конкретные 𝓞 K11/K23/K7 по историческим причинам — для общего K тот же код
компилируется с типом Ideal (𝓞 K)). -/
def G5coeff_identity (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : 𝓞 K),
    minpoly ℤ ω = fpZ p → RingOfIntegers.exponent ω = 1 →
    p % 4 = 3 → ∀ ⦃n : ℕ⦄, n ≠ 0 →
      AnalyticFactor.zetaCoeff K n = ∑ d ∈ n.divisors, AnalyticFactor.chiNat p d

/-- G6zeta_factor (param_zeta.lean, ~40 строк): из G5 МЕХАНИЧЕСКИ (уже готово в
analytic_factor §7: dedekindZeta_eq_LSeries_zetaCoeff — rfl; LSeries_congr +
LSeries_convolution'; LSeries_one_eq_riemannZeta, LFunction_eq_LSeries):
ζ_K(s) = ζ(s)·L(s, χ_p) при Re s > 1 для произвольного p ≡ 3 (mod 4). -/
def G6zeta_factor (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : 𝓞 K),
    minpoly ℤ ω = fpZ p → RingOfIntegers.exponent ω = 1 →
    p % 4 = 3 → ∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta K s =
        riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p p) s

/-- G7special_value (param_final.lean — ОТДЕЛЬНЫЙ ТРЕК, ~200+ строк + внешняя
теория): L(1, χ_p) = π·h(−p)/√p (p ≡ 3 mod 4), h(−p) = classNumber K_p.
Это НЕ выводится из coefficient-конвейера (нужна формула номера класса
Дирихле / residue-теорема ζ_K ∼ (2^{r1}·(2π)^{r2}·h·R/(w·√|d|)); для мнимых
квадратичных: r1 = 0, r2 = 1, w = 2 (torsionOrder), R = 1 — mathlib даёт
регулятор/торсион только для конкретных полей (Units/Regulator.lean), общей
«формулы Дирихле» в mathlib НЕТ (по аудиту); для малых p (7/11/19/23) значения
уже получены per-p (analytic_special*, classNumber-свидетели). В рамках
параметризации: (а) h(K_p) — это по определению classNumber K_p, никакой
отдельной «h₋» вводить не нужно; (б) вычислимость h(−p) для произвольного p —
отдельная задача (алгоритм + верификация), вне coeffIdentity-объёма. -/
def G7special_value (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ω : 𝓞 K),
    minpoly ℤ ω = fpZ p → RingOfIntegers.exponent ω = 1 →
    NumberField.discr K = -((p : ℤ)) → p % 4 = 3 →
    DirichletCharacter.LFunction (AnalyticL.chi_p p) 1 =
      (((NumberField.classNumber K : ℝ) * Real.pi / Real.sqrt (p : ℝ)) : ℂ)

-- =====================================================================
-- PARAM_AUDIT-ВЫВОДЫ (3): ТОЧНЫЙ СПИСОК ОБЩИХ ТЕОРЕМ + ОЦЕНКА СТРОК
-- =====================================================================
--
-- A. param_ground.lean (~220 строк; из analytic_ground + witness_* + mathlib):
--    A1. cNat-арифметика: (p+1)/4, 1−4c_p = −p в ℤ/ℚ; f_p монический степени 2
--        (образцы: pZ*_natDegree/monic в 4 файлах — ~30 строк);
--    A2. f_p неприводим над ℚ для p ≡ 3 mod 4 (G1, ~30 строк);
--    A3. ω_p цел: IsIntegral ℤ (omegaQuad (cOfP p)); minpoly ℤ θ_p = fpZ p
--        (скелет: witness_p19 ШАГ D, minpolyQ→minpolyZ; ~40 строк);
--    A4. 𝓞 K_p = ℤ[θ_p]: integral_basis (существование a,b для каждого x0) +
--        exponent θ_p = 1 (~80 строк символически по c_p; образцы integral_basis*);
--        альтернатива — общий критерий: discr(f_p) = −p бесквадратен ⟹ 𝓞 = ℤ[θ]
--        (в mathlib готового НЕТ — ищем/доказываем сами; это и есть A4-ядро);
--    A5. NumberField.discr K_p = −p (матрица следов на (1, ω_p): trace 2, 1,
--        −(p+1)/2 … det = −p; ~40 строк) и nrRealPlaces = 0, nrComplexPlaces = 1
--        (G1b, ~30 строк);
--    A6. KD-вход: exponent_theta_not_dvd (тривиально из exponent = 1, ~5 строк).
--    ИТОГ: A1–A6 ЗАМЕНЯЮТ witness_p7/p19-стиль (~350 строк × p) на ОДИН файл.
--
-- B. param_qr.lean (~120 строк; из §0 coeff_identity*_final — там ~200 строк × 3):
--    B1. ZMod-леммы: two_ne_zero/four_ne_zero/neg_p_ne_zero — ОБЩИЕ (уже в каждом
--        файле идентичны, перенос ~25 строк);
--    B2. корень f_p mod q ⟺ −p квадрат в ZMod q (c = 2x−1, x = (1+c)/2; ~35 строк);
--    B3. (−p/q) = (q/p) для p ≡ 3 mod 4 (G2qrParam-ядро; обобщение
--        chi4_mul_neg_one_pow: χ₄(q)·(−1)^{((p−1)/2)·(q/2)}-гашение — ~40 строк);
--    B4. второй корень 1−x, x ≠ 1−x при q ≠ p; разложение f mod q = (X−x)(X−(1−x))
--        (общие ring-леммы ~30 строк);
--    B5. ветви q = 2: G2_two_split/G2_two_inert (~20 строк).
--
-- C. param_kd.lean (~250 строк; из §1/§1b coeff_identity*_final — там ~450 × 3):
--    C1. f_pmod p (степень/моничность/неприводимость-без-корня) — параметрические
--        образцы f11mod/f7mod/f23mod (~60 строк);
--    C2. инстанциирование KD-биекции: P^+_q(x), P^−_q(x), P^ram_q — def'ы через
--        primesOverSpanEquivMonicFactorsMod с θ = omegaQuad(cOfP p), hp из A6
--        (~60 строк; в конвейерах: PinertKD/PsplitA/B/P7KD);
--    C3. классификация простых над (q): факторы minpoly mod q суть {X−x, X−(1−x)}
--        (расщепление) / {f_p mod q} (инерция) / {(X−r)} (разветвление, G3)
--        (~80 строк; перенос monic_irred_eq_of_mem_normalizedFactors/mem_dvd);
--    C4. нормы: absNorm P = q / q² / q, инерция 1/2/1 через
--        inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' + natDegree
--        (~40 строк); G3ramified_double_root (~25 строк).
--
-- D. param_power.lean (~350 строк; ОБЩИЙ UFD-порт: PowerCoeff7-код §0c
--    coeff_identity7_final.lean — ~700 строк — с заменой (𝓞 K7) ↦ (𝓞 K), K [NumberField K];
--    в конвейерах он же лежит в AnalyticCoeff.PowerCoeff (K11) и PowerCoeff23 (K23)):
--    D1. базовые мультимножества: multiset_prod_eq_pow_card, absNorm_multiset_prod,
--        nf-леммы, liesOver_of_mem_nf_of_absNorm (~120 строк);
--    D2. eq_pow_of_single_factor + инерция (aK_inert_pow/odd: (1+(−1)^k)/2-схема,
--        zetaCoeff_inert_pow) + разветвление (aK_ramified_pow: = 1) (~100 строк);
--    D3. расщепление: multiset_prod_two_color, eq_pow_mul_candidates, aK_split_pow
--        (ровно k+1 идеалов A^i·B^{k−i}) (~90 строк);
--    D4. мультипликативность a_{mn} = a_m·a_n: underNum/mPart/mul_decomp/
--        ideal_eq_of_mul_eq/aK_mul_of_coprime (~150 строк).
--    (D1–D4 = «скелет счёта»; единственная p-зависимость — КЛАССИФИКАЦИЯ C3,
--    подаваемая через hcover-гипотезы — уже абстрактный интерфейс!)
--
-- E. param_identity.lean (~150 строк; из §2/§3 coeff_identity*_final — там ~350 × 3):
--    E1. G4local_power: разбор q (G2/G3 + C-классификация + D-счёт) (~70 строк);
--    E2. G5coeff_identity: divisorSumChi_mul (chiNat_mul_general — общий!) +
--        primePow_identity + сильная индукция coeffIdentity_ind (~80 строк;
--        текст §3 конвейеров переносится дословно с заменой 11 ↦ p).
--
-- F. param_zeta.lean (~60 строк): G6zeta_factor из G5 (адаптация analytic_factor §7;
--    в конвейерах: zetaK7_unconditional — образец, ~30 строк + формулировка).
--
-- G. param_final.lean (ОТДЕЛЬНЫЙ ТРЕК, см. вывод (2e)/(4)): G7special_value и
--    связка classNumber K_p = h(−p) — требует формулы Дирихле (в mathlib НЕТ)
--    или per-p вычислений; НЕ блокирует A–F.
--
-- СУММАРНО: A+B+C+D+E+F ≈ 220+120+250+350+150+60 ≈ 1150 строк нового кода
-- (из них D ~ 350 — механический порт существующего, C ~ 150 — перенос,
--  реально «новой математики» ~ 400–500 строк: A2–A5, B3, C2–C3 для общего θ,
--  E1-разбор). Против ~3 × (witness 350 + QR 200 + KD 450 + identity 350)
--  ≈ 4000 строк × 3 = 12000 строк конвейерного кода для p = 7/11/23.

-- =====================================================================
-- PARAM_AUDIT-ВЫВОДЫ (4): РЕКОМЕНДАЦИЯ СТРУКТУРЫ ПАРАМЕТРИЧЕСКОГО КОНВЕЙЕРА
-- =====================================================================
--
-- Файлы (каждый rc=0, 0 sorry; нумерация = порядок сборки):
--   1. param_ground.lean   — заземление семейства: cNat/fpZ-арифметика,
--      irreducible (G1), minpolyZ θ_p = fpZ p, integral_basis/exponent = 1 (G0,
--      G1b), discr K_p = −p, места (A1–A6). Импортирует analytic_ground.
--   2. param_power.lean    — ОБЩИЙ UFD-счёт (D1–D4) для любого [NumberField K]:
--      единственный «настоящий» новый файл (порт PowerCoeff7 с 𝓞 K7 ↦ 𝓞 K);
--      результат: aK_mul_of_coprime_general, aK_split_pow_general,
--      zetaCoeff_inert_pow_general, aK_ramified_pow_general.
--   3. param_qr.lean       — квадратичная взаимность семейства: G2qrParam,
--      G2_two_split/inert, корни/разложения (B1–B5).
--   4. param_kd.lean       — KD-классификация для K_p/θ_p (C1–C4 + G3):
--      идеалы P^±_q, P^ram_p с нормами/инерциями/классификацией.
--   5. param_identity.lean — G4local_power + G5coeff_identity (E1–E2) —
--      ФИНАЛЬНАЯ ЦЕЛЬ: `coeffIdentity_p : ∀ p [Fact p.Prime] (hp4 : p % 4 = 3),
--      …G5coeff_identity p…` (закрывается инстанцированием K := KQuad (cOfP p),
--      ω := θ_p, используя 1–4).
--   6. param_zeta.lean     — G6zeta_factor: ζ_{K_p} = ζ·L(χ_p) (Re s > 1).
--   7. param_final.lean    — (опциональный трек) G7: L(1,χ_p) = π·h(−p)/√p,
--      h(−p) = classNumber K_p; для p с h = 1 (7, 11, 19; и p = 2? нет) сводится
--      к уже доказанным specialValue_*; в общем виде — формула Дирихле.
--
-- Точки переиспользования (существующие файлы НЕ трогаем, только импортируем):
--   * analytic_ground.lean: cOfP/fQuad/KQuad/omegaQuad/one_sub_four_cOfP/
--     two_mul_omegaQuad_sub_one_sq/… (K11-заземление оставить как образец);
--   * analytic_factor.lean: aK/zetaCoeff/chiNat/dirichletConv/LSeries-редукция;
--   * coeff_identity7_final.lean §0c: PowerCoeff7 (исходник param_power.lean);
--   * coeff_identity23_final.lean: aK_split_pow_general (общий счёт расщепления —
--     уже написан над 𝓞 K23, переносится механически);
--   * coeff_identity*_final.lean §3: coeffIdentity_ind/divisorSumChi_mul-текст
--     (переносится дословно с χ₁₁ ↦ χ_p; chiNat_mul_general уже p-общий).
--   * mathlib: NumberField/Ideal/KummerDedekind.lean (KD-биекция — ВСЯ тяжёлая
--     теория), NumberField/Basic.lean (instance NumberField (AdjoinRoot f)),
--     ClassNumber.lean (класс-номер/Минковский — для param_final.lean),
--     LegendreSymbol/QuadraticReciprocity.lean (QR, at_two).
-- =====================================================================

end ParamAudit
