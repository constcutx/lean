import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals

/-!
# probe_generalized_bernoulli.lean — РАЗВЕДКА: обобщённые числа Бернулли B₁,χ (задача B0)

Цель: есть ли в mathlib готовые «B₁,χ»; как определить  B₁,χ = (1/p)·Σ_{a=1}^{p−1} χ(a)·a
(χ : DirichletCharacter ℂ p, т.е. MulChar (ZMod p) ℂ, χ(0)=0 автоматически);
какие леммы дают существование комплексных характеров порядка 2k на (ZMod p)ˣ
(нужно для DFT-3: X_{T/2} = (1/k)·Σ_j B₁,ψ^{1+2j}(b − ψ(b)^{1+2j}), ψ(b) = −1).

Итог разведки (точные имена/сигнатуры) — внизу файла и в комментариях секций.
Все #check ниже — реально компилируются (rc=0; в файле нет недоказанных мест).
-/

noncomputable section

namespace ProbeGB

-- ============================================================
-- 1) ЧТО ЕСТЬ В MATHLIB: #check-отчёт
-- ============================================================

-- ---------- 1.1 Базовые характеры ----------
-- DirichletCharacter R n = MulChar (ZMod n) R  (abbrev!)
#check DirichletCharacter
#check MulChar
#check MulChar.mk
#check MulChar.trivial
#check MulChar.toUnitHom
#check MulChar.ofUnitHom
#check MulChar.equivToUnitHom
#check MulChar.mulEquivToUnitHom
#check MulChar.map_nonunit
#check MulChar.map_zero
#check MulChar.pow_apply_coe
#check MulChar.pow_apply'
#check MulChar.coe_mk
#check MulChar.eq_iff
#check MulChar.ofRootOfUnity
#check MulChar.ofRootOfUnity_spec
#check MulChar.equiv_rootsOfUnity
#check MulChar.apply_mem_rootsOfUnity
-- Имя `MulChar.IsNontrivial` в этой версии mathlib ОТСУТСТВУЕТ (упомянуто только в docstring);
-- нетривиальность характера = «χ ≠ 1» в группе характеров.
#check MulChar.IsQuadratic
#check Fintype.card_units
#check ZMod.card_units
#check DirichletCharacter.toUnitHom_eq_char'
#check DirichletCharacter.changeLevel
#check DirichletCharacter.mulEquiv_units
#check DirichletCharacter.fintype

-- ---------- 1.2 Цикличность (ZMod p)ˣ / существование примитивного корня ----------
#check IsCyclic
#check IsCyclic.exists_generator
#check ZMod.isCyclic_units_prime
#check ZMod.card_units_eq_totient
#check ZMod.isCyclic_units_iff
#check ZMod.orderOf_five
#check orderOf
#check IsPrimitiveRoot
#check IsPrimitiveRoot.pow_eq_one
#check IsPrimitiveRoot.dvd_of_pow_eq_one
#check IsPrimitiveRoot.isUnit
#check orderOf_eq_iff
#check IsPrimitiveRoot.iff_def

-- ---------- 1.3 Существование характеров порядка 2k (КЛЮЧЕВОЕ для DFT) ----------
-- «Если n ∣ p−1 и в R есть примитивный n-й корень ζ, то ∃ χ : MulChar (ZMod p) R, orderOf χ = n»
#check MulChar.exists_mulChar_orderOf
-- Частный случай: характер порядка p−1
#check MulChar.exists_mulChar_orderOf_eq_card_units
-- Комплексный примитивный корень: ζ_{2k} = exp (2*π*I/(2k))
#check Complex.isPrimitiveRoot_exp
#check Complex.isPrimitiveRoot_exp_of_coprime
#check Complex.isPrimitiveRoot_I
#check Complex.mem_rootsOfUnity
#check Complex.card_rootsOfUnity
#check Complex.exp_two_pi_mul_I
#check Complex.exp_eq_one_iff
#check HasEnoughRootsOfUnity.exists_primitiveRoot

-- ---------- 1.4 Числа Бернулли (обычные, ℚ) ----------
#check bernoulli
#check bernoulli'
#check bernoulli'_zero
#check bernoulli'_one
#check bernoulli'_two
#check bernoulli'_three
#check bernoulli'_four
#check sum_bernoulli
#check sum_bernoulli'
#check Bernoulli.vonStaudt_clausen
#check bernoulliPowerSeries
#check bernoulli'PowerSeries

-- ---------- 1.5 ZMod: val и суммы ----------
#check ZMod.val
#check ZMod.finEquiv
#check ZMod.val_lt
#check ZMod.val_natCast_of_lt
#check ZMod.val_injective
#check ZMod.val_zero
#check ZMod.val_ne_zero
#check ZMod.val_pos
#check ZMod.unitOfCoprime
#check ZMod.unitsEquivCoprime
#check ZMod.val_coe_unit_coprime
#check ZMod.natCast_zmod_val
#check ZMod.val_neg_of_ne_zero
#check Fintype.sum_bijective
#check Finset.sum_range_id_mul_two
#check Finset.sum_range_id

-- ---------- 1.6 монстры: L-функции Дирихле (соседняя разведка probe_analytic) ----------
#check DirichletCharacter.LFunction
#check DirichletCharacter.LFunction_eq_LSeries

-- ============================================================
-- 2) ОПРЕДЕЛЕНИЕ «ОБОБЩЁННОГО ЧИСЛА БЕРНУЛЛИ» B₁,χ  (чистые def, rc=0)
-- ============================================================
-- Вывод разведки (п. 1 задачи B0): ГОТОВОГО B₁,χ в mathlib НЕТ.
-- (Есть только классические bernoulli/bernoulli' : ℕ → ℚ и полиномы
-- BernoulliPolynomials; L-функции Дирихле есть, см. 1.6.)
-- Поэтому определяем сами в терминах мультипликативных характеров mathlib.

/-- B₁,χ := (1/p) · Σ_{a=1}^{p−1} χ(a)·a, где a отождествляется с наименьшим
неотрицательным представителем вычета (ZMod.val, у нас 0..p−1; для a ≠ 0 это 1..p−1).

χ : DirichletCharacter ℂ p  — это по определению (abbrev, Mathlib/NumberTheory/
DirichletCharacter/Basic.lean)  MulChar (ZMod p) ℂ, т.е. характер ВСЕГО кольца ZMod p;
на необратимых элементах MulChar обязан быть 0 (`MulChar.map_nonunit`), поэтому
«продолжение χ(0)=0» и даже больше — «χ(неединица)=0» — встроено в тип.
Сумма здесь идёт по ВСЕМ вычетам; слагаемое при a=0 равно χ(0)·0 = 0, т.е. сумма
равна классической Σ_{a=1}^{p−1} χ(a)·a (для простого p неединица — только 0). -/
def genBernoulli1 (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) : ℂ :=
  (p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ)

/-- Вариант, буквально повторяющий формулу из задачи (χ : (ZMod p)ˣ →* ℂ — гомоморфизм
группы единиц; продолжение на 0 не требуется, поскольку сумма по единицам). -/
def genBernoulli1Units (p : ℕ) [NeZero p] (χ : (ZMod p)ˣ →* ℂ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ u : (ZMod p)ˣ, χ u * ((u : ZMod p).val : ℂ)

/-- Степени характера: в DFT-формулах нужны χ^{1+2j} (j = 0..k−1).
Значения: для единиц `MulChar.pow_apply_coe`, для всех вычетов при m ≠ 0
`MulChar.pow_apply'`:  (χ ^ m) a = χ a ^ m. -/
abbrev genCharPow {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) (m : ℕ) :
    DirichletCharacter ℂ p :=
  χ ^ m

-- ============================================================
-- 3) РЕЗЮМЕ-РАЗВЕДКА И РЕКОМЕНДАЦИИ (что доказывать в B2/B1 и ЧЕМ)
-- ============================================================
-- (все леммы ниже реально существуют — см. #check-секцию 1; формулировки теорем,
-- которые ещё не доказаны, оставлены комментариями — незавершённых доказательств в файле нет!)

/-!
### (а) Тривиальный характер: B₁,χ₀ = (p−1)/2   [цель-лемма для B2/B1]

Заявление (ДОКАЗАТЬ в рабочем файле, не здесь):
```
theorem genBernoulli1_trivial_char (p : ℕ) [Fact p.Prime] :
    genBernoulli1 p (MulChar.trivial (ZMod p) ℂ) = ((p : ℂ) - 1) / 2
```
План (все ингредиенты проверены #check):
  1. `MulChar.trivial (ZMod p) ℂ a = if IsUnit a then 1 else 0`; в поле ZMod p
     `IsUnit a ↔ a ≠ 0` (isUnit_iff_ne_zero); `MulChar.trivial _ _ 0 = 0`.
     Отсюда терм-лемма: trivial-char a * (a.val : ℂ) = (a.val : ℂ) (a=0: 0·0=0).
  2. Сумма представителей: `∑ a : ZMod p, (a.val : ℂ) = ∑ i in Finset.range p, (i : ℂ)`
     — биекция a ↦ a.val (инъективность `ZMod.val_injective p`; обратно i ↦ (i : ZMod p),
     `ZMod.val_natCast_of_lt` и `ZMod.natCast_zmod_val`), либо `ZMod.finEquiv p`.
  3. `Finset.sum_range_id_mul_two p : (∑ i ∈ range p, i) * 2 = p * (p - 1)` (в ℕ);
     кастуем в ℂ (congrArg Nat.cast + push_cast): `S * 2 = (p:ℂ)*((p:ℂ)-1)`.
  4. `field_simp` c `(p : ℂ) ≠ 0` (из p.Prime) и `(2 : ℂ) ≠ 0`: получаем
     `genBernoulli1 p χ₀ = (p:ℂ)⁻¹ * S = ((p : ℂ) - 1) / 2`. ∎

### (б) Существование комплексного характера порядка 2k на (ZMod p)ˣ  [ключ для DFT-3]

Всё необходимое УЖЕ ЕСТЬ в mathlib (это главный положительный результат разведки):

* `ZMod.isCyclic_units_prime (hp : p.Prime) : IsCyclic (ZMod p)ˣ`
  (RingTheory/ZMod/UnitsCyclic.lean; для [Fact p.Prime] это даже instance),
  генератор: `IsCyclic.exists_generator`.
* примитивный комплексный корень степени 2k:
  `Complex.isPrimitiveRoot_exp (n : ℕ) (h0 : n ≠ 0) :
     IsPrimitiveRoot (Complex.exp (2 * π * I / n)) n`
  (RingTheory/RootsOfUnity/Complex.lean).
* характер с ЗАДАННЫМ порядком:
  `MulChar.exists_mulChar_orderOf (F : Type) [Field F] [Fintype F]
     {R} [CommRing R] {n : ℕ} (h : n ∣ Fintype.card F - 1) {ζ : R}
     (hζ : IsPrimitiveRoot ζ n) : ∃ χ : MulChar F R, orderOf χ = n`
  (NumberTheory/MulChar/Lemmas.lean, F := ZMod p при [Fact p.Prime],
   `Fintype.card (ZMod p) = p`, т.е. гипотеза: n ∣ p - 1).
* характеры, отправляющие КОНКРЕТНЫЙ генератор g в заданный корень ζ:
  `MulChar.ofRootOfUnity (hζ : ζ ∈ rootsOfUnity (Fintype.card Mˣ) R)
     (hg : ∀ x, x ∈ Subgroup.zpowers g) : MulChar M R`  с
  `MulChar.ofRootOfUnity_spec ... : ofRootOfUnity hζ hg g = ζ`,
  `MulChar.equiv_rootsOfUnity (M R) [IsCyclic Mˣ] : MulChar M R ≃* rootsOfUnity ... R`,
  `MulChar.eq_iff` (два характера равны, если равны на генераторе).

Итоговая теорема существования (сформулировать и доказать в рабочем файле):
```
theorem exists_char_order {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0 < k)
    (hdiv : 2 * k ∣ p - 1) :
    ∃ ψ : DirichletCharacter ℂ p, orderOf ψ = 2 * k
```
Доказательство: `MulChar.exists_mulChar_orderOf (F := ZMod p) (R := ℂ)
  (n := 2 * k) (by simpa using hdiv) (Complex.isPrimitiveRoot_exp (2 * k) (by omega))`.
(Если в DFT нужен характер c ψ(b) = ζ_{2k}^s на конкретном b порядка 2k — строить через
`MulChar.ofRootOfUnity` с g = b (b — генератор подгруппы порядка 2k:
b = g^((p−1)/(2k)) для генератора g из isCyclic_units_prime).)

### (в) Порядки и значения степеней χ^m

- `MulChar.pow_apply_coe (χ) (n : ℕ) (a : Rˣ) : (χ ^ n) a = χ a ^ n`
- `MulChar.pow_apply' (χ) {n : ℕ} (hn : n ≠ 0) (a : R) : (χ ^ n) a = χ a ^ n`
- `orderOf χ` — порядок в группе характеров (CommGroup), `orderOf_eq_iff`,
  `IsPrimitiveRoot.iff_def`, `IsPrimitiveRoot.dvd_of_pow_eq_one`.
- для тривиальной/нетривиальной суммы значений: класс. ортогональность есть в
  DirichletCharacter/Orthogonality.lean (`sum_characters_eq`, `sum_char_inv_mul_char_eq`),
  суммы Гаусса — DirichletCharacter/GaussSum.lean (см. probe_analytic.lean).

### (г) Замечания по импортам/производительности (для родителя)

- Минимально для работы с MulChar на (ZMod p): `Mathlib.NumberTheory.MulChar.Basic`
  (тянет `DirichletCharacter.Basic` как отдельный лёгкий файл).
- Для `exists_mulChar_orderOf` и `ofRootOfUnity`/`equiv_rootsOfUnity` нужен
  `Mathlib.NumberTheory.MulChar.Lemmas` (тянет `RingTheory.RootsOfUnity.Complex`,
  т.е. анализ: exp, π; олеаны в ath/lean уже собраны — компиляция ~минуты).
- Цикличность: `Mathlib.RingTheory.ZMod.UnitsCyclic` (лёгкий).
- L-функции Дирихле: `Mathlib.NumberTheory.LSeries.DirichletContinuation` — ТЯЖЁЛЫЙ,
  тянуть только для аналитической части (в B2).
- `Mathlib.Data.Complex.Exponential` ОТДЕЛЬНО импортировать НЕЛЬЗЯ: его олеана нет
  в ath/lean/.lake (поэтому в этом файле он заменён на RootsOfUnity.Complex,
  который уже тянет exp). Полная сборка mathlib не требуется.
- Суммирование val: готовой леммы «Σ_{u:(ZMod p)ˣ} u.val = p(p−1)/2» в mathlib НЕТ
  (grep по sum_val пуст); доказывать через sum_range_id_mul_two + val_injective
  (см. план (а)). Кардинальность: `ZMod.card_units (p) [Fact p.Prime] :
  Fintype.card (ZMod p)ˣ = p - 1` (FieldTheory/Finite/Basic) и
  `ZMod.card_units_eq_totient n`.
- Для перевода сумм по вычетам в суммы по ℕ удобны `ZMod.val_natCast_of_lt`,
  `ZMod.natCast_zmod_val`, `ZMod.val_neg_of_ne_zero` (val(−a) = n − val a при a ≠ 0).
-/

end ProbeGB
