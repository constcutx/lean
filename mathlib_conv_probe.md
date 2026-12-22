# mathlib_conv_probe — точные сигнатуры лемм для свёртки (фаза 3)

Среда: mathlib `Mathlib/` = `/Users/constcut/lean_test/.lake/packages/mathlib/Mathlib`
(lean 4.34.0-rc2; core = `/Users/constcut/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/src/lean/Init`).

⚠️ Важно: часть «базовых» лемм (Nat/Int деление) в этом дереве **переехала в core Lean** и в
исходниках Mathlib их деклараций нет — но они доступны из любого файла, импортирующего Mathlib.
Формат: `имя : сигнатура` — файл:строка — статус.

---

## 1. Finset-перестановки сумм

Все определения — мультипликативные в исходнике, аддитивные (`sum_*`) порождаются `@[to_additive]`.
Файл: `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean` (namespace `Finset`, `section bij`, `[CommMonoid M]`; аддитивный вариант: `[AddCommMonoid M]`).

- ✅ `Finset.sum_bij : {ι κ M : Type*} → [AddCommMonoid M] → {s : Finset ι} → {t : Finset κ} →
    {f : ι → M} → {g : κ → M} → (i : ∀ a ∈ s, κ) → (hi : ∀ a ha, i a ha ∈ t) →
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂) →
    (i_surj : ∀ b ∈ t, ∃ a ha, i a ha = b) → (h : ∀ a ha, f a = g (i a ha)) →
    (∑ x ∈ s, f x) = (∑ x ∈ t, g x)`
    — Defs.lean:452-463 (`prod_bij`, `to_additive`) ✅
- ✅ `Finset.sum_bij' : … (i : ∀ a ∈ s, κ) → (j : ∀ a ∈ t, ι) → (hi : ∀ a ha, i a ha ∈ t) →
    (hj : ∀ a ha, j a ha ∈ s) → (left_inv : ∀ a ha, j (i a ha) (hi a ha) = a) →
    (right_inv : ∀ a ha, i (j a ha) (hj a ha) = a) → (h : ∀ a ha, f a = g (i a ha)) →
    (∑ x ∈ s, f x) = (∑ x ∈ t, g x)`
    — Defs.lean:472-485 (`prod_bij'`, `to_additive`) ✅
- ✅ `Finset.sum_nbij (i : ι → κ) (hi : ∀ a ∈ s, i a ∈ t) (i_inj : (s : Set ι).InjOn i)
    (i_surj : (s : Set ι).SurjOn i t) (h : ∀ a ∈ s, f a = g (i a)) : …`
    — Defs.lean:494-504 (`prod_nbij`, `to_additive`; есть и `sum_nbij'`, `sum_equiv` :527-539)
- ✅ `Fintype.sum_bijective (e : ι → κ) (he : e.Bijective) (f : ι → M) (g : κ → M)
    (h : ∀ x, f x = g (e x)) : (∑ x, f x) = (∑ x, g x)`
    — Defs.lean:717-723 (namespace `Fintype`; `[Fintype ι] [Fintype κ]`)
- ✅ `Fintype.sum_equiv (e : ι ≃ κ) (f : ι → M) (g : κ → M) (h : ∀ x, f x = g (e x)) : …`
    — Defs.lean:738-743
- ✅ `Function.Bijective.sum_comp {e : ι → κ} (he : e.Bijective) (g : κ → M) :
    (∑ i, g (e i)) = (∑ i, g i)` — Defs.lean:745-747 (именно это удобно для свёрток:
    пример `NumberTheory/MulChar/Basic.lean:610`: `b.mulLeft_bijective.sum_comp _`)
- ⚠️ аналог для фильтров с подсуммами по `∈ s`: те же `sum_bij`/`sum_bij'` (зависимые) или
  `sum_bijective` (Defs.lean:547, `prod_bijective` + `to_additive`).

## 2. Биекции умножения (группа/поле, ZMod-версии)

- ✅ `Group.mulLeft_bijective (a : G) : Function.Bijective (a * ·)` — `[Group G]`
    `Mathlib/Algebra/Group/Units/Equiv.lean:115` (namespace `Equiv`, `_root_.Group.mulLeft_bijective`)
- ✅ `Group.mulRight_bijective (a : G) : Function.Bijective (· * a)` — там же :138
- ✅ `_root_.mulLeft_bijective₀ (a : G₀) (ha : a ≠ 0) : Function.Bijective (a * · : G₀ → G₀)` —
    `[GroupWithZero G₀]` `Mathlib/Algebra/GroupWithZero/Units/Equiv.lean:37`
- ✅ `_root_.mulRight_bijective₀ (a : G₀) (ha : a ≠ 0) : Function.Bijective ((· * a) : G₀ → G₀)` —
    там же :46
- ✅ `mul_left_injective₀ (hb : b ≠ 0) : Function.Injective fun a => a * b` —
    `Mathlib/Algebra/GroupWithZero/Defs.lean:84`; `mul_right_injective₀ (ha : a ≠ 0) :
    Function.Injective (a * ·)` — там же :58
- ✅ `Units.mulLeft_bijective (a : Mˣ) : Function.Bijective ((a * ·) : M → M)` — `[Monoid M]`
    `Mathlib/Algebra/Group/Units/Equiv.lean:67`; `Units.mulRight_bijective` :84
- ✅ `mul_left_bijective_of_finite₀ [IsRightCancelMulZero M] {a : M} (ha : a ≠ 0) : …` (биекция
    умножения в конечном кольце), `mul_right_bijective_of_finite₀` —
    `Mathlib/RingTheory/IntegralDomain.lean:49` и :45
- ⚠️ Отдельных «ZMod-версий» нет: для `ZMod p` (поле при `[Fact p.Prime]`) используется
    `mulLeft_bijective₀` — см. готовый образец в `Mathlib/NumberTheory/GaussSum.lean:183`
    (`Fintype.sum_bijective _ (mulLeft_bijective₀ b hb) _ _ fun x ↦ ?_`).
- ✅ инъективные: `mul_left_injective`/`mul_right_injective` (Semigroup, для сокращения) —
    `Mathlib/Algebra/Group/Semigroup.lean:128` и :103.

## 3. Finset.univ для ZMod / Fintype

- ✅ `ZMod.fintype : ∀ (n : ℕ) [NeZero n], Fintype (ZMod n)` — `Mathlib/Data/ZMod/Defs.lean:158`
    (`| n + 1 => Fin.fintype (n + 1)`; для `ZMod 0` — `Infinite`, :162)
- ✅ `ZMod.card (n : ℕ) [Fintype (ZMod n)] : Fintype.card (ZMod n) = n` — Defs.lean:166
- ✅ `ZMod.commRing (n : ℕ) : CommRing (ZMod n)` — Defs.lean:175 (поле для `[Fact p.Prime]` —
    инстансы рядом в Defs.lean)
- ⚠️ Отдельных лемм вида `card_univ (ZMod n)`/«сумма по univ ZMod» в дереве нет: `Finset.univ`
    получается из `Fintype` автоматически; `Finset.card_univ`-свёртки идут через
    `ZMod.card` + `simp`. Перестановка сумм по `univ` — через `Fintype.sum_bijective` (п. 1).
- ✅ (общий каркас) `Fintype.card_fin`, `Finset.sum_univ`/«`∑ x, f x`» — стандарт.

## 4. ZMod.val (Mathlib/Data/ZMod/Basic.lean)

- ✅ `val : ∀ {n : ℕ}, ZMod n → ℕ` — Basic.lean:57
- ✅ `val_lt {n : ℕ} [NeZero n] (a : ZMod n) : a.val < n` — Basic.lean:61
- ✅ `val_natCast (n a : ℕ) : (a : ZMod n).val = a % n` — Basic.lean:89
- ✅ `val_natCast_of_lt {n a : ℕ} (h : a < n) : (a : ZMod n).val = a` — Basic.lean:95
- ✅ `natCast_zmod_val {n : ℕ} [NeZero n] (a : ZMod n) : (a.val : ZMod n) = a` — Basic.lean:205
- ✅ `val_injective (n : ℕ) [NeZero n] : Function.Injective (val : ZMod n → ℕ)` — Basic.lean:626
- ✅ `cast_eq_val [NeZero n] (a : ZMod n) : (cast a : R) = a.val` — Basic.lean:182
- ⚠️ «`val_cast`» как одноимённой леммы нет; аналоги по месту:
  `val_cast_of_lt {n} {a : ℕ} (h : a < n) : (a : ZMod n).val = a` :1009,
  `val_cast_zmod_lt {m} [NeZero m] (n : ℕ) [NeZero n] (a : ZMod m) : …` :1012,
  `val_cast_eq_val_of_lt` :1050
- ✅ арифметика: `val_add {n} [NeZero n] (a b) : (a + b).val = (a.val + b.val) % n` :651,
  `val_mul (a b) : (a * b).val = a.val * b.val % n` :677, `neg_val` :1031,
  `val_eq_zero : ∀ n (a), a.val = 0 ↔ a = 0` :489, `val_pos` :976
- ✅ (доп.) `valMinAbs`-семейство для симметричных представителей — `Mathlib/Data/ZMod/ValMinAbs.lean`
  (`valMinAbs_def_pos` :29, `coe_valMinAbs` :35, `valMinAbs_inj` :48).

## 5. floor / деление рациональных

- ❌ Готовой леммы «`⌊(a : ℚ) / (b : ℚ)⌋ = a / b` для Nat / `b ∣ a`» **нет** (проверено: всё
  дерево Mathlib + core; `floor_div`, `div_eq_floor`, `Int.floor_div`,
  `Nat.floor_div`, `Rat.floor*` — отсутствуют).
- ✅ Кирпичи для ручного доказательства:
  - `Rat.natCast_div` (в файле называется `natCast_div`, namespace Rat/`Data.Rat`) :
    `(a b : ℕ) (h : b ∣ a) : ((a / b : ℕ) : ℚ) = a / b` — `Mathlib/Data/Rat/Lemmas.lean:269`
  - `floor_eq_iff : ⌊a⌋ = z ↔ ↑z ≤ a ∧ a < z + 1` — `Mathlib/Algebra/Order/Floor/Ring.lean:141`
  - `floor_natCast (n : ℕ) : ⌊(n : R)⌋ = n` — Ring.lean:169
  - `floor_intCast (z : ℤ) : ⌊(z : R)⌋ = z` — Ring.lean:165
  - `Nat.floor` (⌊·⌋₊, FloorSemiring): `floor_eq_iff (ha : 0 ≤ a) : ⌊a⌋₊ = n ↔ ↑n ≤ a ∧ a < ↑n + 1`
    — `Mathlib/Algebra/Order/Floor/Semiring.lean:50`; `floor_natCast (n : ℕ) : ⌊(n : R)⌋₊ = n` :68
  - `Nat.cast_div` (общий): если `n ∣ m`, то `↑(m / n) = ↑m / ↑n` — декларация вне дерева
    (используется в `Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt.lean:146`,
    `Mathlib/RingTheory/Discriminant.lean:194`); сигнатура по использованию:
    `Nat.cast_div (h : n ∣ m) : ((m / n : ℕ) : α) = (m : α) / n`
  - ⚠️ Инстанс `FloorRing ℚ` не проверялся отдельно (`#synth FloorRing ℚ`) — в Mathlib floor над
    ℚ/ℝ используется повсеместно (`floor_intCast`/`floor_natCast` в
    `Topology/Instances/Nat.lean:57`, `NumberTheory/AbelSummation.lean:182`).
  - Полезное в core: `Int.sub_floor_div_mul_nonneg`, `Int.sub_floor_div_mul_lt` (для ℝ).

## 6. LegendreSymbol (Mathlib/NumberTheory/LegendreSymbol/Basic.lean)

Контекст файла: `variable (p : ℕ) [Fact p.Prime]`, `section Legendre`, `namespace legendreSym`.
`def legendreSym (a : ℤ) : ℤ := quadraticChar (ZMod p) a` — Basic.lean:109.

- ✅ `legendreSym.eq_pow (a : ℤ) : (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2)` — :116
  (критерий Эйлера; есть также `euler_criterion` :62 и
  `pow_div_two_eq_neg_one_or_one {a : ZMod p} (ha : a ≠ 0) : a ^ (p/2) = 1 ∨ a ^ (p/2) = -1` :75)
- ✅ `legendreSym.eq_one_or_neg_one {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = 1 ∨ legendreSym p a = -1` — :135
- ✅ `legendreSym.mul (a b : ℤ) : legendreSym p (a * b) = legendreSym p a * legendreSym p b` —
    :154 (protected; мультипликативность; также `hom : ℤ →*₀ ℤ` :159)
- ✅ `legendreSym.mod (a : ℤ) : legendreSym p a = legendreSym p (a % p)` — :176 (protected)
- ✅ `legendreSym.at_zero : legendreSym p 0 = 0` — :148 (`at_one` :151)
- ✅ `legendreSym.at_neg_one (hp : p ≠ 2) : legendreSym p (-1) = χ₄ p` — :274
- ✅ `legendreSym.at_neg (hp : p ≠ 2) (a : ℤ) : legendreSym p (-a) = χ₄ p * legendreSym p a` — :279
- ✅ (доп.) `eq_zero_iff (a : ℤ) : legendreSym p a = 0 ↔ (a : ZMod p) = 0` :144,
  `sq_one` :166, `sq_one'` :170, `eq_neg_one_iff` :190, `eq_one_iff` :180.
- Примечание: `χ₄`/`χ₈'` — обозначения значений квадратичного характера (ZModChar.lean).

## 7. quadraticChar / MulChar

Файл: `Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean` (переменная `F` —
конечное поле: секция файла `[Field F] [Fintype F]`; для свёртки подставляется `F = ZMod p`,
`[Fact p.Prime]`).

- ✅ `def quadraticChar : MulChar F ℤ` — Basic.lean:120
- ✅ `quadraticChar_dichotomy {a : F} (ha : a ≠ 0) :
    quadraticChar F a = 1 ∨ quadraticChar F a = -1` — QuadraticChar/Basic.lean:149
- ✅ `quadraticChar_sq_one {a : F} (ha : a ≠ 0) : quadraticChar F a ^ 2 = 1` — :145
  (`sq_one'` :140; `eq_zero_iff` :127; `zero` :130; `one_iff_isSquare` :134;
  `eq_neg_one_iff_not_one` :154; `neg_one_iff_not_isSquare` :159)
- ✅ `quadraticChar_sum_zero (hF : ringChar F ≠ 2) : (∑ a : F, quadraticChar F a) = 0` — :239
  (= `sum_eq_zero_of_ne_one (quadraticChar_ne_one hF)`; `quadraticChar_ne_one (hF :
  ringChar F ≠ 2) : quadraticChar F ≠ 1` :207)
- ✅ `quadraticChar_isQuadratic : (quadraticChar F).IsQuadratic` — :199
- ✅ `quadraticChar_neg_one [DecidableEq F] (hF : ringChar F ≠ 2) :
    quadraticChar F (-1) = χ₄ (Fintype.card F)` — :258
- ✅ `quadraticChar_eq_pow_of_char_ne_two (hF : ringChar F ≠ 2) (a : F) :
    (quadraticChar F a : F) = a ^ (Fintype.card F / 2)` — :185 (для ZMod p: `card = p`, даёт
    связь с `legendreSym.eq_pow`)
- ✅ `quadraticChar_card_sqrts (hF : ringChar F ≠ 2) (a : F) :
    #{x : F | x ^ 2 = a}.toFinset = quadraticChar F a + 1` — :214

`Mathlib/NumberTheory/MulChar/Basic.lean`:
- ✅ `def IsQuadratic (χ : MulChar R R') : Prop := ∀ a, χ a = 0 ∨ χ a = 1 ∨ χ a = -1` —
    `[CommMonoid R] [CommRing R']` — MulChar/Basic.lean:441
- ✅ `IsQuadratic.inv (hχ : χ.IsQuadratic) : χ⁻¹ = χ` — :519; `IsQuadratic.sq_eq_one (hχ) :
    χ ^ 2 = 1` — :530; `IsQuadratic.pow_char …` :535; `IsQuadratic.pow_even` :545;
    `IsQuadratic.pow_odd` :551
- ✅ `sum_eq_zero_of_ne_one [IsDomain R'] {χ : MulChar R R'} (hχ : χ ≠ 1) :
    (∑ a, χ a) = 0` — `[CommMonoid R] [Fintype R] [CommRing R']` — :607
- ✅ `sum_one_eq_card_units [DecidableEq R] : (∑ a, (1 : MulChar R R') a) = Fintype.card Rˣ` —
    :614
- Аддитивные аналоги в `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`
  (`AddChar.sum_eq_zero_of_ne_one [IsDomain R'] {ψ : AddChar R R'} (hψ : ψ ≠ 1) :
  (∑ a, ψ a) = 0` — :241; `sum_eq_card_of_eq_one` :251; `sum_mulShift` :258;
  построение `zmodChar (n : ℕ) [NeZero n] {ζ : C} (hζ : ζ ^ n = 1) : AddChar (ZMod n) C` :139).

## 8. GaussSum (Mathlib/NumberTheory/GaussSum.lean)

Контекст: `{R : Type u} [CommRing R] [Fintype R]`, `{R' : Type v} [CommRing R']`.

- ✅ `def gaussSum (χ : MulChar R R') (ψ : AddChar R R') : R' := ∑ a, χ a * ψ a` — :72
- ✅ `gaussSum_mulShift (χ : MulChar R R') (ψ : AddChar R R') (a : Rˣ) :
    χ a * gaussSum χ (mulShift ψ a) = gaussSum χ ψ` — :76
- ✅ `gaussSum_mul {R} [CommRing R] [Fintype R] {R'} [CommRing R']
    (χ φ : MulChar R R') (ψ : AddChar R R') :
    gaussSum χ ψ * gaussSum φ ψ = ∑ t : R, ∑ x : R, χ x * φ (t - x) * ψ t` — :149
    (затем секция усиливается до `[Field R] [Fintype R] [IsDomain R']`, :164-171)
- ✅ `gaussSum_mul_gaussSum_eq_card {χ : MulChar R R'} (hχ : χ ≠ 1) {ψ : AddChar R R'}
    (hψ : IsPrimitive ψ) : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R` — :188
    (R — конечное поле)
- ✅ `gaussSum_sq {χ : MulChar R R'} (hχ₁ : χ ≠ 1) (hχ₂ : IsQuadratic χ)
    {ψ : AddChar R R'} (hψ : IsPrimitive ψ) : gaussSum χ ψ ^ 2 = χ (-1) * Fintype.card R` — :222
- ✅ `gaussSum_frob (p : ℕ) [Fact p.Prime] [CharP R' p] (χ : MulChar R R') (ψ : AddChar R R') :
    gaussSum χ ψ ^ p = gaussSum (χ ^ p) (ψ ^ p)` — :245
- ✅ `MulChar.IsQuadratic.gaussSum_frob (hp : IsUnit (p : R)) {χ : MulChar R R'}
    (hχ : IsQuadratic χ) (ψ : AddChar R R') : gaussSum χ ψ ^ p = χ p * gaussSum χ ψ` — :254
- ✅ `MulChar.IsQuadratic.gaussSum_frob_iter (n : ℕ) (hp : IsUnit (p : R)) {χ} (hχ) (ψ) :
    gaussSum χ ψ ^ p ^ n = χ ((p : R) ^ n) * gaussSum χ ψ` — :264
- ✅ (доп.) `gaussSum_ne_zero_of_nontrivial` :215, `gaussSum_one_one` :108,
  `gaussSum_one_right` :114, `gaussSum_one_left` :126, `mul_gaussSum_inv_eq_gaussSum` :166,
  `gaussSum_mul_gaussSum_pow_orderOf_sub_one` :205, `star_gaussSum_eq` :89.
- ⚠️ ZMod-специализаций GaussSum нет: `LegendreSymbol/QuadraticChar/GaussSum.lean` содержит
  только значения характера (`quadraticChar_two` :37, `quadraticChar_neg_two` :56,
  `quadraticChar_odd_prime` :93). Свёртку для `(ZMod p)` собирать вручную из п. 7-8
  (+ `AddChar.zmodChar` и `mulLeft_bijective₀`).

## 9. orderOf (Mathlib/GroupTheory/OrderOfElement.lean)

- ✅ `orderOf_dvd_iff_pow_eq_one {n : ℕ} : orderOf x ∣ n ↔ x ^ n = 1` — OrderOfElement.lean:277
  (моноид; `orderOf_dvd_of_pow_eq_one (h : x ^ n = 1) : orderOf x ∣ n` :273)
- ✅ `orderOf_eq_prime (hg : x ^ p = 1) (hg1 : x ≠ 1) : orderOf x = p` — :539
  (секция `PPrime`: `{x n} {p : ℕ} [hp : Fact p.Prime]`)
- ✅ `orderOf_eq_prime_iff : orderOf x = p ↔ x ^ p = 1 ∧ x ≠ 1` — :534
- ✅ `orderOf_eq_prime_pow (hnot : ¬x ^ p ^ n = 1) (hfin : x ^ p ^ (n + 1) = 1) :
    orderOf x = p ^ (n + 1)` — :543
- ✅ (доп.) `pow_orderOf_eq_one (x : G) : x ^ orderOf x = 1` :202, `orderOf_pos_iff` :243,
  `orderOf_dvd_card : orderOf x ∣ Fintype.card G` :1190, `pow_inj_mod` :624.

## 10. Nat-деление — ДЕКЛАРАЦИИ В CORE, не в Mathlib

Файл: `/Users/constcut/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/src/lean/Init/Data/Nat/Div/Basic.lean`
(доступны в любом файле после импорта Mathlib; в Mathlib только usage).

- ✅ `Nat.div_add_mod (m n : Nat) : n * (m / n) + m % n = m` — core Div/Basic.lean:241
  (используется: `Mathlib/Order/Filter/AtTopBot/Finite.lean:92` и др.)
- ✅ `Nat.mod_add_div (m k : Nat) : m % k + k * (m / k) = m` — core :255
- ✅ `Nat.le_div_iff_mul_le (k0 : 0 < k) : x ≤ y / k ↔ x * k ≤ y` — core :279
- ✅ `Nat.div_lt_iff_lt_mul (Hk : 0 < k) : x / k < y ↔ x < y * k` — core :314
- ✅ `Nat.div_eq_of_lt (h₀ : a < b) : a / b = 0` — core :422
- ✅ `Nat.mod_lt (a b : ℕ) (h : 0 < b) : a % b < b` — ⚠️ точную строку декларации в тексте core
  найти не удалось (подгружается прекомпилированным core/olean; в Mathlib активно используется,
  напр. `Mathlib/Order/Filter/AtTopBot/Finite.lean:93`: `Nat.mod_lt b hn.bot_lt`);
  сигнатура — по использованиям. Статус: ✅ есть / ⚠️ цитата по использованию.

## 11. Int.ediv/emod — ДЕКЛАРАЦИИ В CORE

Файл: `…/lean/Init/Data/Int/DivMod/Bootstrap.lean`.

- ❌ `Int.ediv_add_emod` — **НЕ существует** (проверено: дерево Mathlib + core + batteries).
  Ранее «не найдено» подтверждается.
- ✅ Замена: `Int.mul_ediv_add_emod (a b : Int) : b * (a / b) + a % b = a` — core Bootstrap.lean:117
  (в Mathlib: `Mathlib/LinearAlgebra/Reflection.lean:209`, `Algebra/CharZero/Quotient.lean:43`;
  при нужной форме `a % b + b * (a/b) = a` — домножить/переставить через `mul_comm`).
- ✅ `Int.emod_lt_of_pos (a : Int) {b : Int} (H : 0 < b) : a % b < b` — core Bootstrap.lean:203
  (в Mathlib: `Mathlib/Data/ZMod/Defs.lean:64`, `Tactic/ModCases.lean:45`).
  Ранее «не найдено» — потому что декларация в core Lean, а не в дереве Mathlib.

## 12. Finset.Icc / range

- ✅ `Finset.sum_range_succ (f : ℕ → M) (n : ℕ) :
    (∑ x ∈ range (n + 1), f x) = (∑ x ∈ range n, f x) + f n` — порождается `@[to_additive]`
    из `prod_range_succ (f : ℕ → M) (n : ℕ) : (∏ x ∈ range (n+1), f x) =
    (∏ x ∈ range n, f x) * f n` — `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:536`
    (в исходнике имени `sum_range_succ` нет — оно генерируется; использование в Mathlib:
    `Topology/EMetricSpace/BoundedVariation.lean:140`)
- ✅ `Finset.sum_range_succ_comm` (из `prod_range_succ_comm` :531):
    `(∑ x ∈ range (n + 1), f x) = f n + (∑ x ∈ range n, f x)`
- ✅ `Finset.sum_range_add` (из `prod_range_add` :556):
    `(∑ x ∈ range (n + m), f x) = (∑ x ∈ range n, f x) + ∑ x ∈ range m, f (n + x)`
- ✅ `Finset.Icc_succ_left_eq_Ioc (a b : α) : Icc (succ a) b = Ioc a b` — `[SuccOrder α]
    [NoMaxOrder α]` — `Mathlib/Order/Interval/Finset/SuccPred.lean:97`
  (и `Ico_succ_right_eq_Icc (a b : α) : Ico a (succ b) = Icc a b` :98)
- ❌ `Finset.sum_Icc…`, `sum_Icc_eq_sum_range` — **нет** в дереве (единственные `sum_Icc`-имена —
  интегральные `integrableOn_mul_sum_Icc` в `NumberTheory/AbelSummation.lean:92`). Суммы по
  интервалам собирать рекурсией: `sum_range_succ` + `Icc_succ_left_eq_Ioc`/`Ico_succ_right_eq_Icc`
  (паттерн ClassNumber.lean:85-стиля), либо сводить `Finset.Icc` к `range` вручную.
- ✅ (доп.) `Finset.Icc_top [OrderTop α] : Icc a ⊤ = Ici a` — `Order/Interval/Finset/Basic.lean:516`.

---

## ЧЕГО НЕТ — придётся доказывать вручную

1. **Floor «рационального частного»**: леммы вида `⌊(a : ℚ) / (b : ℚ)⌋ = a / b`
   (`b ∣ a`) и вообще «floor целого рационального» — нет. Сборка вручную:
   `Rat.natCast_div` (Data/Rat/Lemmas.lean:269, нужен `h : b ∣ a`) + `floor_natCast`
   (Algebra/Order/Floor/Ring.lean:169) или `floor_eq_iff` (:141).
   Для случая `a < b` (`0 ≤ (a:ℚ)/(b:ℚ) < 1`) — тоже вручную через `floor_eq_iff`.
2. **Суммы по `Finset.Icc`** (`sum_Icc_eq_sum_range` и пр.) — нет; писать рекурсией по
   `sum_range_succ` (+`Icc_succ_left_eq_Ioc`, `Ico_succ_right_eq_Icc`), либо сводить Icc к range.
3. **`Int.ediv_add_emod`** — нет; использовать `Int.mul_ediv_add_emod` (core Bootstrap.lean:117).
4. **ZMod-специализации GaussSum/quadraticChar-свёртки** для `(ZMod p)` — нет; всё общее есть
   (п. 7-8 + `AddChar.zmodChar` AddCharacter.lean:139, `mulLeft_bijective₀`),
   склейку делать вручную.
5. **`floor_div`/`Int.floor_div`/`Nat.floor_div`** — нет ни в Mathlib, ни в core (есть только
   `Int.sub_floor_div_mul_nonneg`/`_lt` для ℝ в core).
6. **Лемм «card_univ/sum по univ для ZMod»** — нет (получаются из `ZMod.fintype`/`ZMod.card`
   автоматически).
7. `Nat.mod_lt` — существует (core), но точная строка декларации в тексте core не находится
   (прекомпилированный olean); сигнатура подтверждена использованием в Mathlib.
