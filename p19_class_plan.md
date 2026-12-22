# План: classNumber ℚ(√−19) = 1 (Galois-техника Минковского) — witness_p19.lean

Статус волны 5 (read-only по ath/lean; эксперименты — `/Users/constcut/lean_test/probe_galois.lean`).
Цель-финал для `WitnessP19` (namespace уже есть в `ath/lean/witness_p19.lean`):

```lean
theorem witness19_classNumber_one : NumberField.classNumber K19 = 1
```

## 0. Текущее состояние witness_p19.lean (проверено, всё на месте)

res-β4 уже добавил (компилируется — есть `witness_p19.olean`):
`f19_irreducible`, `omega19_isIntegral`, `omega19_int`, `finrank_K19 : Module.finrank ℚ K19 = 2`,
`sigma19`, `conj19_root`, `omega19_mul_conj : omega19 * (1 - omega19) = 5`,
`integral_basis19`, `b19 : Basis (Fin 2) ℤ (𝓞 K19)` (`b19 0 = 1`, `b19 1 = omega19_int`),
`discr_K19 : NumberField.discr K19 = (-19 : ℤ)`.

**Не хватает** (это и есть работа финального агента):
- `nrRealPlaces_zero` / `nrComplexPlaces_one` (образец — `WitnessP7` в witness_p7.lean, там `no_real_embedding`,
  `realEmbedding_empty`, `nrRealPlaces_zero : NumberField.InfinitePlace.nrRealPlaces K7 = 0`,
  `nrComplexPlaces_one : ... = 1`; для K19 копия 1-в-1 с заменой 7 → 19);
- π-неравенства: `nineteen_gt_pi_sq : (19 : ℝ) < ... нет, нужно 19 > π²` и `M < 3`;
- инстанс `IsGalois ℚ K19`;
- применение Galois-версии Минковского.

Ключевая математика: `|discr K19| = 19 > π²`, поэтому прямая теорема
`RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` НЕ применима (нужно `|discr| < π²`-эквивалент:
`√19 < π` ложно). Вместо этого — Galois-версия: `M K19 = (4/π)^1 · (2!/2²) · √19 = (2/π)·√19 ≈ 2.775`,
`⌊M K19⌋₊ = 2` → проверить только `p = 2`. `−19 ≡ 5 (mod 8)` ⇒ 2 инертен ⇒ единственный простой над (2)
имеет `inertiaDeg = 2`, т.е. `⌊M⌋₊ = 2 < 2² = 4` — условие Galois-теоремы выполнено БЕЗ доказательства
главности.

---

## 1. Сигнатуры (все проверены #check'ом в probe_galois.lean — см. п. 7)

### 1.1 Galois-теорема Минковского
`Mathlib/NumberTheory/NumberField/ClassNumber.lean:183`:
```lean
theorem RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    [IsGalois ℚ K] (h : ∀ p ∈ Finset.Icc 1 ⌊(M K)⌋₊, p.Prime →
      ∃ P ∈ primesOver (span {(p : ℤ)}) (𝓞 K),
        ⌊(M K)⌋₊ < p ^ P.inertiaDeg ℤ ∨ Submodule.IsPrincipal P) :
      IsPrincipalIdealRing (𝓞 K)
```
где `M K` — локальная нотация ClassNumber.lean:51-52:
`(4 / π) ^ nrComplexPlaces K * ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|)`
(в сигнатуре раскрыта текстом; `⌊·⌋₊ : ℝ → ℕ`, `p : ℕ`).
Тип поля P: `P : Ideal (𝓞 K)`, инерция: `P.inertiaDeg ℤ` = `Ideal.inertiaDeg P ℤ`
(число: `q.inertiaDeg R`, RingTheory/RamificationInertia/Inertia.lean:44).

Финал:
```lean
lemma ringOfIntegers_PID_galois : IsPrincipalIdealRing (𝓞 K19) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K19) ?_
  intro p hp hpprime
  have hp2 : p ≤ 2 := ... -- p ≤ ⌊M K19⌋₊ (из hp) и ⌊M K19⌋₊ ≤ 2 (из M K19 < 3)
  interval_cases p
  · exact (Nat.not_prime_one hpprime).elim
  · -- p = 2: Kummer-биекция даёт P над (2) с inertiaDeg = 2
    ...
  exact (NumberField.classNumber_eq_one_iff (K := K19)).mpr ringOfIntegers_PID_galois
```

### 1.2 IsGalois
`Mathlib/FieldTheory/Galois/Basic.lean:57`:
```lean
class IsGalois : Prop where
  [to_isSeparable : Algebra.IsSeparable F E]
  [to_normal : Normal F E]
```
Конструктор — `Galois/Basic.lean:534`:
```lean
theorem IsGalois.of_separable_splitting_field [p.IsSplittingField F E] (hp : p.Separable) :
    IsGalois F E
```
`p.IsSplittingField F E` = `Polynomial.IsSplittingField (K := F) (L := E) p`
(FieldTheory/SplittingField/IsSplittingField.lean:47):
```lean
class IsSplittingField (f : K[X]) : Prop where
  splits' : Splits (f.map (algebraMap K L))
  adjoin_rootSet' : Algebra.adjoin K (f.rootSet L : Set L) = ⊤
```
`Normal.of_isSplittingField (p : F[X]) [IsSplittingField F E p] : Normal F E` — Normal/Basic.lean:63.

Сепарабельность: `Irreducible.separable [CharZero F] {f : F[X]} (hf : Irreducible f) : f.Separable`
(FieldTheory/Separable.lean:510).

**План построения `[IsGalois ℚ K19]`** (сложность 3):
1. `f19_separable : f19.Separable := Irreducible.separable f19_irreducible`
2. `instance : f19.IsSplittingField ℚ K19 := ⟨?splits, ?adjoin⟩`
   - `?splits : Splits (f19.map (algebraMap ℚ K19))`:
     ```lean
     have hfac : f19.map (algebraMap ℚ K19)
         = (X - C (omega19 : K19)) * (X - C (1 - omega19)) := by
       -- X²−X+C5: раскрыть f19, ring по коэффициентам через ext + Fin-случаи,
       -- omega19_mul_conj и omega19 + (1 - omega19) = 1
     rw [hfac]
     exact (Splits.X_add_C (-omega19)).mul (Splits.X_add_C (-(1 - omega19)))
     ```
     (X − C a = X + C (−a); `Splits.X_add_C (a) : Splits (X + C a)` — Splits.lean:51; `Splits.mul` — Splits.lean:59.)
   - `?adjoin : Algebra.adjoin ℚ (f19.rootSet K19 : Set K19) = ⊤`:
     - `hωroot : omega19 ∈ f19.rootSet K19` — из `Polynomial.mem_rootSet`
       (`aeval omega19 f19 = 0` — есть `omega19_sq_sub`, и `f19 ≠ 0` — `f19_ne_zero`);
     - `pb19.adjoin`-факт: `Algebra.adjoin ℚ {omega19} = ⊤` — через powerBasis: есть общая
       лемма (в RingTheory/Adjoin): `Algebra.adjoin_singleton_eq_range_aeval` + surj-свойство pb19,
       ЛИБО прямая лемма PowerBasis (`pb.gen`-adjoin = ⊤); риск: точное имя леммы powerBasis-adjoin
       подобрать в probe; fallback — elementwise: ∀ x, x = aeval (bQ-координаты) → x ∈ adjoin.
     - тогда `adjoin_mono` `{omega19} ⊆ rootSet` даёт `⊤ ⊆ adjoin rootSet`, обратное тривиально.
3. `instance : IsGalois ℚ K19 := IsGalois.of_separable_splitting_field (F := ℚ) (E := K19) (p := f19) f19_separable`

Альтернатива (не нужна, если п.2 пройдёт): строить `Normal` руками через `normal_iff`
(для ∀ x minpoly splits — муторно), либо `Normal.of_isSplittingField` отдельно.

### 1.3 Kummer-Dedekind (2 инертен) — `Mathlib/NumberTheory/NumberField/Ideal/KummerDedekind.lean`
θ := `WitnessP19.omega19_int : 𝓞 K19`.

- `RingOfIntegers.exponent (θ : 𝓞 K) : ℕ` — KummerDedekind.lean:65
  (`exponent θ = absNorm (under ℤ (conductor ℤ θ))`).
- `RingOfIntegers.exponent_eq_one_iff : exponent θ = 1 ↔ Algebra.adjoin ℤ {θ} = ⊤` — :69.
- Биекция простых над (p) с моническими неприводимыми факторами minpoly mod p — :169:
```lean
def NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (hp : ¬ p ∣ exponent θ) :
    primesOver (span {(p : ℤ)}) (𝓞 K) ≃ monicFactorsMod θ p
```
- Инерция = степень фактора — :227:
```lean
theorem NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (hp : ¬ p ∣ exponent θ) {Q : (ZMod p)[X]} (hQ : Q ∈ monicFactorsMod θ p) :
    inertiaDeg ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q, hQ⟩ : Ideal (𝓞 K)) ℤ = natDegree Q
```
- `Polynomial.mem_normalizedFactors_iff [DecidableEq R] (hq : q ≠ 0)` —
  Algebra/Polynomial/FieldDivision.lean:709 (для членства Q в `monicFactorsMod`).

**Подготовительные леммы для p = 2** (сложность 2-3):
1. `h_exponent : RingOfIntegers.exponent (WitnessP19.omega19_int : 𝓞 K19) = 1`:
   из `exponent_eq_one_iff`; цель `Algebra.adjoin ℤ {omega19_int} = ⊤` —
   из `integral_basis19_internal` (каждый `x = int_elem a + int_elem b * omega19_int`)
   + `int_elem k = (k : 𝓞 K19)` + `(a : 𝓞) ∈ adjoin` (через `aeval`/`Algebra.adjoin_singleton_eq_range_aeval`,
   RingTheory/Adjoin/Polynomial/Basic.lean:52). Т.е. `𝓞 = ℤ[ω]` — это уже доказано res-β4!
2. `hmin : minpoly ℤ (omega19_int : 𝓞 K19) = X ^ 2 - X + (5 : ℤ[X])`:
   - `pZ : ℤ[X] := X^2 - X + 5`; `aeval ℤ omega19_int pZ = 0` (из `omega19_isIntegral` + инъективность
     включения `𝓞 → K19`);
   - `minpoly.dvd` (minpoly.dvd: aeval = 0 → minpoly ∣ pZ), `minpoly.monic` → m монический делитель pZ;
   - deg m = 2 (исключить 0/1: minpoly.irreducible (IsIntegral) ⟹ deg ≥ 1; deg = 1 ⟹ m = X−c, c:ℤ,
     pZ(c) = 0 — невозможно: `c² − c + 5 > 0` для всех c:ℤ, exact_mod_cast + nlinarith);
   - m ∣ pZ, оба монические, deg 2 ⟹ m = pZ (leadingCoeff-аргумент).
   - (риск-оценка: minpoly над ℤ vs над ℚ — работает по той же схеме, что minpoly ℚ = f19 в witness;
     резерв: minpoly.eq_of_irreducible_of_monic над ℤ с Irreducible pZ: f19_irreducible переносится
     с ℚ на ℤ примитивностью — сложнее, не предпочтительно.)
3. `hQmem : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∈ monicFactorsMod (omega19_int : 𝓞 K19) 2`:
   - `q2 : (ZMod 2)[X] := X^2 + X + 1`; проверить: `q2 = pZ.map (Int.castRingHom (ZMod 2))` (norm_num),
     где pZ = minpoly ℤ θ;
   - `Irreducible q2`: `Polynomial.irreducible_of_degree_le_three_of_not_isRoot`
     (как f19_irreducible): `fin_cases x <;> norm_num` — нет корней в ZMod 2;
   - `q2.Monic`, `q2 ≠ 0`, и членство через `Polynomial.mem_normalizedFactors_iff`
     (+ делимость: q2 ∣ map pZ — тривиально, равны; normalizedFactors: irreducible+monic ⟹ входит).
4. `hp2 : ¬ (2 : ℕ) ∣ RingOfIntegers.exponent θ` — `rw [h_exponent]; norm_num`.

**Применение для p = 2** (в `hgal`):
```lean
let P : primesOver (span {(2 : ℤ)}) (𝓞 K19) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp2).symm ⟨q2, hQmem⟩
refine ⟨(P : Ideal (𝓞 K19)), P.2, Or.inl ?_⟩   -- P.1 ∈ primesOver; (P : Ideal) = P.1
left
have hf : (P : Ideal (𝓞 K19)).inertiaDeg ℤ = 2 := by
  -- inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp2 hQmem, natDegree q2 = 2
have : ⌊(M K19 : ℝ)⌋₊ < 2 ^ 2 := ...   -- из 2 ≤ ⌊M K19⌋₊: M K19 > 2
-- (⌊M⌋₊ = 2; 2 < 4)
simpa [hf] using this
```
(Точные формы: `P.2 : P.1 ∈ primesOver ...`, нужен аккуратный cast `(P : Ideal (𝓞 K19))` — см. сигнатуру
`inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'`: cast из подтипа в Ideal.)

**ВАЖНО**: главность P НЕ нужна — ветка `⌊M⌋₊ < p ^ inertiaDeg` уже работает (2 < 2²).
Простота (2) и LiesOver тоже не нужны — их даёт Kummer-биекция.

### 1.4 M K19 и ⌊M K19⌋₊ (сложность 2, образец — witness_p7.lean ШАГ 3)
Копия из WitnessP7 (замена 7 → 19, детали ниже):
- `no_real_embedding (φ : K19 →+* ℂ) (hφ : IsReal φ) : False` — через `two_omega19_sub_one_sq :
  (2*omega19 - 1)^2 = -19` (в witness_p19 уже есть!) + `ringHom_intCast` + `sq_nonneg`;
- `instance realEmbedding_empty : IsEmpty {φ : K19 →+* ℂ // IsReal φ}`;
- `nrRealPlaces_zero : NumberField.InfinitePlace.nrRealPlaces K19 = 0`:
  `rw [← NumberField.InfinitePlace.card_real_embeddings (K := K19)]; rw [Fintype.card_eq_zero_iff]`;
- `nrComplexPlaces_one : NumberField.InfinitePlace.nrComplexPlaces K19 = 1`:
  `have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K19; rw [nrRealPlaces_zero, finrank_K19] at h; omega`;
- `M K19 = (2/π)·√19` после подстановок (rw [nrComplexPlaces_one, finrank_K19, discr_K19]; norm_num [Nat.factorial]; ring_nf);
- `M_gt_two : (2 : ℝ) < M K19` (после rw-форм): эквивалентно `2 < (2/π)·√19 ⟸ π² < 19`:
  `have hpi : Real.pi ^ 2 < 19 := by nlinarith [Real.pi_lt_four]` (π² < 16 < 19);
- `M_lt_three : M K19 < 3`: `(2/π)·√19 < 3 ⟸ 4·19 < 9·π²`: `nlinarith [Real.pi_gt_three]` (9π² > 81 > 76);
- floor: `(2 : ℕ) ≤ ⌊M K19⌋₊` — `Nat.le_floor_iff`-типа (см. Algebra/Order/Floor/Semiring.lean:41:
  `le_floor_iff (ha : 0 ≤ a) : (n : ℝ) ≤ a ↔ n ≤ ⌊a⌋₊` — точное имя проверить #check'ом);
  `⌊M K19⌋₊ ≤ 2` — `Nat.floor_lt (ha : 0 ≤ a) : ⌊a⌋₊ < n ↔ a < n` (Floor/Semiring.lean:41-42) с n=3, затем omega.
- в `hgal`: из `p ∈ Finset.Icc 1 ⌊M K19⌋₊` и `⌊M K19⌋₊ ≤ 2` ⟹ `p ≤ 2`; `interval_cases p`.

**Числа**: n = 2, r2 = 1 (nrComplexPlaces = 1 — поле мнимое квадратичное), discr = −19:
`M K19 = (4/π)·(2!/2²)·√19 = (2/π)·√19 ≈ 2.775 ∈ (2, 3)` ⟹ `⌊M K19⌋₊ = 2`. Простые ≤ 2: только 2.

### 1.5 Связка «IsPrincipalIdealRing → classNumber = 1»
```lean
theorem witness19_classNumber_one : NumberField.classNumber K19 = 1 := by
  exact (NumberField.classNumber_eq_one_iff (K := K19)).mpr ringOfIntegers_PID_galois
```
`NumberField.classNumber_eq_one_iff : classNumber K = 1 ↔ IsPrincipalIdealRing (𝓞 K)`
(ClassNumber.lean:74).

---

## 2. Пошаговый план для witness_p19.lean (сложность 1–5)

| # | Шаг | Ключевые леммы/имена | Сложн. | Риски |
|---|-----|----------------------|--------|-------|
| 1 | `f19_separable`, `f19.IsSplittingField ℚ K19` (splits + adjoin), `instance : IsGalois ℚ K19` | `Irreducible.separable`, `Splits.X_add_C`/`.mul`, `mem_rootSet`, `Algebra.adjoin_singleton_eq_range_aeval`, `IsGalois.of_separable_splitting_field`, `Normal.of_isSplittingField` | 3 | adjoin_rootSet'=⊤: точная лемма powerBasis-adjoin; hfac-равенство (ext по коэффициентам: 3 случая) |
| 2 | `minpoly ℤ omega19_int = X²−X+5` | `minpoly.dvd`, `minpoly.monic`, `minpoly.irreducible`, nlinarith (нет целых корней) | 3 | deg-аргументы; aeval-перенос 𝓞↔K19 |
| 3 | `exponent omega19_int = 1` (𝓞 = ℤ[ω]) | `RingOfIntegers.exponent_eq_one_iff` + `integral_basis19_internal` | 2 | adjoin ℤ {θ} = ⊤ из integral_basis19 |
| 4 | `q2 = X²+X+1 : (ZMod 2)[X]` irreducible/monic/∈ monicFactorsMod; `hp2 : ¬ 2 ∣ exponent` | `Polynomial.irreducible_of_degree_le_three_of_not_isRoot`, `Polynomial.mem_normalizedFactors_iff`, `hmin`, norm_num | 3 | normalizedFactors-членство (форма леммы), map pZ = q2 |
| 5 | `nrRealPlaces_zero`/`nrComplexPlaces_one` (копия p7), π-оценки `19 > π²`, `4·19 < 9π²` | `two_omega19_sub_one_sq` (есть!), `Real.pi_lt_four`, `Real.pi_gt_three`, `nlinarith` | 2 | — |
| 6 | `M K19`-форма, floor-границы: `2 ≤ ⌊M K19⌋₊`, `⌊M K19⌋₊ ≤ 2` | `Nat.le_floor_iff`, `Nat.floor_lt`, rw [nrComplexPlaces_one, finrank_K19, discr_K19] | 2 | имена floor-лемм (уточнить #check) |
| 7 | `hgal : ∀ p ∈ Icc 1 ⌊M K19⌋₊, p.Prime → ∃ P ∈ primesOver (span{(p:ℤ)}) (𝓞 K19), ...`; p=1 → False, p=2 → Kummer-P с inertiaDeg 2 | `interval_cases`, `Nat.not_prime_one`, `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod`, `inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'` | 4 | cast подтипа primesOver → Ideal; точная форма дизъюнкта |
| 8 | `ringOfIntegers_PID_galois`, `witness19_classNumber_one` | `RingOfIntegers.isPrincipalIdealRing_of_...of_mem_Icc` | 1 | — |

Импорты добавить в witness_p19.lean:
```lean
import Mathlib.FieldTheory.Galois.Basic          -- IsGalois, of_separable_splitting_field
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.FieldTheory.Normal.Basic           -- Normal.of_isSplittingField
import Mathlib.FieldTheory.Separable              -- Irreducible.separable
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Adjoin.Polynomial.Basic -- adjoin_singleton_eq_range_aeval
import Mathlib.Algebra.Order.Floor.Semiring       -- ⌊·⌋₊, Nat.floor леммы
import Mathlib.Analysis.Real.Pi.Bounds            -- pi_gt_three / pi_lt_four (может тянуться Irrational)
```
(ClassNumber.lean уже импортирован и тянет `RamificationInertia.Galois`; `RingTheory.Ideal.Over`,
`SplittingField.IsSplittingField` и `Splits`-файлы приходят транзитивно — проверить в probe.)

---

## 3. Резервные пути (если что-то не соберётся)

**(A) Норменное доказательство простоты (2) вместо Kummer** (если Kummer-биекция окажется
неудобной в применении): показать, что `(2 : 𝓞 K19)`-идеал P₀ = `span {(2 : 𝓞 K19)}` прост:
- для x = a + bω ∈ 𝓞: `N(x) = a² + ab + 5b²` (через sigma19: N(x) = x·σ(x)), и `2 | N(x) ⟺ a,b чётны`
  (mod 2: N ≡ a²+ab+b², ненулевые пары (1,0),(0,1),(1,1) дают 1);
- `x·y ∈ (2)`, x ∉ (2), y ∉ (2): N(x), N(y) нечётны (лемма выше), `N(xy) = N(x)·N(y)` (норма мультипликативна)
  → N(xy) нечётна → xy ∉ (2) — противоречие; ⟹ (2) IsPrime.
- `IsPrincipal (span {(2:𝓞)})` — тривиально `⟨2, rfl⟩`; LiesOver — из `mem_of_liesOver`/comap (2)ℤ = (2)𝓞 ∩ ℤ.
- Тогда в Galois-теореме для p=2 предъявляем P₀ с веткой `Submodule.IsPrincipal P₀`.
Оценка: сложность 3–4, чистая элементная работа, но не требует minpoly ℤ и normalizedFactors.

**(B) Без Kummer и норм — «степень вычетов ≥ 2» через конечность 𝓞/(2)**: хуже (изоморфизм 𝓞/(2) ≅ F4
собирать вручную) — не рекомендуется.

**(C) Если `IsSplittingField`-инстанс не соберётся**: альтернатива для `[IsGalois ℚ K19]` —
`IsGalois.of_card_aut_eq_finrank` (Galois/Basic.lean:490): показать |Gal(K19/ℚ)| = 2: автоморфизмы
K19: id и sigma19 (sigma19 : K19 →+* K19 — биективен: sigma19∘sigma19 = id на генераторах, проверить);
finrank = 2 (finrank_K19). Сложность 3–4.

---

## 4. Главные риски

1. **`Algebra.adjoin ℤ {omega19_int} = ⊤`** (шаг 3) и **`Algebra.adjoin ℚ (rootSet f19) = ⊤`** (шаг 1):
   обе сводятся к уже доказанному integral_basis19/порождённости AdjoinRoot, но точные леммы
   (`adjoin_singleton_eq_range_aeval`, powerBasis-adjoin) требуют подбора; fallback — elementwise
   доказательства через `bQ`/`b19` координаты.
2. **`minpoly ℤ θ = X²−X+5`**: основная возня — deg-исключения и монические делители;
   риск низкий, но шаг «нет целых корней у c²−c+5» требует exact_mod_cast + nlinarith.
3. **Kummer-применение**: типы `(P : Ideal (𝓞 K))` (cast из подтипа), членство
   `X²+X+1 ∈ normalizedFactors` — форма `Polynomial.mem_normalizedFactors_iff` сложная
   (см. FieldDivision.lean:709), возможна ручная настройка; fallback — путь (A).
4. **floor-границы** `2 ≤ ⌊M K19⌋₊ ≤ 2`: нужен точный вид `Nat.le_floor_iff`/`Nat.floor_lt`
   (положительность M: `0 < M` — из явной формы (2/π)√19: positivity).
5. **K19-тип**: `K19 = AdjoinRoot f19` уже Field + NumberField? (в witness работают `𝓞 K19`,
   `NumberField.discr`, `Module.finrank ℚ K19` — NumberField K19-инстанс приходит из
   `AdjoinRoot` + [Fact (Irreducible)]; в probe проверить `NumberField.classNumber K19` типизируемость).
6. **Не трогать** код другого агента (res-β4/иные): все правки — только добавление в конец
   `namespace WitnessP19` в witness_p19.lean финальным агентом; я (res-δ3) изменений в ath/lean не вносил.

---

## 5. Итог математической цепочки

1. `[IsGalois ℚ K19]`: K19 — поле разложения сепарабельного f19 (оба корня ω, 1−ω ∈ K19 — уже
   доказано: `conj19_root`, `sigma19`).
2. `M K19 = (2/π)·√19 ∈ (2, 3)` (nrRealPlaces = 0, nrComplexPlaces = 1, discr = −19) ⟹ `⌊M K19⌋₊ = 2`.
3. Для p = 2: Kummer-Dedekind (𝓞 = ℤ[ω19], exponent = 1): minpoly ℤ ω19 = X²−X+5; mod 2 = X²+X+1 —
   неприводим степени 2 ⟹ единственный простой P над (2), `inertiaDeg P = 2` ⟹ `⌊M K19⌋₊ = 2 < 2²`.
4. Galois-теорема Минковского ⟹ `IsPrincipalIdealRing (𝓞 K19)` ⟹ `classNumber K19 = 1`.
