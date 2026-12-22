# PR_PLAN.md — план вклада в mathlib4 (res-θ4, волна 7)

> Автор: субагент res-θ4 (волна 7). Дата составления: **08.09.2026**.
> Проверка upstream PR на GitHub API: **2026-09-07T22:43Z (= 08.09.2026 01:43 MSK)**.
> Предмет: что из нашей формализации (ath/lean) можно оформить как PR в
> leanprover-community/mathlib4 и в каком порядке.
> Источники: `formalization_novelty.md` (выводы о новизне, волна 5),
> `witness_p7.lean` / `witness_p19.lean` / `witness_p23.lean` (integral_basis-паттерн),
> `x_alt_hminus.lean` (a1-блок: суммы Дирихле/Лежандр), `x_13z_int.lean` (a2-блок:
> мост sgn↔legendreSym), `digits_rests.lean` (dr-леммы), `IMPORT_OPT.md` (минимальные
> импорты). Снапшот mathlib: `@5aedf732` (2026-09-06), `/Users/constcut/lean_test/.lake/packages/mathlib`.

---

## 0. Статус upstream-квадратичных PR (сверка 08.09.2026, api.github.com)

| PR | Автор | Создан | Обновлён | state | merged | Зависимости | Суть |
|---|---|---|---|---|---|---|---|
| **#36347** | FrankieeW | 08.03.2026 | 01.05.2026 | **open** | нет | — | `Qsqrtd d := QuadraticAlgebra ℚ d 0`, IsQuadraticField, trace/norm (серия QuadraticNumberFields) |
| **#36387** | FrankieeW | 09.03.2026 | — | **open** | нет | #36347 | параметр-уникальность ℚ(√d), rescaling |
| **#43490** | xroblot | 06.09.2026 | 06.09.2026 | **open** | нет | #43088, #42554, #42297 (все open) | квадратичные поля как `IsQuadraticExtension ℚ K`; discr фундаментален; **`𝓞 K ≃ QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)`**; K ≃ ℚ(√discr); Stickelberger |
| **#43491** | xroblot | 06.09.2026 | — | **open** | нет | #43490 | discr конкретных ℚ(√d): 4d / d по d mod 4 |
| **#43493** | xroblot | 06.09.2026 | — | **open** | нет | #43490 | комплексные вложения квадратичных полей |

**Вывод:** по состоянию на дату проверки ни один из PR **не влит** (все state=open,
merged=False), в наш снапшот `5aedf732` они не входили (grep `QuadraticAlgebra`/`Qsqrtd` = 0).
Значит: (1) дублирования сегодня нет; (2) наш PR-1 обязан **считаться с обоими семействами
API** (`QuadraticAlgebra`-каркас xroblot + `Qsqrtd` WangFrankie) и перед открытием PR-1 нужно
перепроверить статус #43490/#36347 и (если влиты) переписать формулировки поверх их API
(см. §1.4). Маленькие PR-2/PR-3 от квадратичного upstream **не зависят** и могут идти вперёд.

---

## 1. Кандидаты

### PR-1 (крупный, позже всех): «Ring of integers of ℚ[X]/(X²−X+c) is ℤ[ω]»
**Оценка ревью: высокая сложность** (~400–600 строк общего кода + согласование API).

**Файлы-источники:** `witness_p7.lean` (эталон, 775 строк), `witness_p19.lean`,
`witness_p23.lean` — три почти-дословные копии одного паттерна с захардкоженными p:
p = 4c−1, f_c = X²−X+c (c = 2, 5, 6), ω = корень f_c, δ := 2ω−1, **δ² = 1−4c = −p**.
Задача PR: один файл с параметром c (плюс опциональные instance-вычисления для p = 7/19/23).

**Что нужно ОБОБЩИТЬ с p=7 на символьное c** (нумерованный список шагов, ссылки на
witness_p7.lean):

1. **Полином и неприводимость.** `f7 : ℚ[X] := X^2 - X + 2` → `f c := X^2 - X + C (c : ℚ)`
   (или ℤ-полином для IsIntegral). Неприводимость f7 (строки 26–57) доказана через отсутствие
   рациональных корней: `f_c(x) = 0` ⇔ `(2x−1)^2 = 1−4c`. Для символьного c нужна гипотеза
   `hD : ¬ ∃ q : ℚ, q ^ 2 = 1 - 4 * (c : ℚ)` (или `¬ IsSquare (1 - 4 * (c : ℚ))` в ℚ);
   доказательство `f_c_eval_ne_zero` — `nlinarith [sq_nonneg …]` c подстановкой дискриминанта
   вместо числового `norm_num`. Инструменты mathlib уже есть: `irreducible_of_degree_le_three_of_not_isRoot`.
2. **Целость ω** (`omega_isIntegral`, 69–88): монический `X^2 - X + (c : ℤ[X])` + aeval = 0.
   Логика не зависит от p; «тяжёлое место» — boilerplate для `natDegree X^2 - X + C c = 2`
   (ручные манипуляции `natDegree_add_eq_left_of_natDegree_lt`); при PR переписать через
   `Polynomial.natDegree_X_pow_add_C` / `monic`-аргументы, чтобы не тащить числовые разборы.
3. **Соотношение ω² = ω − c** (omega_sq, 116) — символьное, `ring`-свободно.
4. **Сопряжение σ** (строки 144–250): σ : K →+* K, ω ↦ 1−ω. Ключевая общая лемма —
   второй корень f_c: `(1 - omega)` тоже корень (сумма корней = 1 из `nextCoeff = −1`);
   σ² = id, σ∘algebraMap = id, σ-линейность над координатами — всё символьное.
   Нужна общая лемма `conj_root` для f_c (p7: 123–127).
5. **`two_omega_sub_one_sq` : (2ω−1)² = 1−4c** (129–134) — символьная (ω² = ω−c, ring);
   в p7/19/23 это захардкожено как −7/−19/−23. Это **ядро** всей конструкции: им же
   доказывается отсутствие вещественных вложений (no_real_embedding, 712–721: δ² = D < 0 при
   c ≥ 1) и координатные тождества ниже.
6. **Trace-формулы** (136–225): tr(1) = 2, tr(ω) = 1 (через σ: tr(x) = x + σx — либо через
   minpoly/nextCoeff), tr(ω²) = 1−2c, tr(u + vω) = 2u + v. Для mathlib предпочтительнее сразу
   опереться на `AdjoinRoot.powerBasis`/trace API, а не на ручную матрицу; символьная версия
   матрицы trace — `[[2, 1], [1, 1−2c]]`, det = 1−4c.
7. **Спуски целости** (290–337): `rat_integer_of_isIntegral`, `isIntegral_rat_of_alg`,
   `int_of_isIntegral_rat`, `isIntegral_int_rat`, `int_elem` — **уже полностью общие**
   (p нигде не используется), переносятся почти без изменений (K параметризован).
8. **v ∈ ℤ — ключевой арифметический шаг** (341–450). Структура для символьного D := 1−4c:
   * `coord_sq_seven`/`coord_mul_delta` (376–402): `(vδ)² = D·v²`, `(vδ)·δ = D·v` — замена
     `-7` на D, символьное.
   * y := x − σx = vδ ∈ 𝓞 (т.к. x, σx ∈ 𝓞; σ сохраняет целость) ⟹ по спуску
     `D·v² ∈ ℤ`, `D·v ∈ ℤ`.
   * **`int_of_mul_sq_int`** (341–373) — единственное по-настоящему p-специфичное место:
     «m·v ∈ ℤ и m·v² ∈ ℤ ⟹ v ∈ ℤ». В p7 доказано для m = 7 через `Nat.Prime 7` +
     `Int.Prime.dvd_natAbs_of_coe_dvd_sq` (лемма в mathlib уже есть). Обобщение: для
     `m = |D|` с гипотезой `Squarefree m` (или прямо `hD : Squarefree (natAbs D)`):
     из m | a² и squarefree следует m | a (Euclid по простым; проверить наличие
     `Squarefree.dvd_of_dvd_pow`/`sq_dvd_iff`-варианта в mathlib на момент PR). Это —
     **единственная новая содержательная лемма общего вида** во всём PR-1; её место — в
     файле PR-1 или `Mathlib/Data/Int/Squarefree`-стиль (свериться, куда положить).
   * u ∈ ℤ (452–468) — общий спуск (𝓞 ∩ ℚ = ℤ).
9. **integral_basis** (471–478): `∀ x ∈ 𝓞, ∃ a b : ℤ, x = a + bω` — собирается из шагов 7–8,
   символьное. Итоговая формулировка для mathlib: `(1, ω)` — **ℤ-базис 𝓞 K**, т.е.
   `Module.Basis (Fin 2) ℤ (𝓞 K)` (b7, 641–647) или эквивалент `PowerBasis ℤ (𝓞 K)` с
   образующей `⟨ω, omega_isIntegral⟩`; линейная независимость/span (536–638) переносится
   общим образом (в p7 ручная, при PR — через `AdjoinRoot.powerBasis` + `Basis.mk`).
10. **Discriminant** (654–700): `Algebra.discr ℚ (1,ω) = 1−4c` через матрицу trace
    (`discr_localizationLocalization` уже в mathlib) ⟹ `NumberField.discr K = 1−4c` ⟹
    `|discr K| = 4c−1`. Символьное после шага 6.
11. **НЕ обобщается символьным c**: граница Минковского + PID + classNumber = 1 — это
    числовые неравенства |discr| < (граница)², работающие только для малых p. p7 использует
    `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` (7 < π²), p19/p23 (строки 1014–1043
    witness_p19) — тяжёлую Galois/Kummer–Dedekind-ветку
    `isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc` +
    `primesOverSpanEquivMonicFactorsMod` (minpoly mod 2, exponent, inertiaDeg) — там
    переиспользуются **уже существующие общие теоремы mathlib**, а p-специфична только
    подстановка. classNumber-часть оформляется отдельными экземплярами (см. PR-1b) и не входит
    в общий символьный файл.

**Как оформить поверх API #43490 (после мерджа; сейчас — план на rebase):**
- #43490 даёт для любого квадратичного поля K (IsQuadraticExtension ℚ K) абстрактный
  изоморфизм `𝓞 K ≃ QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)`; #43491 — значения discr
  для ℚ(√d). Наш вклад поверх этого — **явная модель**: для K = ℚ(√−p), p ≡ 3 (mod 4),
  p = 4c−1: discr K = −p = 1−4c ≡ 1 (mod 4) (Stickelberger-случай), значит по конвенции
  QuadraticAlgebra (сверить в #43088/#42297: ω² = d·ω + e при (2ω−d)² = d²+4e) параметры
  должны быть `d = 1, e = −c` (1² + 4·(−c) = 1−4c = D). Наш результат = **explicit basis/
  PowerBasis для 𝓞** в этой модели: `(1, ω)`, ω = (1+√D)/2, плюс таблица trace/norm/discr —
  естественное дополнение к #43490–#43493, а не дубль.
- До мерджа #43490 (текущий статус: open, заблокирован #43088/#42554/#42297) имеет смысл
  **сначала** выложить PR-1 в «самодостаточной» форме (A) — через `AdjoinRoot f_c` без
  квадратичного API — и держать второй коммит (B) с rebase на QuadraticAlgebra в черновике.
  Минус формы (A): в mathlib уже идёт движение к QuadraticAlgebra-стандарту, ревьюер может
  попросить сразу (B). Плюс (A): не блокируется чужими PR.
- Если влит #36347 (Qsqrtd = QuadraticAlgebra ℚ d 0) — согласовать модель ℚ(√−p):
  для d = −p ≡ 1 (mod 4) базис Qsqrtd не совпадает с нашим ω (у Qsqrtd — целый √d-базис);
  наша пара (1, (1+√D)/2) относится к «полуцелому» случаю d ≡ 1 (mod 4) — это ровно тот
  случай, где нужен QuadraticAlgebra ℤ с параметрами (d=1, e=−c), т.е. наш результат
  дополнит #36347-модель, а не продублирует.

**Риски PR-1:**
1. Конфликт/дублирование с #43490+#36347 (главный риск) — см. §0; обязательна сверка перед
   открытием и, вероятно, коммент в Zulip-треде «quadratic number fields».
2. Объём boilerplate (natDegree/coeff/norm_num-разборы) — ревьюеры попросят переписать на
   powerBasis/coeff-API; заложить это сразу в PR-версию.
3. `int_of_mul_sq_int`-обобщение зависит от Squarefree-API (проверить наличие
   `Squarefree.dvd_of_dvd_pow`-лемм в актуальном mathlib).
4. Символьные trace/discr на `AdjoinRoot` могут конфликтовать с trace-API #42297
   («trace, norm and discriminant as Algebra invariants») — сверить имена.

### PR-1b (опционально, малый): instance-вычисления classNumber = 1 для ℚ(√−p), p = 7, 19, 23
**Файлы-источники:** хвосты witness_p7.lean (753–773), witness_p19.lean (1014–1047),
witness_p23.lean. Отдельные теоремы вида `NumberField.classNumber Kₚ = 1` для конкретных p.
Прецедент в mathlib есть: `Cyclotomic/PID.lean` `three_pid`/`five_pid` (docstring «The result
holds for p ≤ 19…»); `NumberField/ClassNumber.lean:218` `classNumber ℚ = 1`. Внешний прецедент
— Banwait arXiv:2604.09808 (ℚ(√−7), вне mathlib). **Рекомендация:** не отдельным PR раньше
PR-1; оформлять после PR-1 как документированные «concrete quadratic fields»-примеры
(с docstring, объясняющим метод: явный базис + Минковский/Kummer–Dedekind), иначе ревью
отклонит как «instance spam» без общего контекста. Для p = 19/23 новизна максимальна
(в mathlib таких вычислений нет вообще); риск ревью — «зачем именно эти p» — отвечать:
серия из статьи по цифрам 1/p (Girstmair), связь с h₋(p) остаётся в нашем проекте.

### PR-2 (маленький, ПЕРВЫЙ): «Legendre symbol on powers of a primitive root: ZMod→ℤ bridge»
**Оценка ревью: низкая–средняя**, ~60–120 строк, зависимости лёгкие.

**Файлы-источники:** `x_13z_int.lean` (леммы a2_*), `x_alt_hminus.lean` (42–58).
**Цель:** перенести равенство «(−1)^i = (r_i/p)» из ZMod p (где его доказывает критерий
Эйлера) в **равенство в ℤ** — это ровно a2_z13_int (x_13z_int.lean:219–232) и его
каноническая форма a2_form (:250–256).

**Что нового предлагается в mathlib (после вычёркивания дублей):**
1. **Мост {−1,1} ⊂ ℤ → ZMod p** (`a2_eq_of_zmod_eq`, 91–100): для p > 2 каст инъективен на
   {±1}; формулировка: `a = 1 ∨ a = −1`, `b = 1 ∨ b = −1`, `(a : ZMod p) = (b : ZMod p)`,
   `2 < p` ⟹ `a = b`. В mathlib **нет** (проверено: Data/ZMod/Basic.lean имеет только
   `neg_one_ne_one` :957; готовых лемм инъективности на {±1} нет). Это единственная
   по-настоящему новая общая лемма PR-2; кандидат в `Mathlib/Data/ZMod/Basic.lean` или в
   файл PR-2.
2. **b^((p−1)/2) = −1 для элемента порядка p−1** (`a2_pow_half_eq_neg_one`, 72–110 + 138–160):
   для простого p ≡ 3 (mod 4) и `orderOf b = p−1`. Содержательно: единственный элемент
   порядка 2 в подгруппе ⟨b⟩ — это −1. В mathlib сформулировано через другие API
   (IsPrimitiveRoot/PrimitiveRoot — см. NumberTheory/Cyclotomic/PrimitiveRoots.lean;
   `neg_one_pow_div_two_of_three_mod_four` в LegendreSymbol/ZModChar.lean:112 уже есть);
   предлагаемая формулировка на `orderOf` — компактна и без тяжёлых импортов; ревьюер может
   попросить переписать через `IsPrimitiveRoot` — учесть.
3. **13z в ℤ** (главный результат PR): для p ≡ 3 (mod 4), `orderOf b = p−1`, r : ℤ с
   `(r : ZMod p) = b^i`:
   `(-1 : ℤ) ^ i = legendreSym p r`.
   Доказательство — композиция: критерий Эйлера (`quadraticChar_eq_pow_of_char_ne_two'`,
   существует) в ZMod-форме + лемма 1. Инт-версия с каноническим остатком
   `((b^i : ZMod p).val : ℤ)` — готова к использованию в суммах по ℤ.
4. Возможно, попутно: `legendreSym p (-a) = -legendreSym p a` при p ≡ 3 (mod 4)
   (x_alt_hminus 48–52; собирается из существующих `at_neg_one` + `χ₄_nat_three_mod_four`,
   т.е. почти дубль — включать только если удобно как compound-лемма с условием p % 4 = 3).
   Чистые дубли **не включать**: `a2_sgn_*`-знаковые леммы заменяются на существующие
   `neg_one_pow_eq_or` (GaussEisensteinLemmas.lean:102), `neg_one_pow_eq_pow_mod_two`,
   `(-1)^(2m) = 1` и т.п.

**Целевой файл mathlib:** новый `Mathlib/NumberTheory/LegendreSymbol/PrimitiveRoot.lean`
(импорты: `Data.ZMod.Basic`, `LegendreSymbol.Basic`, `GroupTheory.OrderOfElement` — по опыту
IMPORT_OPT.md этого достаточно) либо расширение `LegendreSymbol/ZModChar.lean`.
**Стиль:** английские docstring с формулировкой теоремы; имена по mathlib-конвенции,
например `legendreSym_pow_eq_neg_one_pow` / `eq_of_zmod_eq` (уточнить у мейнтейнеров через
bors-ревью). Порядок доказательства и имена лемм — из x_13z_int.lean.

### PR-3 (средний, ВТОРОЙ): «p | Σ_{a<p} (a/p)·a for primes p ≥ 5» (Dirichlet-сумма)
**Оценка ревью: средняя**, ~80–150 строк.

**Файлы-источники:** `x_alt_hminus.lean` (147–306: a1_sum_range_zmod, a1_char_sum_mul_zero,
a1_sum_char_zero, a1_dirichletSum_zmod_zero, a1_divisibility, a1_hminus_int).

**Содержание (чисто character-sum, без теории полей — class number НЕ упоминается):**
1. Реиндексация `∑ a ∈ range p` ↔ `∑ x : ZMod p` (`a1_sum_range_zmod`, 149–164) — в mathlib
   готовой Finset-формы нет (проверено); предложить общую лемму вида
   `Finset.sum_zmod (G : ZMod p → M) : (∑ a in Finset.range p, G a) = ∑ x : ZMod p, G x`
   (или через существующую биекцию val; проверить `Fintype.sum_equiv`-формулировку).
2. **Основная лемма** (a1_char_sum_mul_zero, 167–238): для простого p ≥ 5
   `(∑ x : ZMod p, (quadraticChar (ZMod p) x : ZMod p) * x) = 0`.
   Доказательство — «трюк x ↦ 4x»: χ(4) = χ(2)² = 1, умножение на 4 — биекция при p ≠ 2,
   (4−1) ≠ 0 при p ≥ 5. Содержательно: «сумма Дирихле (числитель h(−p)) ≡ 0 (mod p)»;
   в mathlib character-sum аналогов нет (в MulChar-библиотеке есть только ортогональность
   `MulChar.sum_eq_zero_of_ne_one` — она используется для вспомогательной суммы χ, 242–260).
3. **Дивизимость в ℤ** (`a1_dirichletSum_zmod_zero` + `a1_divisibility`, 263–292):
   `((∑ a in Finset.range p, legendreSym p (a : ℤ) * (a : ℤ)) : ZMod p) = 0` и
   `(p : ℤ) ∣ ∑ a in Finset.range p, legendreSym p (a : ℤ) * (a : ℤ)`
   (через `ZMod.intCast_zmod_eq_zero_iff_dvd`). Финальная теорема PR.
4. (Опционально) точность целого частного: `∃ h : ℤ, dirichletSum = -(p : ℤ) * h`
   (a1_hminus_int, 295–305) — формулируется без class number; и ортогональность
   `∑ a in range p, legendreSym p (a : ℤ) = 0` для p ≠ 2 (242–260).

**Целевой файл mathlib:** новый `Mathlib/NumberTheory/LegendreSymbol/CharSum.lean`
(или `…/DirichletSum.lean` — сверить с конвенцией имён; в каталоге NumberTheory уже есть
`GaussSum.lean`, `JacobiSum/`, `MulChar/` — файл ляжет рядом как первый «взвешенный»
character-sum результат). Импорты по IMPORT_OPT.md: `LegendreSymbol.Basic`,
`Tactic.NormNum.Prime` (не нужен, p символьный), `Data.ZMod.Basic`,
`Algebra.BigOperators.*`, `NumberTheory.MulChar` (ортогональность).
**Риски:** (а) ревьюер предложит обобщение на произвольный MulChar c χ(4) = 1 (реальные
характеры порядка ≤ 2) — заложить формулировку на `quadraticChar` + заметку про обобщение;
(б) p ≥ 5 нужно явно (p = 3 контрпример: сумма = −1 mod 3) — docstring обязан объяснить,
почему 5 (трюк требует 3 ≠ 0, т.е. p ≠ 3, и 2 ≠ 0, т.е. p ≠ 2).

### PR-4 (ОТКЛОНЁН): dr-леммы — почти все дубли уже существующих лемм mathlib
**Файл-источник:** `digits_rests.lean`. Проверка дублей по снапшоту 5aedf732:

| dr-лемма (digits_rests.lean) | Дубль/эквивалент в mathlib |
|---|---|
| dr_floor_eq_div (74) | **`Rat.natFloor_natCast_div_natCast`** (Data/Rat/Floor.lean:81) — точный дубль |
| dr_floor_eq_div_int (79) | `Rat.floor_natCast_div_natCast` (:73) + `Int.natCast_ediv` — композиция существующих |
| dr_floor_nat_eq_int (137) | `Int.natCast_floor_eq_floor` (используется в самом dr) — дубль |
| dr_cast_int (133) | следствие dr_floor_eq_div_int |
| dr_div_add_mod / dr_div_mod (26/30) | `Nat.div_add_mod` (+ mul_comm) — дубль |
| dr_digit_decomp (35) | однострочное следствие Nat.div_add_mod |
| dr_mod_lt / dr_mod_pow_lt (45/49) | `Nat.mod_lt` — дубль |
| dr_mod_ne_zero_of_not_dvd (53) | контрапозиция `Nat.dvd_of_mod_eq_zero` |
| dr_mul_div_eq_sub_mod (+int) (113/119) | `Nat.div_add_mod` + omega — тривиально |
| dr_succ_of_mod / dr_succ_floor (89/103) | «цифра = частное» — деривации, общего интереса мало |
| **dr_div_of_mod_lt** (64) | единственная с общим видом («a = d·p + s, s < p ⟹ a/p = d»); по сути переформулировка `Nat.div_eq_of_lt_le` — ревьюер, скорее всего, отклонит как дубль |

**Вывод:** отдельный PR из dr-лемм **не делать** — ревью вернёт «use existing lemmas /
simp». Если в PR-2/PR-3 понадобится `dr_div_of_mod_lt`-стиль — включить одну лемму туда с
обоснованием. (Побочный позитив: IMPORT_OPT.md уже показал, что весь dr-файл компилируется
с одним импортом `Mathlib.Data.Rat.Floor` — т.е. зависимости минимальны, но это не повод для PR.)

---

## 2. Порядок, файлы, стиль

**Порядок подачи (по возрастанию зависимости/риска):**
1. **PR-2** (маленький, самодостаточный, 60–120 строк) → быстрый цикл ревью, «разогрев».
2. **PR-3** (средний, самодостаточный, 80–150 строк).
3. **PR-1** (крупный) — ТОЛЬКО после повторной сверки статуса #43490/#43491/#43493/#36347
   (проверка перед открытием + комментарий в Zulip-треде); при мердже #43490 — rebase на
   QuadraticAlgebra-API (форма B, §1.4), иначе подача в форме (A) на AdjoinRoot.
4. **PR-1b** — после PR-1 (или оставить в проекте ath как артефакт исследования, если ревью
   «примеров» затянется).

**Затрагиваемые/создаваемые файлы mathlib (предварительно; имена согласовать с
мейнтейнерами):**
- PR-2: `Mathlib/NumberTheory/LegendreSymbol/PrimitiveRoot.lean` (new) и/или дополнения в
  `Mathlib/Data/ZMod/Basic.lean` (мост {±1}).
- PR-3: `Mathlib/NumberTheory/LegendreSymbol/CharSum.lean` (new).
- PR-1: `Mathlib/NumberTheory/NumberField/QuadraticRingOfIntegers.lean` (new; при rebase на
  #43490 — файл ляжет в NumberField/ рядом с quadratic-файлами xroblot; при влитом #36347 —
  согласовать каталог NumberTheory/QuadraticField/).
- PR-1b: там же, отдельным разделом (instances для p = 7/19/23) либо
  `NumberField/QuadraticClassNumber.lean` (new).

**Стиль (обязательно для всех PR):**
- Доказательства и docstring — **английский**; docstring начинается с однострочной
  формулировки теоремы (как в mathlib), математические комментарии в теле — английские
  (в ath/lean — русские; при переносе перевести).
- Имена по mathlib-конвенции (snake_case, без namespace-префиксов проекта; типовые имена
  см. в таблицах §1); избегать сокращений dr_/a1_/a2_.
- Без `sorry`/`axiom`/`admit`; `set_option linter…`-отключений не тащить (в x_13z_int.lean:5
  отключён `linter.style.haveILetI` — при переносе переписать в стиле mathlib).
- Минимизированные импорты (опыт IMPORT_OPT.md: точечные модули вместо `Mathlib`; для
  PR-2/PR-3 это реально и ускоряет цикл ревью).
- norm_num-вычисления легендровых символов и простоты — только через
  `Tactic.NormNum.LegendreSymbol`/`Prime` (как в IMPORT_OPT.md), если понадобятся (в
  символьных PR-2/PR-3, скорее всего, не нужны — p параметрический).
- Для каждого PR — разбивка на «логические коммиты» (напр. PR-1: basis → discr →
  embeddings), т.к. mathlib-ревью пофайловое.

---

## 3. Что НЕ является PR-материалом (честная оценка)
- **Girstmair-цепочка «цифры 1/p ↔ class number» целиком** (13z → свёртка X = E →
  p·E = (b+1)·S → свидетели X = −(b+1)h): это research-результат проекта (machine-checked,
  новизна подтверждена в formalization_novelty.md), а не библиотечная лемма общего вида;
  место — публикация/репозиторий, не mathlib. В mathlib уходят только её «кирпичи»
  (PR-1/2/3), причём каждый — с самостоятельной ценностью.
- dr-леммы (PR-4): дубли (см. §1).
- Числовые свёртки и witnesses по p (conv_*.lean, x_alt_*.lean большие вычислительные части):
  не переносимы без общего контекста; оставить в ath.
- Итоговая проверка: перед каждым PR прогнать `lake env lean` на переносимом файле
  (в lean_test окружении с собранным снапшотом) и сверить отсутствие новых импортов-«тяжестей».
