# formalization_novelty.md — проверка новизны формализации (res-δ6, волна 5)

> Дата проверки: **07.09.2026**. Автор: субагент res-δ6 (волна 5, novelty-аудит).
> Предмет: формализовал ли кто-то в проверах (Lean/Coq/Isabelle/HOL) теоремы семейства
> «цифры периода 1/p ↔ class number» (Girstmair 1994 [Acta Arith. 67(4) 381–386; AMM 101(10)
> 997–1001], Murty–Thangadurai 2011, Proc. AMS 139(4) 1277–1289) или близкое:
> (а) сама Girstmair/цифры-формула; (б) вычисления class number конкретных квадратичных полей;
> (в) теория квадратичных полей (кольцо целых, integral basis) в Lean/Coq/Isabelle.
>
> Методы: arXiv API (export.arxiv.org), GitHub REST API (search issues/repositories, без токена),
> веб-поиск (Yandex), и **прямой grep по локальному mathlib @ `5aedf732`
> (2026-09-06 00:32 UTC, #43474)** — `/Users/constcut/lean_test/.lake/packages/mathlib`.
> Наш проект: ath/lean — формализация 13z + свёртка X=E, p·E=(b+1)·S,
> integral_basis 𝓞(ℚ(√−p))=ℤ[ω] (p=7,19,23), свидетели X=−(b+1)h, h₋(ℚ(√−p))=1.

---

## TL;DR (главные выводы)

1. **(а) Формализаций Girstmair-семейства — НЕТ.** Ни в Lean, ни в Coq, ни в Isabelle никто не
   формализовал «цифры 1/p ↔ class number» (и никакой близкой «digits↔h»-теоремы):
   arXiv «class number»+Coq = 0 результатов, +Isabelle = 0, +Lean = 3 статьи (ни одна не про
   цифры/1/p); по «reptend»/«repeating decimal»+formal — 0 формализаций; GitHub-поиск по
   «Girstmair»/«reptend» в контексте проверов — пусто (только наши собственные и любительские
   репозитории). В самом mathlib слов Girstmair/Midy/reptend/Nagell нет вообще (grep = 0).
2. **(б) Прецеденты «classNumber конкретного поля» ЕСТЬ, но для нашего сценария — лишь частично:**
   - в mathlib (rev 5aedf732) вычислен **только** `classNumber ℚ = 1`
     (`NumberTheory/NumberField/ClassNumber.lean:218`) — это единственное concrete-вычисление;
   - cyclotomic: `three_pid`/`five_pid` (`NumberField/Cyclotomic/PID.lean`) — 𝓞 K — PID для
     `IsCyclotomicExtension {3}/{5} ℚ K` (т.е. h=1 для ℚ(ζ₃), ℚ(ζ₅)) методом Minkowski-границы,
     docstring: «The result holds for p ≤ 19…»; но это ζ_p, а НЕ квадратичные подполя ℚ(√−p);
     явных `classNumber = 1` там нет (только PID);
   - **вне mathlib**: (i) Banwait, arXiv:2604.09808 (2026) — Ramanujan–Nagell в Lean 4: v1
     содержала кольцо целых ℚ(√−7), **его class number** и группу единиц (v2 переписана через
     евклидову область ℤ[(1+√−7)/2]); (ii) Baanen–Best–Coppola–Dahmen CPP'23, arXiv:2209.15492
     (Lean 3, repo `lean-forward/class-group-and-mordell-equation`) — квадратичные кольца и
     **явные вычисления class number** для серии мнимых квадратичных полей (уравнения Морделла);
     (iii) Chavarri Villarello–Dahmen, arXiv:2607.26230 (Lean 4, repo
     `alainchmt/CertifyingInvariantsNF`) — сертификация (Sage→Lean) class group/class number и
     др. инвариантов сотен полей из LMFDB (верификация вычислений, не формулы Дирихле).
   - Для **ℚ(√−p), p = 7, 19, 23** (наш случай): формализаций `𝓞 = ℤ[ω]` + `h = 1` **нет нигде**
     (ближайшее — p=7 у Banwait, но не в mathlib и другим методом; p=19,23 — не покрыты никем).
3. **(в) Квадратичная теория в mathlib отсутствует, но upstreaming идёт ПРЯМО СЕЙЧАС** (см. §4):
   на 07.09.2026 открыты PR #36347/#36387 (WangFrankie: репозиторий QuadraticNumberFields →
   mathlib) и #43490/#43491/#43493 (xroblot, созданы 06.09.2026 — **после** нашего снапшота
   ​​5aedf732): #43490 доказывает в т.ч. `𝓞 K ≃ QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)`.
   Влияние на наш integral_basis-результат: общий каркас квадратичных полей вливается в mathlib
   параллельно с нами — наш `𝓞(ℚ(√−p)) = ℤ[ω]` станет его частным случаем; дублирования сегодня
   НЕТ (в снапшоте нет ни QuadraticField, ни QuadraticAlgebra — grep = 0), но при PR-оформлении
   надо согласовывать API с этими PR.
4. Памятка «issue #11407 = Arithmetic of quadratic fields» — **номер неверный**: #11407 — это
   нерелевантный PR «fix(Polynomial/Laurent): replace Lean 3 syntax in comments» (закрыт
   mathlib-bors 16.03.2024). Issue с таким названием в mathlib4 не существует (поиск по issues с
   «quadratic» в title: 0 issues; реальный трекинг — открытые PR, см. §4).

---

## 1. (а) Формализации Girstmair-семейства / «digits 1/p ↔ class number»

| Источник поиска | Запрос | Результат |
|---|---|---|
| arXiv API | `all:"class number" AND all:"Lean"` | 3 статьи — Ramanujan–Nagell (2604.09808), Mordell/class group CPP'23 (2209.15492), CertifyingInvariantsNF (2607.26230). **Ни одна не про цифры 1/p.** |
| arXiv API | `all:"class number" AND all:"Coq"` | **0** |
| arXiv API | `all:"class number" AND all:"Isabelle"` | **0** |
| arXiv API | `all:"Girstmair"` | 47 публикаций — всё содержательные статьи по math.NT (Dedekind-суммы, cyclotomic, function-field аналог: Shiomi 2406.01067). **Формализаций нет.** |
| arXiv API | `all:"reptend"` | 1 — «Cyclic prime numbers» (это **наша** статья проекта ath). |
| arXiv API | `all:"repeating decimal" AND all:"formal"` | **0** |
| GitHub search | `repositories q=lean+class+number+quadratic`, `q=Girstmair`, `q=reptend` | 0 / 0 / 19 — все любительские (Python/HTML/Rust), ни одного proof-assistant проекта |
| mathlib @5aedf732 | grep `Girstmair|Midy|reptend|Nagell` в NumberTheory | **0 совпадений** |

**Вывод (а): формализаций Girstmair-формулы (и всего семейства «цифры периода 1/p ↔ class
number», включая Murty–Thangadurai 2011) в Lean/Coq/Isabelle/HOL НЕТ.** Наша machine-checked
цепочка (13z → свёртка X=E → p·E=(b+1)·S → integral_basis → X=−(b+1)h) в части «цифры↔h»
новизны не теряет: прецедентов нет.

## 2. (б) Формализации class number конкретных полей — прецеденты

### 2.1 Внутри mathlib (rev 5aedf732, 2026-09-06) — что ЕСТЬ и чего НЕТ

Есть (инфраструктура):
- `NumberField.classNumber : ℕ := Fintype.card (ClassGroup (𝓞 K))`
  (`Mathlib/NumberTheory/NumberField/ClassNumber.lean:64`) + `classNumber_ne_zero`,
  `classNumber_pos`, `classNumber_eq_one_iff : classNumber K = 1 ↔ IsPrincipalIdealRing (𝓞 K)`
  (`:74`), Minkowski-леммы `isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc`
  и Galois-вариант. Класс-группа — из Baanen et al. (arXiv:2102.02600, ITP'21/JAR, Lean 3→4).
- **Dirichlet class number formula (аналитическая, общая)**:
  `NumberField.dedekindZeta`, `dedekindZeta_residue` и
  `tendsto_sub_one_mul_dedekindZeta_nhdsGT` (`Mathlib/NumberTheory/NumberField/DedekindZeta.lean`,
  авт. Xavier Roblot, 2025; residue s=1 = 2^r1·(2π)^r2·h·R/(w·√|Δ|), по Marcus ch.7). Для
  конкретных полей НЕ применялась.
- Cyclotomic integral-структура: `IsCyclotomicExtension.ringOfIntegersOfPrimePow` и
  `integralPowerBasisOfPrimePow : PowerBasis ℤ (𝓞 K)`
  (`NumberField/Cyclotomic/Basic.lean:172,179`) — аналог нашего integral_basis, но только для
  cyclotomic p^k-расширений ℚ.
- PID/h=1 для cyclotomic: `three_pid`, `five_pid` (`NumberField/Cyclotomic/PID.lean`) — для
  `IsCyclotomicExtension {3}/{5} ℚ K` через Minkowski
  (`RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`), docstring: «The result holds for
  p ≤ 19, but the proof is more and more involved». Явного `classNumber`-утверждения нет
  (выводится через `classNumber_eq_one_iff`).

Чего НЕТ (проверено grep-ом по всему репозиторию):
- `classNumber` встречается **ровно в 4 файлах**: `ClassNumber/FunctionField.lean`,
  `NumberField/ClassNumber.lean`, `NumberField/DedekindZeta.lean`, `NumberField/Ideal/Asymptotics.lean`.
  Concrete-вычисление — **одно**: `theorem classNumber_eq : NumberField.classNumber ℚ = 1`
  (`ClassNumber.lean:218`). Ни одного `example/classNumber … = k` для нетривиального поля,
  ни одного использования `classNumber (CyclotomicField …)`, ни одного `ℚ(√d)`-примера.
- Нет относительных class numbers (h⁻), нет формулы Дирихле в «арифметической» форме
  h(ℚ(√−p)) = −(1/p)Σ(r/p)r для мнимых квадратичных.
- Нет ничего про 𝓞(ℚ(√−p)) для p = 7, 19, 23 (и вообще нет 𝓞 для квадратичных полей).

### 2.2 Внешние формализации (вне mathlib)

| Проект | Что формализовано | Отношение к нам |
|---|---|---|
| **Banwait, arXiv:2604.09808** (2026-04, Lean 4 + mathlib), Ramanujan–Nagell | v1: кольцо целых ℚ(√−7), **class number ℚ(√−7)**, группа единиц; v2 (1800 строк): прямо в евклидовой области ℤ[(1+√−7)/2] | Прямой прецедент «h=1 для ℚ(√−p), p=7». В mathlib НЕ влит (в 5aedf732 отсутствует; issues mathlib4 по «Ramanujan Nagell» = 0). p=19,23 не покрыты |
| **Baanen–Best–Coppola–Dahmen, CPP'23** (arXiv:2209.15492, Lean 3; repo `lean-forward/class-group-and-mordell-equation`) | Квадратичные кольца/поля, явные вычисления class number (и class group) для серии мнимых квадратичных полей при решении Морделла y²=x³+d | Прецедент методики «вычислить h(ℚ(√d)) в провере» (Lean 3); инфраструктура унаследована mathlib |
| **Chavarri Villarello–Dahmen, arXiv:2607.26230** (Lean 4; repo `alainchmt/CertifyingInvariantsNF`, 2024–2026) | Сертификация инвариантов числовых полей (кольцо целых, дискриминант, сигнатура, единицы mod p, **class group/class number**) — сотни записей LMFDB, сертификаты генерирует SageMath | Прецедент массового «classNumber K = h» в Lean 4, но это проверка вычислений (certificates), а не доказательство формул для семейств; для квадратичных полей общего назначения |
| **Baanen et al., arXiv:2102.02600** (ITP'21/JAR) «A formalization of Dedekind domains and class groups of global fields» | Теория Dedekind-доменов и класс-групп в mathlib | Фундамент `ClassGroup`/`classNumber`; не про конкретные поля |

**Вывод (б):** «classNumber конкретного поля» формализовывали 3–4 раза (ℚ в mathlib; √−7 у
Banwait вне mathlib; серии полей в CPP'23 на Lean 3; массовая сертификация LMFDB в
CertifyingInvariantsNF; cyclotomic h=1 для p=3,5 косвенно в mathlib). Для мнимых квадратичных
**p ≡ 3 (mod 4), p = 7, 19, 23** с нашей связкой «integral_basis ℤ[ω] + свидетели цифр
X=−(b+1)h + h=1» прецедентов нет; новизна сохраняется (особенно p=19, 23 и сама связка
«цифры периода ↔ h»).

## 3. (в) Теория квадратичных полей в проверах — статус

### mathlib (наш снапшот 5aedf732)
- **НЕТ**: типа/файла квадратичных полей (`QuadraticField` — 0 совпадений в NumberTheory;
  `QuadraticAlgebra` — 0 в RingTheory), нет ℚ(√d)-реализации, нет `𝓞(ℚ(√d)) = ℤ[(1+√d)/2]`.
- **ЕСТЬ** смежное: `Algebra.IsQuadraticExtension` (общий класс квадратичных расширений,
  `LinearAlgebra/Dimension/StrongRankCondition.lean:678`; используется в
  `NumberField/CMField.lean`), `NumberTheory/FundamentalDiscriminant.lean`,
  `NumberTheory/Zsqrtd/` (кольца ℤ[√d], из теории Пелля), cyclotomic-машинерия выше,
  `KummerDedekind.lean`, `RingOfIntegers` (𝓞 K), `NumberField.Discriminant`.

### Активный upstreaming в mathlib4 (GitHub API, статус на 07.09.2026 — ВСЁ ЕЩЁ OPEN, в наш снапшот НЕ вошло)
| PR | Автор | Суть |
|---|---|---|
| **#36347** (08.03.2026; WIP/awaiting-author, assigned tb65536) | WangFrankie | `Qsqrtd d := QuadraticAlgebra ℚ d 0`, IsQuadraticField, trace/norm, «часть серии upstreaming проекта QuadraticNumberFields» (Zulip: «quadratic number fields») |
| **#36387** (09.03.2026; open) | WangFrankie | Параметр-уникальность ℚ(√d), rescaling |
| **#43490** (06.09.2026; open, blocked-by-other-PR) | xroblot | Квадратичные поля как `IsQuadraticExtension ℚ K`; дискриминант — фундаментальный; **`𝓞 K ≃ QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)`**; K ≃ ℚ(√discr); классификация по дискриминанту; Stickelberger |
| **#43491** (06.09.2026; open) | xroblot | Дискриминант конкретных ℚ(√d): 4d при d≡2,3 (mod 4); d при d≡1 (mod 4) |
| **#43493** (06.09.2026; open) | xroblot | Комплексные вложения квадратичных полей, totally real/complex |
| #43088, #42554, #42297 | — | зависимости #43490 (блокеры) |

- Сторонний Lean-проект: **`WangFrankie/QuadraticNumberFields`** (Lean 4, Apache-2.0,
  topics: algebraic-number-theory, formal-mathematics, lean4; homepage numbertheory.cc/
  QuadraticNumberFields) — исходник PR #36347; и **`pitmonticone/QuadraticIntegers`** (Lean 4,
  blueprint «Formalising the Ring of Integers in …»; topics: quadratic-integers blueprint) —
  частичное пересечение с нашим integral_basis.
- Памятка-номер **#11407 — опровергнут**: это «fix(Polynomial/Laurent): replace Lean 3 syntax
  in comments» (grunweg), закрыт bors 16.03.2024; НЕ «Arithmetic of quadratic fields». Issues с
  «quadratic» в title в mathlib4: 0 (только PR выше). Трекинг идёт по PR/Zulip.

### Isabelle / AFP
Формализаций class number / class group числовых полей **нет**: в AFP есть «A Verified
Implementation of Algebraic Numbers» (Thiemann et al., *вещественные* алгебраические числа —
другое), «Dirichlet_Series», «Zeta_Function», «Quadratic_Reciprocity», «Gauss_Sums», «Pell»,
«Continued_Fractions» — всё без class numbers. Веб-поиск «Isabelle class number quadratic
field»: только эти. Вывод: **Isabelle — пусто** по теме (и по «цифры 1/p» тоже).

### Coq / ssreflect / mathcomp
arXiv «class number»+Coq = 0; веб-поиск: никаких class group/class number квадратичных полей
(есть алгебраические числа Коэна, работы по PID/EDR-кольцам — не класс-группы; найденный в
поиске сниппет про «finiteness results for class groups» — это аннотация Lean-статьи Baanen,
не Coq). **Coq — пусто.**

---

## 4. Итог для нашего проекта (что писать в обоснование новизны)

1. **Girstmair-семейство (цифры 1/p ↔ class number): формализаций нет ни в одном провере** —
   наша цепочка (13z, свёртка X=E, p·E=(b+1)·S, witnesses X=−(b+1)h) — первая machine-checked.
2. **Конкретные поля h=1**: прецеденты — mathlib `classNumber ℚ=1`; cyclotomic PID p=3,5
   (mathlib); Banwait ℚ(√−7) (вне mathlib); CPP'23 Lean 3 (серии d<0); CertifyingInvariantsNF
   (сертификаты LMFDB). Наши p=19,23 + связка «цифры↔h» для p=7,19,23 — не покрыты.
3. **integral_basis 𝓞(ℚ(√−p)) = ℤ[ω]**: прецедентов для p≡3 (mod 4) в mathlib нет; НО
   конкурирующие PR (#36347, #43490-43493, 2026) вводят общий каркас квадратичных полей
   (`QuadraticAlgebra`, `𝓞 K ≃ QuadraticAlgebra ℤ …`). Рекомендации:
   - перед mathlib-PR свериться со статусом #36347/#43490 (возможно, уже влиты);
   - оформлять наш результат поверх их API как `PowerBasis ℤ (𝓞 (ℚ(√−p)))` с ω=(1+√−p)/2
     (или через `QuadraticAlgebra`), тогда integral_basis — естественный частный случай
     #43490 + наше новое: явный базис и «𝓞 = ℤ[ω]» для конкретных p;
   - избегать дублирования с `WangFrankie/QuadraticNumberFields` и blueprint
     `pitmonticone/QuadraticIntegers`.
4. Ссылки для раздела related work: mathlib `NumberField/ClassNumber.lean`
   (`classNumber_eq_one_iff`), `NumberField/DedekindZeta.lean` (аналитическая CNF),
   `NumberField/Cyclotomic/PID.lean`; arXiv:2102.02600, 2209.15492, 2604.09808, 2607.26230;
   PR mathlib4 #36347/#36387/#43490/#43491/#43493; issue-памятка #11407 — неверна.
