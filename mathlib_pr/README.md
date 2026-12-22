# README.md — индекс PR-пакета mathlib (`ath/lean/mathlib_pr`)

> **Обновлён 14.09.2026, субагент PR-INDEX-2.** Единый индекс PR-линии: таблица
> статусов (§1), очередь подачи и готовность (§2), общий чек-лист (§3), процесс
> (§4), резерв (§5), TODO (§6), источники (§7), нумерация (§8).
>
> **Статусы — снимок на 14.09.2026 ~10:30.** Параллельные агенты продолжают работу
> (в т.ч. подзадача ZIGMONDY-2 — следующие компоненты Bang); перед действиями
> перечитывать живые документы.
>
> **Ничего в mathlib не отправлено:** ни один PR не открыт, ветки в
> `leanprover-community/mathlib4` не создавались. Всё ниже — локальные заготовки.
>
> **Источники статусов:** `PR1_SUBMISSION.md` (13.09), `ath/docs/PR2_SUBMISSION.md`
> (14.09), `ath/docs/PR3_SUBMISSION.md` (14.09), `ath/docs/PR4_CANDIDATES.md` (14.09),
> `ath/research/zsigmondy_pr_report.md` (14.09), `ath/docs/PR_PIPELINE.md` (13.09),
> `ath/docs/PR_QUALITY_REPORT.md` (13.09). Сверка mathlib — локальный снапшот
> `@5aedf732b6987e8c26ab3c9ebc855314f82b045f` (8487 `.lean`) и master (13–14.09);
> тулчейн `leanprover/lean4:v4.34.0-rc2` (совпадает с master).
>
> **Нумерация:** сквозная для PR-линии (§8). 14.09 в неё добавлен кандидат **PR5**
> (Zsigmondy/Bang), из-за чего Midy и Рамануджан сдвинулись в **PR6**/**PR7**
> (в `ath/docs/PR4_CANDIDATES.md` они названы «PR5»/«PR6» — при ссылках учитывать).

---

## 0. Назначение

`ath/lean/mathlib_pr/` — **staging-площадка PR-линии**: сюда собираются
standalone Lean-файлы (готовые к переносу в mathlib4) и их runbook'и. PR-версии —
под mathlib-стиль: root-namespace, минимум импортов, только mathlib-зависимости.

Правила площадки:
- один PR = один тематический standalone-файл + его runbook (в `ath/docs/` или здесь);
- standalone обязан компилироваться rc=0 и не зависеть от файлов проекта
  (в PR3 допускается временный `import dedekind_start` — только до мерджа PR2);
- проектные префиксы (`OctalSpike`, `DedekindStart`, `BKH`, `dr_`, `a1_`/`a2_`…)
  при переносе убираются;
- кандидаты, живущие вне `mathlib_pr/` (сейчас это `zsigmondy_bang_pilot.lean` и
  `ramanujan_sums2.lean`), до подачи должны получить staging-копию здесь
  (или сразу mathlib-структуру);
- смежные документы: `ath/lean/PR_PLAN.md` (старая линия 08.09),
  `ath/docs/MATHLIB_PR_PLAN.md` (сквозной план), `ath/docs/final/pr/`.

---

## 1. ТАБЛИЦА PR (канонический индекс линии)

| # | тема | файл-кандидат (staging) | место в mathlib | проверки / статус (снимок 14.09) | runbook |
|---|---|---|---|---|---|
| **PR1** | CRT-мультипликативность гауссовых сумм (`gaussSum_crt`, `gaussSum_crt_stdAddChar`) | `mathlib_pr/gaussSum_crt.lean` — 354 стр., 18 декл. (17 public + 1 private), md5 `4af446b621f496f714a1896763994cc0` | `Mathlib/NumberTheory/GaussSum/CRT.lean` (new; альт. — дописать в `GaussSum.lean`) | ✅ rc=0 / 0 warnings; 0 `sorry`/`axiom`; `#print axioms` = `[propext, Classical.choice, Quot.sound]`; master сверен 13.09 (тулчейн совпал; гипотеза `[NeZero (m*n)]` убрана). **≈85%**; остаток: Authors, Zulip, свежий клон (`build`/`lint`/`lint-style`/`shake`/`mk_all`), draft PR | `PR1_SUBMISSION.md` |
| **PR2** | Дедекиндовы суммы + взаимность (`dedekindSum_one_left`, `gapS_eq_sylv`, `dedekindSum_reciprocity`) | `mathlib_pr/dedekind_reciprocity.lean` — 1108 стр., 52 декл. (6 def + 39 lemma + 7 thm), md5 `3b145fb9bfabe0941334d14e10191f24` | `Mathlib/NumberTheory/DedekindSum/{Basic,Reciprocity}.lean` (new; альт. — один `DedekindSum.lean`) | ✅ rc=0 / 0 warnings; **`#lint` 0 ошибок** (52 декл., 15 линтеров); PR2-PREP: `dedekindSum_basic`→`dedekindSum_one_left`, `emod_mul_mod_left` через core `Int.mul_emod`; master 14.09 сверен (`DedekindSum` в `NumberTheory` нет). **≈85%**; остаток: Authors, Zulip, (опц.) разбивка на 2 файла, свежий клон, draft PR | `ath/docs/PR2_SUBMISSION.md` |
| **PR3** | BHK-формула (`BHKClaim_all` и рекурсии `Tcf_rec`/`invMod_rec`/`dsum_step`) | `mathlib_pr/bkh_formula.lean` — 514 стр., 27 декл. (9 def + 18 thm/lemma), md5 `2553825ef344c6f396a5292b8d270608` | `Mathlib/NumberTheory/DedekindSum/BHK.lean` (new; альт. `…/ContinuedFraction.lean`) | ✅ rc=0 / 0 warnings; **`#lint` 0/27** (15 линтеров); fuel снят (`cfDigits` — WF-рекурсия); axioms-сертификаты есть. **≈70%** (математика 100%, упаковка 85%, интеграция ~20%). **Жёстко: только после мерджа PR2b** (сейчас `import dedekind_start`, не module) | `ath/docs/PR3_SUBMISSION.md` |
| **PR4** | `rotate_shift`: сдвиг цифр = умножение в `ℤ/(b^T−1)`; циклическое число `142857` | `mathlib_pr/rotate_shift.lean` — 331 стр., 13 декл. + 4 `example`, md5 `cb400084e11f3acb9ef5039eeb1d827f` | `Mathlib/Data/Nat/Digits/CyclicShift.lean` (new; альт. `NumberTheory/CyclicNumbers.lean`) | ✅ rc=0 / 0 warnings; **`#lint` 0/13** (15 линтеров); axioms `[propext, Classical.choice, Quot.sound]`; добавлена order-форма `cyclicShift_mul_cyclic_of_orderOf`. **≈90%**; остаток: Zulip (имя/место/цифровой слой), свежий клон, Authors | `ath/docs/PR4_CANDIDATES.md` §1 |
| **PR5** | **Zsigmondy/Bang**: примитивные простые делители `a^n − 1`; Bang для `n = 2, 3, 4` + `BangStatement` | `ath/lean/zsigmondy_bang_pilot.lean` — 644 стр., 50 декл. (3 def + 11 lemma + 36 thm), md5 `2dfbd5b578fc40868e93b6ff048ed5d5` (staging-копии в `mathlib_pr/` **пока нет**) | план: `Mathlib/NumberTheory/Zsigmondy/Bang.lean` (new); согласовать с **draft-PR #28895** (Y. Kudryashov, не влит) | ✅ **пилот rc=0** / 0 warnings; 0 `sorry`/`axiom`/`native_decide`; kernel-audit 11 ключевых теорем — только стандартные аксиомы; мост `isPrimitiveDivisor_iff_orderOf` (без простоты `q`); n=2 ⟺ (+исключение), n=3/n=4 элементарно; 14 витрин; `(2,6)` закрыт. **Упаковка под PR не начата (~40%)**: нужны staging, целевые импорты вместо `import Mathlib`, отбор §1–§5, Zulip/#28895 | `ath/research/zsigmondy_pr_report.md` (§5–§6); отдельный SUBMISSION.md — TODO |
| **PR6** | Midy/DFT-3: телескоп знакопеременной суммы комплементарной половинки периода | `mathlib_pr/midy_telescope.lean` — 169 стр., 9 декл., md5 `4124ac390c323da17989964e231f6096` | `Mathlib/NumberTheory/Midy.lean` (new; альт. `Data/Nat/Digits/Midy.lean`) | ✅ rc=0 / 0 warnings; **`#lint` 0/9** (15 линтеров); независим. **≈80–85%**; остаток: Zulip (место, sign-леммы→`Even.neg_one_pow`), свежий клон, Authors | `ath/docs/PR4_CANDIDATES.md` §2 |
| **PR7** | Суммы Рамануджана `c_q` (общая теория: Клюйвер, δ-идентичность, фон Штернек) | `ath/lean/ramanujan_sums2.lean` — 510 стр., 44 декл., md5 `b6a4589a3b6b994e74ea38716b368a7c` (standalone-черновика ещё нет) | `Mathlib/NumberTheory/ArithmeticFunction/RamanujanSum.lean` (new; альт. `NumberTheory/RamanujanSum.lean`) | ✅ rc=0 / 0 warnings; **`#lint` 0/44** (15 линтеров). **≈55–60%** (математика 100%, упаковка ~30%): англ. докстринги (44), module/целевые импорты, namespace/split — Zulip. Витрина q=9 (`ramanujan_sums.lean`) кандидатом не является | `ath/docs/PR4_CANDIDATES.md` §3 |

### 1.1. PR1 — кратко (эталон упаковки; ≈85%)

- Файл: `mathlib_pr/gaussSum_crt.lean` (354 стр., md5 `4af446b6…`); главные:
  `gaussSum_crt` (произвольное `CommRing R'`, квадратичность не нужна),
  `gaussSum_crt_stdAddChar`; API: `MulChar.compMonoidHom` (+леммы),
  `ZMod.crtFst/crtSnd(+natCast)`, `ZMod.crtStdAddChar(+eq_mulShift)`,
  `AddChar.zmod_char_eq_iff`, `Nat.Coprime.add_mul`; private — `exp_arith`.
- Проверки: rc=0 / 0 warnings (13.09 повторно); 0 `sorry`/`axiom`; docstring'и у всех
  18; только mathlib (3 импорта); новизна сверена по снапшоту (`chineseRemainder`/CRT
  в `NumberTheory/GaussSum*.lean` → 0); `#print axioms` обеих главных = стандартные.
- Место: `Mathlib/NumberTheory/GaussSum/CRT.lean` (new; «файл+папка» — 118 прецедентов);
  альтернативы — дописать в `GaussSum.lean`, `compMonoidHom` → `MulChar/Basic.lean`,
  `zmod_char_eq_iff` → `LegendreSymbol/AddCharacter.lean`.
- Остаток: реальные `Authors` (плейсхолдер); Zulip (имя `compMonoidHom`, место,
  судьба stdAddChar-формы); свежий клон + `build`/`lint`/`lint-style`/`shake`/`mk_all`;
  draft PR; AI-политика (§4.3). Оценка: ~0.5–1 день + 1–3 дня Zulip.

### 1.2. PR2 — кратко (флагман; ≈85%)

- Тема: классические суммы Дедекинда `s(m,n)` и взаимность
  `s(m,n)+s(n,m) = −1/4 + (m²+n²+1)/(12mn)`; в mathlib отсутствуют полностью
  (`dedekind[_ ]?sum` → 0 из 8487 файлов; `sawtooth` → 0).
- Файл: `mathlib_pr/dedekind_reciprocity.lean` (1108 стр., 52 декл., md5 `3b145fb9…`);
  главные: `dedekindSum_one_left` (`s(1,n) = (n−1)(n−2)/(12n)`), `gapS_eq_sylv`
  (тождество Сильвестра), `dedekindSum_reciprocity` (+`_nat`); + sawtooth-слой,
  решёточное ядро (`qval`/`stair`/`gapS`/`sylv`), сведение к `gapS`.
- Место: `Mathlib/NumberTheory/DedekindSum/{Basic,Reciprocity}.lean` (new; разбивка
  по секциям: §1–§4 → Basic (19 декл.), §5–§7 → Reciprocity (33 декл.); альт. — один файл).
- Остаток: Zulip (namespace, `sawtooth`/`%`-форма, разбивка, вспом. леммы); Authors;
  (если принято) разбиение — 0.5 дня; свежий клон; draft PR. Числовые витрины
  (`native_decide`) в библиотечный файл не идут.

### 1.3. PR3 — кратко (≈70%; ждёт PR2b)

- Тема: `BHKClaim_all` (Barkan–Hickerson–Knuth 1977): для `0 < a < b`, `gcd=1`,
  `12·s(a,b) = T(a,b) + (a+a*) / b − 3`; инструменты: `cfDigits` (WF-рекурсия, без fuel),
  `altSum`, `Tcf/TcfL`, `invMod`.
- Зависимость (жёсткая): `DedekindSum.dedekindSum/_one_left/_mod/_reciprocity` из PR2b;
  сейчас подтягиваются `import dedekind_start` → файл не может быть `module`.
- После мерджа PR2b: switch-коммит (module, `public import`, `DedekindSum.*` вместо
  `DedekindStart.*`, чистка process-заметок), затем Zulip, свежий клон. Опции по
  Zulip: `invMod`→`ZMod`-обратный, bridge `cfDigits`↔`GenContFract`, возможный сплит
  PR3a/PR3b. Оценка ~2–4 дня после PR2b.

### 1.4. PR4 — `rotate_shift` (≈90%; независим)

- Файл: `mathlib_pr/rotate_shift.lean` (331 стр., 13 декл. + 4 `example`,
  md5 `cb400084…`); ядро: `cyclicShift_eq` (`b·x = (x / b^(T−1))·(b^T−1) + cyclicShift`),
  `cyclicShift_modEq`, `cyclicShift_iterate_modEq`, главные — `cyclicShift_mul_cyclic`
  и order-форма `cyclicShift_mul_cyclic_of_orderOf` (`T = orderOf (b : ZMod p)`,
  `N = (b^T−1)/p`); витрина `142857` (`cyclicShift_seven`, `ten_orderOf_seven`).
- Место: `Mathlib/Data/Nat/Digits/CyclicShift.lean` (реком.); альт. `NumberTheory/CyclicNumbers.lean`.
- Остаток: Zulip (имя `cyclicShift` vs `rotateDigits`; цифровой слой
  `Nat.digits`/`List.rotate` — в PR или follow-up); свежий клон; Authors.
  Grep-факт: `cyclicShift` в снапшоте → 0.

### 1.5. PR5 — Zsigmondy/Bang (пилот rc=0; упаковка — TODO)

- Файл: `ath/lean/zsigmondy_bang_pilot.lean` — **644 стр., 50 декл.** (3 def + 11 lemma
  + 36 theorem), namespace `ZsigmondyBang`, md5 `2dfbd5b578fc40868e93b6ff048ed5d5`.
  ✅ rc=0 / 0 warnings (свежий прогон 14.09), olean собран; 0 `sorry`/`axiom`/
  `native_decide`; kernel-audit 11 ключевых теорем — только
  `[propext, Classical.choice, Quot.sound]`.
- Содержание: определения `IsPrimitiveDivisor`/`IsPrimitivePrimeDivisor`; ⭐ мост
  `isPrimitiveDivisor_iff_orderOf` (`q` примитивен для `(a,n)` ⟺ `orderOf (a : ZMod q) = n`,
  без простоты `q`) + следствия `n ∣ q−1`, `n < q`; **случай n=2 полностью**
  (⟺-характеризация, исключение «`a+1` — степень двойки»); **n=3 и n=4 полностью**
  (элементарно, без циклотомики); исключение `(a,n) = (2,6)`;
  14 витрин-свидетелей (2 ≤ n ≤ 11); `BangStatement` (полная классика как `Prop`)
  + срезы `bang_two`/`bang_three`/`bang_four`.
- Место (план): `Mathlib/NumberTheory/Zsigmondy/Bang.lean` (new). Контекст: в mathlib
  теоремы нет (только TODO в `docs/1000.yaml`); есть **draft-PR #28895**
  (Y. Kudryashov; orderOf/гомогенизированные циклотомические; не влит) — наш слой
  («primitive prime divisor» как API + малые n) его не дублирует, но **координация
  в Zulip обязательна**.
- Остаток до подачи: staging-копия в `mathlib_pr/` (или сразу mathlib-структура);
  `import Mathlib` → точечные импорты; витрины убрать/переписать под mathlib-стиль;
  module/`public import`/`@[expose] public section`; отдельный runbook-`SUBMISSION.md`;
  Zulip (в т.ч. вопрос #28895); реальные `Authors`.
- Полная теорема Bang (b=1) / Зигмонди (a,b) — отдельные волны: остаток ≈1200–2450
  строк (циклотомика, показатели, оценки; см. отчёт §4). Подзадача **ZIGMONDY-2
  (продолжение Bang) запущена 14.09** — следить за её артефактами.

### 1.6. PR6 — Midy/DFT-3 (≈80–85%; независим)

- Файл: `mathlib_pr/midy_telescope.lean` (169 стр., 9 декл., md5 `4124ac39…`);
  ℤ-уровень с произвольной константой `c`: `sum_alternating_eq_zero_of_compl`
  (чётная половина ⇒ `∑_{i<4k} d i·(−1)^i = 0`), `sum_alternating_eq_of_compl_odd`;
  цифровые версии base-`b` с `(b−1)`-комплементом: `midy_telescope`, `midy_reduce`.
- Место: `Mathlib/NumberTheory/Midy.lean` (реком.); альт. `Data/Nat/Digits/Midy.lean`.
- Остаток: Zulip (место; вероятная просьба переписать §1 sign-леммы через
  `Even.neg_one_pow`/`Odd.neg_one_pow`); клон; Authors. Grep: `Midy` → 0.
- NB: это «алгебраическое ядро»; доказательство комплементарности половин периода
  `1/p` — отдельная разработка (`orbit_symmetry.osy_compl_digit` в проекте).

### 1.7. PR7 — суммы Рамануджана (≈55–60%; упаковка — M)

- Источник: `ath/lean/ramanujan_sums2.lean` (510 стр., 44 декл., md5 `b6a4589a…`):
  `ramanujanSum q n = ∑_{d ∣ gcd(q,n)} d·μ(q/d)`; `c_q(0)=φ(q)`, `c_q(1)=μ(q)`,
  периодичность/зависимость от НОД, простое `q`, δ-идентичность `∑_{d|q} c_d(n) = q|n`,
  форма фон Штернека для квадратсвободного `q`; витрины значений.
- Место: `Mathlib/NumberTheory/ArithmeticFunction/RamanujanSum.lean` (реком.).
- Остаток: англ. докстринги всех 44; шапка/`module`/`public import`/`@[expose] public
  section`; целевые импорты (shake); namespace и возможный split — Zulip; вопрос о
  форме определения (Клюйвер vs экспонента через `ZMod`-единицы). Оценка ~1–2 дня
  упаковки. Витрина q=9 (`ramanujan_sums.lean`) — не кандидат.

---

## 2. ОЧЕРЕДЬ ПОДАЧИ И ГОТОВНОСТЬ (сводка)

### 2.1. Конвейер

```text
PR1 gaussSum_crt ────────────────► (независим; готов ≈85%)
PR2 DedekindSum (IIa/IIb) ───────► PR3 BHK  (жёстко: только после мерджа PR2b!)
PR4 rotate_shift ────────────────► (независим; готов ≈90% — самый готовый)
PR5 Zsigmondy/Bang ──────────────► (независим; пилот rc=0, упаковка впереди; координация #28895)
PR6 Midy/DFT-3 ──────────────────► (независим; готов ≈80–85%)
PR7 Ramanujan c_q ───────────────► (независим; упаковка M)
```

### 2.2. Что готово к немедленной подаче

**Немедленно можно подавать** (после блокеров ниже): **PR4, PR1, PR2, PR6** — их файлы
прошли локальные проверки и не зависят ни от чего; **PR3** — только после мерджа PR2b;
**PR5/PR7** — после упаковки. Единственные блокеры — не в коде: **(1)** реальные
`Authors` в шапке; **(2)** Zulip-пост и согласование имён/места (писать своими словами —
AI-политика, §4.3); **(3)** свежий клон master + прогон
`build`/`lint`/`lint-style`/`shake`/`mk_all` (~0.5 дня на PR); **(4)** человек, ведущий
ревью-цикл.

Сводная таблица готовности:

| Готовность | PR | rc / `#lint` | Что осталось |
|---|---|---|---|
| **≈90%** | PR4 `rotate_shift` | ✅ rc=0; `#lint` 0/13 | Zulip (имя/место/цифровой слой), клон, Authors |
| **≈85%** | PR1 `gaussSum_crt` | ✅ rc=0; axioms ок; master сверен | Zulip, клон, Authors |
| **≈85%** | PR2 `dedekind_reciprocity` | ✅ rc=0; `#lint` 0/52 | Zulip, (опц.) разбивка 2 файла, клон, Authors |
| **≈80–85%** | PR6 `midy_telescope` | ✅ rc=0; `#lint` 0/9 | Zulip, клон, Authors |
| **≈70%** | PR3 `bkh_formula` | ✅ rc=0; `#lint` 0/27 | **мердж PR2b** → switch-коммит, Zulip, клон |
| пилот ✅ (упаковка ~40%) | PR5 Zsigmondy/Bang | ✅ rc=0; 0 `sorry`/`axiom` | staging + импорты + отбор §1–§5, Zulip/#28895, Authors, runbook |
| **≈55–60%** | PR7 Ramanujan sums | ✅ rc=0; `#lint` 0/44 | англ. докстринги (44), упаковка module/импорты, namespace, Zulip |

### 2.3. Требует ещё работы

- **PR3** — switch-коммит возможен только после мерджа PR2b (сейчас `import dedekind_start`).
- **PR5** — упаковка под PR (S–M) + вопрос координации с #28895; *полная* теорема
  Bang/Zsigmondy — multi-wave (остаток ≈1200–2450 строк, 2–6 волн; ZIGMONDY-2 в работе).
- **PR7** — перевод 44 докстрингов и упаковка (M, ~1–2 дня); возможный запрос
  экспоненциальной формы (M+).
- **Резерв** (§5): (а) L-ряд при s=1 — черновика нет (M+, ценность высшая среди
  неразработанного — запускать отдельной подзадачей); (е) MacMillan–Sondow — упаковка M;
  (ж) орбиты — L (отбор/дедупликация); PR-IV Фурье — после PR1/PR2.

### 2.4. Рекомендуемый порядок открытия

1. **PR1** — первым: эталон упаковки, низкий риск, сверен с master.
2. **PR4** — вторым (или параллельно PR1): самый готовый (~90%), независим от всей
   линии; малый и «классический» сюжет.
3. **PR2** — флагманом серии (независим от PR1); его мердж **разблокирует PR3**.
4. **PR3** — строго после мерджа PR2b (правило «не открывать PR, зависящий от
   несмёрдженного»).
5. **PR6** (midy) — дешёвый независимый; затем **PR5** (Zsigmondy — после упаковки;
   ценность высокая: классический Bang) и **PR7** (Рамануджан — после упаковки).
6. Резерв: кандидата **(а)** (L-ряд при s=1) — отдельной подзадачей; он ценнее PR7.

Ограничение: у живого ревьюера bandwidth ~1–2 PR одновременно — не открывать всю
очередь разом; PR1–PR7 друг от друга не зависят, кроме жёсткой связи PR3 → PR2b.

---

## 3. ОБЩИЙ ЧЕК-ЛИСТ mathlib (для всех PR)

Файлы-кандидаты должны удовлетворять требованиям **до** открытия PR:

- [ ] **Имена** — по конвенции (CamelCase типы, lowerCamelCase термы, snake_case
      теоремы); без проектных префиксов; namespace согласован в Zulip.
- [ ] **Docstrings** `/-- … -/` — английские; модульный docstring с `## Main results`;
      русские докстринги переведены.
- [ ] **Минимум imports** — точечные модули; финальный список — по `lake exe shake`.
- [ ] **0 `sorry`/`axiom`/`admit`/`unsafe`**; `native_decide` в библиотеку не тащить.
- [ ] **Компиляция на актуальном master** (наш пин `@5aedf732` — только локально;
      PR — от свежего master: клон, `lake exe cache get`, rebuild, `git rebase master`).
- [ ] **Стиль**: строки ≤100; `lake exe lint-style`; `lake exe lint <Module>`;
      `@[expose] public section`; `Copyright (c) 2026` + реальные `Authors`;
      `module`/`public import`.
- [ ] **Файл — в подходящее место mathlib** (не «проектная» папка) + `lake exe mk_all`.
- [ ] **Тесты** — в `test/` mathlib (при необходимости; выяснить у ревьюера).
- [ ] **Ссылки на источники** — в docstring `## References` и в теле PR.
- [ ] **Аксиомы**: `#print axioms <теорема>` = `[propext, Classical.choice, Quot.sound]`.
- [ ] **Сверка на дубли перед PR**: `grep` по свежему master; при появлении чужого
      PR — скоординироваться в Zulip, не дублировать.

---

## 4. ПРОЦЕСС ПОДАЧИ

### 4.1. Технически

1. Fork `leanprover-community/mathlib4` (или права контрибьютора), клон + `lake exe cache get`.
2. Ветка от **свежего** `master` (пин `@5aedf732` — только локальная проверка ath-кода).
3. Перенести standalone в дерево mathlib (`Mathlib/...`), переименовать под конвенции,
   прогнать: `lake build <Module>`, `lake exe lint <Module>`, `lake exe shake <Module>`,
   `lake exe lint-style`, `lake exe mk_all`.
4. Логические коммиты (`feat: ...`); push в свой fork.
5. **Draft PR** → ready → CI (bors) → review-цикл (ответы **в треде PR**, правки —
   отдельными коммитами, перед merge — rebase на master).
6. После мерджа — **отдельной задачей** подрезать `ath/lean/*.lean`: заменить локальные
   копии на импорт из mathlib, перепроверить rc=0 потребителей.

### 4.2. Zulip и шаблон PR

- **Zulip** (`leanprover.zulipchat.com`, канал `#mathlib4`): короткий пост до открытия PR —
  «есть machine-checked доказательство X; предлагаем файл/имена; в mathlib отсутствует
  (grep-факт); классическая ссылка …». Для PR2/PR3 — namespace/место; для PR5 — обязательно
  упомянуть draft #28895; для PR7 — форму определения.
- **Шаблон тела PR** (EN; из `MATHLIB_PR_PLAN.md` §4.3): Title по commit-conventions
  (`feat: ...`); Body: 2–4 предложения; `Main results:`; Motivation (классика + grep-факт);
  Provenance (machine-checked, 0 sorry); References; Test plan. Под `---` — чек-лист
  (`no sorry/axiom`, `lake build/lint/shake/mk_all`, title conventions).
- Готовые тела PR: PR1 — `PR1_SUBMISSION.md` §9; PR2 — `PR2_SUBMISSION.md` §9;
  PR3 — `PR3_SUBMISSION.md` §11; PR4/PR6/PR7 — `PR4_CANDIDATES.md` (§1.4, §2.4, §3.5).

### 4.3. AI-политика mathlib (mid-2026)

- Писать комментарии в GitHub/Zulip **с помощью LLM нельзя** — своими словами;
  каркасы постов в runbook'ах переписать.
- При существенной LLM-генерации — метка `LLM-generated` и явное раскрытие в описании PR.
- Автор обязан понимать весь контент; за PR закрепить живого человека на ревью-цикл.

### 4.4. Типичные требования ревьюеров (закладывать заранее)

- **Generalize**: общая форма вместо частной (PR1 — `T ≃+* R × S`; старые кандидаты —
  общий `MulChar`); **Use existing API**: не дублировать (`Int.fract`, CF-API, `ZMod`,
  `Even.neg_one_pow`, `List.rotate`, `Nat.digits`); **Naming/layout** под конвенции;
  **Size/разбиение** больших тем (PR-II → IIa/IIb, PR7 → a/b).
- Не тащить проектные конвейеры (`param_*`, `k2p_*`, `k5p_*`, `variance_*`, `glue_m`,
  `analytic_*`) и аналитику с гипотезами — research-слой остаётся в `ath`.

---

## 5. РЕЗЕРВ — кандидаты вне PR1–PR7 (из `PR_PIPELINE.md` §1 и старых линий)

| Кандидат | Источник | Место-цель (mathlib) | Риск / статус |
|---|---|---|---|
| **(а) L-ряд при s=1** (условная сходимость: `hasSum_l1_general` + Абель-мост `L(χ,1)=Σχ(n)/n`) | `k5p_final.lean` :269–:413, :923–:1257; `lfunction_bridge.lean` (частично; `abelGoal` — условный, не брать) | переформулировать под `LSeriesHasSum`/`DirichletCharacter` | **высокая ценность** (в mathlib нет условной сходимости при s=1 для нетривиального χ); M+; **черновика нет — отдельная подзадача** |
| **(е) MacMillan–Sondow** (min/max начальных сумм Лежандра; `min+max=0` при p≡1(4)) | `macmillan_minmax.lean` :177–:312 | `NumberTheory/LegendreSymbol/…` (❓) | M (~250–350 строк чистки/перевода); в mathlib нет |
| **(ж) Орбиты цифр периода** (`oc_card_orbit`, `ol_mem_orbit_one_iff_ls`, `osy_compl_digit`, `dig_sum_mul_orderOf`) | `sum_digits_orbits.lean`, `orbit_*.lean` (6 файлов — дубли def) | (❓) частями | L: отбор общих лемм, дедупликация определений, имена |
| **PR-IV: Фурье-инверсия характер-сумм** (`chi_sum_fourier_eq`) | `glue_l1_assembly.lean` §5 | `NumberTheory/GaussSum/Fourier.lean` (new) | средний/высокий; только после PR1, желательно PR2 |
| Мост Лежандра / первообразного корня (старый «PR-2», «PR-0») | `x_13z_int.lean`, `x_alt_hminus.lean` :42–:58 | `LegendreSymbol/PrimitiveRoot.lean` (new) | низкий–средний |
| Сумма Дирихле `p ∣ Σ (a/p)·a` (старый «PR-3») | `x_alt_hminus.lean` :147–:306 | `LegendreSymbol/CharSum.lean` (new) | средний (генерализация на `MulChar`) |
| integral basis 𝓞(ℚ(√−p)) = ℤ[ω] (старый «PR-1», крупный) | `witness_p7/19/23.lean` | `NumberField/Quadratic…` | высокий (сверка upstream #36347/#43490–43493) |
| Инволюция Лежандра `L(L f) = f` | `legendre_quad_involution.lean` | `Analysis/Convex/…` (❓) | тема-риск (в снапшоте `convexConjugate` нет — перепроверить master) |

Закрытые/поглощённые: **(б)** CRT-характеры/`psiCRTGen` — вошли в PR1
(`ZMod.crtStdAddChar_eq_mulShift`, `gaussSum_crt_stdAddChar`); `psiCRT_general`/`psiCRT8p` —
числовые специализации, отдельный PR не нужен. Витрина `ramanujan_sums.lean` (q=9) —
не кандидат (покрывается PR7).

---

## 6. TODO — что ждёт (снимок 14.09)

- [ ] **PR1**: реальные `Authors`; Zulip; клон + `build`/`lint`/`lint-style`/`shake`/`mk_all`;
      draft PR (пошагово — `PR1_SUBMISSION.md` §14).
- [ ] **PR2**: `Authors`; Zulip (namespace, sawtooth, разбивка, вспом. леммы); опц. разбивка
      `Basic`/`Reciprocity`; клон; draft PR (`PR2_SUBMISSION.md` §12).
- [ ] **PR3**: ждать мерджа PR2b → switch-коммит §6 `PR3_SUBMISSION.md` → Zulip → клон →
      опц. `invMod`→`ZMod` / CF-bridge; после мерджа — подрезка `ath/lean/bkh_formula.lean`.
- [ ] **PR4**: Zulip (имя/место; цифровой слой `Nat.digits`/`List.rotate` — PR или follow-up);
      клон; `Authors`; после мерджа — подрезка `ath/lean/rotate_shift.lean` и потребителей.
- [ ] **PR5**: staging-копия; целевые импорты (убрать `import Mathlib`); отбор §1–§5
      и витрин под mathlib-стиль; Zulip-пост с координацией #28895; отдельный
      `SUBMISSION.md`; следить за ZIGMONDY-2; после мерджа — подрезка `zsigmondy_*`.
- [ ] **PR6**: Zulip (место, sign-леммы); клон; `Authors`; после мерджа — подрезка
      `x_alt_finset.lean`/старый `midy_telescope.lean`.
- [ ] **PR7**: англ. докстринги (44); module/`public import`/`@[expose] public section`;
      целевые импорты (shake); namespace/split; Zulip (форма определения).
- [ ] **Резерв**: (а) L-ряд при s=1 — запустить отдельной подзадачей (высшая ценность);
      (е) MacMillan — упаковка; (ж) — отбор кирпичей.
- [ ] **Все standalone**: финальный `lake exe shake` на свежем клоне (локально — снапшот
      `@5aedf732`; см. `ath/docs/PR_QUALITY_REPORT.md`).
- [ ] **Грабля компиляции**: `ath/lean/m2_compile.py mathlib_pr/<f>.lean` берёт **basename**
      и компилирует `ath/lean/<f>.lean` — для одноимённых staging-файлов использовать
      /tmp-рецепт из `PR4_CANDIDATES.md` §4.

---

## 7. ИСТОЧНИКИ (проверены на диске, 13–14.09.2026)

- `PR1_SUBMISSION.md` (13.09, PR-PUSH-PREP) — runbook PR1: fork/branch/файл/проверки/PR-форма/
  ревью/остаток; сверка со свежим master; AI-политика §11.
- `ath/docs/PR2_SUBMISSION.md` (14.09, PR2-PREP) — runbook и отчёт PR2: место
  (`DedekindSum/{Basic,Reciprocity}.lean`), PR-body (EN), чек-лист, вопросы ревьюеров, §12 остаток.
- `ath/docs/PR3_SUBMISSION.md` (14.09, PR3-PREP) — runbook PR3: место
  (`DedekindSum/BHK.lean`), жёсткий порядок (после PR2b), switch-коммит §6, PR-body (EN),
  Zulip-каркас, оценка ≈70%.
- `ath/docs/PR4_CANDIDATES.md` (14.09, PR4-PREP) — runbook следующей волны: PR4
  `rotate_shift` (≈90%; место/PR-body/Zulip; order-форма), DFT-3/Midy (≈80–85%; там «PR5»),
  суммы Рамануджана (≈55–60%; там «PR6»); §4 — грабля m2_compile; §5 — порядок.
- `ath/research/zsigmondy_pr_report.md` (14.09, ZIGMONDY-PR) — пилот Bang: 644 строки,
  50 декл., rc=0, kernel-audit; §4 — план полной формализации (~1200–2450 строк);
  §5 — потенциал PR и варианты (a)/(b)/(c); §6 — воспроизведение.
- `ath/docs/PR_PIPELINE.md` (13.09, PR4-SCOUT) — реестр кандидатов (а)–(ж), грепы, ограничения.
- `ath/docs/PR_QUALITY_REPORT.md` (13.09, PR-QUALITY) — полировка, md5, честные остатки.
- Контекст: `ath/docs/MATHLIB_PR_PLAN.md` (12.09), `ath/docs/PR_GAUSS_PREP.md`,
  `ath/docs/PR_DEDEKIND_PREP.md`, `ath/docs/PR_BKH_PREP.md`,
  `ath/docs/final/mathlib_pr_draft.md`, `ath/docs/final/pr/gaussSum_crt_description.md`,
  `ath/lean/PR_PLAN.md` (старая линия), `ath/docs/SWARM_HANDOFF_v2_20260908.md` §5г,
  `ath/research/zsigmondy_ab_recon.md`.
- Файлы-кандидаты (размеры/md5 — снимок 14.09):
  `gaussSum_crt.lean` (354; `4af446b621f496f714a1896763994cc0`),
  `dedekind_reciprocity.lean` (1108; `3b145fb9bfabe0941334d14e10191f24`),
  `bkh_formula.lean` (514; `2553825ef344c6f396a5292b8d270608`),
  `rotate_shift.lean` (331; `cb400084e11f3acb9ef5039eeb1d827f`),
  `midy_telescope.lean` (169; `4124ac390c323da17989964e231f6096`),
  `ath/lean/zsigmondy_bang_pilot.lean` (644; `2dfbd5b578fc40868e93b6ff048ed5d5`),
  `ath/lean/ramanujan_sums2.lean` (510; `b6a4589a3b6b994e74ea38716b368a7c`);
  источники: `octal_spike.lean`, `quad_generic.lean`, `dedekind_start.lean`,
  `bkh_formula.lean` (873), `rotate_shift.lean` (388), `x_alt_finset.lean`,
  `macmillan_minmax.lean`, `sum_digits_orbits.lean`, `orbit_*.lean`,
  `glue_l1_assembly.lean`, `x_13z_int.lean`, `x_alt_hminus.lean`, `k5p_final.lean`.
- Сверка mathlib — снапшот `@5aedf732b6987e8c26ab3c9ebc855314f82b045f` (8487 `.lean`);
  master-сверки PR1 (13.09) и PR2 (14.09); git-ноты — в `PR1_SUBMISSION.md` §2,
  `PR2_SUBMISSION.md` §2.

---

## 8. НУМЕРАЦИЯ (важно при ссылках)

- **Каноническая сквозная нумерация этого README (ред. PR-INDEX-2, 14.09):**
  PR1 `gaussSum_crt` → PR2 `dedekind_reciprocity` → PR3 `bkh_formula` →
  **PR4 `rotate_shift`** → **PR5 Zsigmondy/Bang** → **PR6 Midy/DFT-3** →
  **PR7 Рамануджан `c_q`**.
- **Соответствие с `ath/docs/PR4_CANDIDATES.md` (14.09):** там «PR4» = наш PR4;
  их «PR5 midy» = наш **PR6**; их «PR6 Рамануджан» = наш **PR7**. Сдвиг возник из-за
  добавления нового кандидата Zsigmondy/Bang (PR5) — пилот rc=0 от 14.09.
- **Не совпадает** со старой линией `ath/lean/PR_PLAN.md` (там PR-1 — квадратичные поля,
  PR-2 — мост Лежандра, PR-3 — сумма Дирихле, PR-4 — dr-леммы/отклонён). При ссылках
  всегда указывать документ-источник нумерации.
