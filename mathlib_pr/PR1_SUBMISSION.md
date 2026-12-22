# PR1_SUBMISSION.md — пошаговый runbook подачи PR №1 (`gaussSum_crt`) в mathlib4

> **Составлен:** 13.09.2026, субагент PR-PUSH-PREP (изолированная подзадача).
> **Предмет:** первый mathlib-PR проекта — CRT-мультипликативность гауссовых сумм
> (`gaussSum_crt` + форма со стандартным аддитивным характером).
> **Статус:** в mathlib **ничего не отправлено**; PR не открыт. Ниже — практическая процедура.
> **Сверено со свежим master** 13.09.2026 (raw.githubusercontent/API): `lean-toolchain`
> master = `leanprover/lean4:v4.34.0-rc2` — **совпадает с локальным тулчейном проекта**;
> все имена/леммы, используемые файлом, проверены по скачанным файлам master (см. §2).
> **Досверка 14.09.2026** (PR1-MASTER-SYNC, интернет; master HEAD `cf6bde11…`): все
> файлы-предпосылки PR1 байт-идентичны снапшоту @5aedf732, кроме `MulChar/Basic.lean`
> (+строка `@[macro_inline]` от 10.09 — API/имена не затронуты); CRT-версии по-прежнему
> нет, конкурирующих PR нет; точные шаги синхронизации и риск-лист — §2.1; отчёт —
> `ath/docs/PR1_MASTER_SYNC.md`.

---

## 0. TL;DR

| Пункт | Значение |
|---|---|
| **Место в mathlib** | **`Mathlib/NumberTheory/GaussSum/CRT.lean`** (новый файл; обоснование — §3) |
| Альтернативы | дописать в `Mathlib/NumberTheory/GaussSum.lean` (на master 403 строки); `MulChar.compMonoidHom` → `Mathlib/NumberTheory/MulChar/Basic.lean`; `AddChar.zmod_char_eq_iff` → `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean` |
| Файл | `ath/lean/mathlib_pr/gaussSum_crt.lean` — **354 строки**, md5 `4af446b621f496f714a1896763994cc0`, 18 деклараций (17 public + 1 private) |
| Проверки (13.09) | rc=0 / 0 warnings; 0 `sorry`/`axiom`; `#print axioms` обеих главных теорем = `[propext, Classical.choice, Quot.sound]`; строки ≤100 |
| Свежий master | 14.09: HEAD `cf6bde11…`; CRT-версии и наших новых имён там **нет** (интернет-перепроверка: все файлы-предпосылки байт-идентичны снапшоту, кроме +1 строки в `MulChar/Basic.lean`); `NeZero (m*n)` выводится (`instNeZeroNatHMul`) → гипотеза убрана |
| Блокеры подачи | (1) реальные `Authors` (сейчас плейсхолдер); (2) Zulip-консенсус; (3) полный прогон в свежем клоне (`build`/`lint`/`lint-style`/`mk_all`, `lake shake`); (4) политика AI mathlib |
| Оценка | ~0.5–1 день работы + 1–3 дня на ответ Zulip; календарное ревью 1–4 недели |

---

## 1. Состав PR

**Главные результаты:**
- `gaussSum_crt` — τ(χ₁⊗χ₂, ψ₁⊗ψ₂) = τ(χ₁,ψ₁)·τ(χ₂,ψ₂) для взаимно простых `m n`
  (цель — произвольное `CommRing R'`, квадратичность не нужна; `[NeZero m] [NeZero n]`);
- `gaussSum_crt_stdAddChar` — форма со стандартным аддитивным характером:
  τ(χ₁⊗χ₂, ζ_{mn}) = (χ₁⊗χ₂)(m+n) · τ(χ₁,ζ_m) · τ(χ₂,ζ_n).

**Сопутствующий API** (полный состав 18 деклараций — `PR_GAUSS_PREP.md` §3.1):
`MulChar.compMonoidHom` (+`_apply_coe` `[simp]`, `_apply_of_isUnit`, `_apply_of_not_isUnit`),
`MulChar.IsQuadratic.compMonoidHom`, `MulChar.IsQuadratic.mul`, `ZMod.crtFst`/`crtSnd`
(+`crtFst_natCast`/`crtSnd_natCast`), `AddChar.zmod_char_eq_iff`, `Nat.Coprime.add_mul`,
`ZMod.stdAddChar_one`, `ZMod.crtStdAddChar`, `ZMod.crtStdAddChar_eq_mulShift`
(private `ZMod.exp_arith`).

**Полировка PR-PUSH-PREP (13.09.2026), уже в файле:**
1. из сигнатур убрана **избыточная гипотеза `[NeZero (m * n)]`** (была в `gaussSum_crt`,
   `crtStdAddChar_eq_mulShift`, `gaussSum_crt_stdAddChar`): она выводится из
   `[NeZero m] [NeZero n]` через core-инстанс `instNeZeroNatHMul` (перепроверено Lean);
   файл заново rc=0, аксиомы те же;
2. docstring `MulChar.compMonoidHom` дополнен: он обобщает `MulChar.domRestrict`
   (появился в свежем master), частный случай субмоноида;
3. сверка со свежим master — см. §2.

---

## 2. Предполётная сверка со свежим master (13.09.2026; досверка 14.09.2026 — §2.1)

| Что | Результат на master |
|---|---|
| toolchain | `leanprover/lean4:v4.34.0-rc2` — идентичен пину проекта; расхождений синтаксиса/API быть не должно |
| `Mathlib/NumberTheory/GaussSum.lean` | остаётся **файлом** (403 строки); `chineseRemainder`/CRT — **0 совпадений** (новизна подтверждена) |
| `Mathlib/NumberTheory/MulChar/{Basic,Duality,Lemmas}.lean` | есть `ringHomComp` (композиция по цели) и `domRestrict` (субмоноид); композиции вдоль произвольного `f : R →* S` нет; имя `compMonoidHom` свободно |
| `Mathlib/Data/ZMod/Basic.lean` | `chineseRemainder` (:889), `unitOfCoprime` (:794), `natCast_zmod_val` (:205); `crtFst`/`crtSnd` нет |
| `Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean` | `stdAddChar` (:83), `stdAddChar_coe` (:86), `stdAddChar_apply`, `injective_stdAddChar`, `isPrimitive_stdAddChar`; `stdAddChar_one` нет |
| `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean` | `zmod_char_ne_one_iff` (:156) есть; `zmod_char_eq_iff` нет |
| `Nat.Coprime` | леммы переехали в `Mathlib/Data/Nat/GCD/Basic.lean`: `coprime_add_self_left` (:122), `coprime_self_add_left` (:126) — на месте; `Nat.coprime_mul_iff_right` — в ядре Lean (`Init/Data/Nat/Coprime.lean`, тот же тулчейн); имя `Nat.Coprime.add_mul` свободно |
| Леммы доказательства | `MulChar.ofUnitHom`, `ofUnitHom_coe`, `map_nonunit`, `coeToFun_mul`; `AddChar.mulShift_apply`, `compAddMonoidHom_apply`, `map_nsmul_eq_pow`; `gaussSum_mulShift` (`GaussSum.lean:76`) — все есть в master |
| «файл + папка одного имени» | **допустимо**: 118 прецедентов в master, напр. `Analysis/Convex/Strict.lean` + `Strict/Extreme.lean`; `Algebra/Exact.lean` + `Exact/Basic.lean` → `GaussSum/CRT.lean` рядом с `GaussSum.lean` легитимен |

**Вывод:** перенос должен собраться без правок; остаточный риск — только переименования
в master в промежутке до фактической подачи (низкий, тулчейн совпадает).

### 2.1. Досверка 14.09.2026 (интернет; шаги синхронизации и риск-лист)

**Что сделано.** GitHub REST API + raw.githubusercontent (без авторизации). Master HEAD —
`cf6bde11431e913de1d8804126d8006a7fb187c4` (14.09.2026 10:09 UTC; перепроверен повторным
запросом в конце сессии — не сдвинулся). Сверка по blob-SHA: `git hash-object` скачанного
файла == `sha` из `contents` API == blob из локального git-снапшота. Итог: **все
файлы-предпосылки байт-идентичны снапшоту @5aedf732**, исключение одно — `MulChar/Basic.lean`
(+1 строка `@[macro_inline]` перед `MulChar.instFunLike`, коммит `a5c1af9396da` от 10.09,
PR #43620; на API/имена не влияет). `lean-toolchain` master не менялся с 06.09
(`v4.34.0-rc2`). Папки `Mathlib/NumberTheory/GaussSum/` на master нет (HTTP 404); в
`Mathlib.lean` те же три GaussSum-модуля; `chineseRemainder` в `GaussSum.lean` — 0.
Открытых PR по теме нет; имена (`gaussSum_crt`, `crtFst`/`crtSnd`, `crtStdAddChar`,
`stdAddChar_one`, `zmod_char_eq_iff`, `IsQuadratic.mul`, `MulChar.compMonoidHom`) на master
не заняты. Полная таблица и SHA — `ath/docs/PR1_MASTER_SYNC.md`.

**Точные шаги синхронизации (перед подачей; ~10–15 мин).**

1. Master HEAD: `https://api.github.com/repos/leanprover-community/mathlib4/commits/master`.
2. Коммиты по нашим путям с даты последней сверки (пусто = файл не менялся):
   `https://api.github.com/repos/leanprover-community/mathlib4/commits?path=<PATH>&since=<дата>`
   для `<PATH>`: `Mathlib/NumberTheory/GaussSum` (префикс — ловит и возможную новую папку),
   `Mathlib/NumberTheory/MulChar`, `Mathlib/NumberTheory/DirichletCharacter/GaussSum.lean`,
   `Mathlib/Data/ZMod/Basic.lean`, `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`,
   `Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean`,
   `Mathlib/Data/Nat/GCD/Basic.lean`, `lean-toolchain`.
3. Если путь изменился — точечный разбор: скачать
   `https://raw.githubusercontent.com/leanprover-community/mathlib4/master/<PATH>` и сверить
   с `sha` из `https://api.github.com/repos/leanprover-community/mathlib4/contents/<PATH>`
   (`git hash-object скачанный_файл`; так 14.09 сверены все файлы).
4. Повторная проверка новизны на master (grep по свежему клону в шаге 6; ожидания 14.09):
   `chineseRemainder` в `GaussSum.lean` = 0; `crtFst`/`crtSnd`/`crtStdAddChar`/`stdAddChar_one`/
   `zmod_char_eq_iff`/`gaussSum_crt`/`IsQuadratic.mul` = 0; `compMonoidHom` — только
   `ContinuousMap.compMonoidHom'`.
5. Конкурирующие PR: `https://api.github.com/search/issues?q=repo:leanprover-community/mathlib4+GaussSum+in:title+type:pr`
   (+ `is:open gauss in:title type:pr`); при находке — Zulip до открытия PR.
6. Фактическая подача — свежий клон (§5): `git fetch upstream && git switch --create
   gauss-sum-crt upstream/master && lake exe cache get`; затем повторить шаг 4 локальным
   grep'ом в клоне и только потом копировать файл (§6) и гнать проверки (§7).

**Риск-лист (на 14.09.2026).**

| # | Риск | Оценка | Митигация |
|---|---|---|---|
| 1 | Кто-то уже добавил CRT-форму/наши имена в master к моменту подачи | низкая | шаги 1–5 перед подачей; при коллизии — сначала Zulip |
| 2 | Правки в `GaussSum.lean`/`MulChar` задели используемый API | низкая (за 8 дней — только `@[macro_inline]`) | шаги 2–3 + пересборка на свежем клоне (§7) |
| 3 | `@[macro_inline]` (10.09) влияет на компиляцию файла | нет (атрибут кодогенерации; API не менялся) | контрольная пересборка в свежем клоне |
| 4 | Бамп toolchain в master к подаче (сейчас `v4.34.0-rc2` = локальный) | средняя за недели | `elan`/`lake exe cache get`, полный прогон |
| 5 | Конфликт имён вне проверенных файлов (чужие коммиты за 8 дней) | очень низкая | шаг 4 по свежему клону; переименование — минуты |
| 6 | Процедурные пропуски (`mk_all`/`lint`/`shake` на свежем клоне) | процедурная | чек-лист §6–§7 |
| 7 | Организационные блокеры (Authors, AI-политика, Zulip) | — | §14 (пп. 1, 2, 4) |

---

## 3. Место файла — решение и обоснование

**Основной вариант: `Mathlib/NumberTheory/GaussSum/CRT.lean` (новый).**
- тема — гауссовы суммы; `GaussSum.lean` уже 403 строки и 6 секций, наш сюжет ~180 строк;
- наши импорты (`Data.ZMod.Basic`, `CircleAddChar`) не нужны всему `GaussSum.lean` —
  отдельный файл гигиеничнее для импорт-графа;
- прецеденты «файл+папка» есть (см. §2) — это не нарушение.

**Запасные варианты** (если Zulip/ревьюер возразит — перенос механический):
- дописать всё в `Mathlib/NumberTheory/GaussSum.lean` (добавив туда импорты
  `Mathlib.Data.ZMod.Basic`, `Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar`);
- `MulChar.compMonoidHom` (+леммы) перенести в `Mathlib/NumberTheory/MulChar/Basic.lean`
  рядом с `ringHomComp`/`domRestrict`; тогда `CRT.lean` его импортирует (можно разбить
  PR на два коммита);
- `AddChar.zmod_char_eq_iff` — в `LegendreSymbol/AddCharacter.lean` рядом с
  `zmod_char_ne_one_iff`.

---

## 4. Шаг 0 — Zulip (до открытия PR)

Канал `#mathlib4`: <https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4>.
⚠️ Политика mathlib (mid-2026): **писать в Zulip/GitHub с помощью LLM запрещено** —
каркас ниже переписать своими словами.

Каркас поста (EN, ~10 строк):

> Hi all, we have a machine-checked proof of CRT multiplicativity of Gauss sums:
> τ(χ₁ ⊗ χ₂, ψ₁ ⊗ ψ₂) = τ(χ₁, ψ₁) · τ(χ₂, ψ₂) for coprime moduli (no quadraticity
> needed), plus the standard-additive-character form with the extra factor (χ₁⊗χ₂)(m+n).
> It seems to be missing: no `chineseRemainder` occurs anywhere in
> `NumberTheory/GaussSum.lean` (checked on master today).
> We plan a new file `Mathlib/NumberTheory/GaussSum/CRT.lean` with supporting API:
> `MulChar.compMonoidHom` (domain-side pullback; generalizes the existing `domRestrict`),
> `ZMod.crtFst/crtSnd` (projections of `ZMod.chineseRemainder`), `ZMod.crtStdAddChar`.
> Questions: (1) is `MulChar.compMonoidHom` a good name, or would you prefer something
> else / a placement in `MulChar/Basic.lean`? (2) is the file placement fine?
> (3) should the `stdAddChar` form be included in the same PR? Thanks!

**Зафиксировать из ответа:** имя `compMonoidHom`; место файла; судьба stdAddChar-части;
нужна ли сразу общая форма `T ≃+* R × S`.

---

## 5. Шаг 1–2 — fork, clone, branch

```bash
# однократно
git clone https://github.com/<USERNAME>/mathlib4.git
cd mathlib4
git remote add upstream https://github.com/leanprover-community/mathlib4.git
lake exe cache get
```

```bash
# под каждую подачу (всегда — от свежего master!)
git fetch upstream
git switch --create gauss-sum-crt upstream/master
lake exe cache get        # oleans для нового ревижена
```

Требования: установлен elan/lake; аккаунт GitHub; CLA у mathlib нет.

---

## 6. Шаг 3 — файл в дереве mathlib

```bash
mkdir -p Mathlib/NumberTheory/GaussSum
cp /home/cc/src/wmw/ath/lean/mathlib_pr/gaussSum_crt.lean \
   Mathlib/NumberTheory/GaussSum/CRT.lean
```

⚠️ **Обязательно перед коммитом:**
1. **шапка**: `Copyright (c) 2026 <Real Name>` и `Authors: <Real Name>` — сейчас в файле
   плейсхолдер `WMW contributors` (блокер №1); mathlib требует реальных авторов, их же
   подхватит squash-коммит (co-authors — см. §8);
2. проверить module docstring (уже с `## Main definitions`/`## Main results`/`## References`);
3. ничего проектного в файле нет (0 вхождений префиксов — проверено).

```bash
lake exe mk_all    # добавит импорт Mathlib.NumberTheory.GaussSum.CRT в Mathlib.lean
```

---

## 7. Шаг 4 — локальные проверки

```bash
lake build Mathlib.NumberTheory.GaussSum.CRT
lake exe lint Mathlib.NumberTheory.GaussSum.CRT
lake shake --explain Mathlib.NumberTheory.GaussSum.CRT   # если цель-модуль не примется:
                                                         # долгий полный `lake shake --explain Mathlib`
lake exe lint-style
```

Ожидания: rc=0, без warnings; замечания lint — только мелочи по именам/докстрингам
(если появятся — поправить и перепроверить).

Аксиомы — временно дописать в конец файла, потом убрать:

```lean
#print axioms gaussSum_crt            -- [propext, Classical.choice, Quot.sound]
#print axioms gaussSum_crt_stdAddChar -- [propext, Classical.choice, Quot.sound]
```

У нас это уже воспроизведено локально на пине @5aedf732 (тулчейн тот же, что у master).

---

## 8. Шаг 5 — коммит и push

```bash
git add Mathlib/NumberTheory/GaussSum/CRT.lean Mathlib.lean
git commit -m "feat: multiplicativity of Gauss sums under CRT"
git push --set-upstream origin gauss-sum-crt
```

- заголовок **обязан** соответствовать commit-conventions (бот `check_pr_titles`):
  `<kind>(<scope>): <subject>`; kind — feat/fix/doc/style/refactor/test/chore/perf/ci;
  subject с маленькой буквы, без точки. Годятся:
  `feat: multiplicativity of Gauss sums under CRT` или
  `feat(NumberTheory/GaussSum): multiplicativity of Gauss sums under CRT`;
- несколько авторов: `git commit --author="..."` и/или trailer
  `Co-authored-by: Имя <email>` в конце сообщения (до `---`);
- `Moves:`/`Deletions:` не нужны (ничего не перемещаем/не удаляем).

---

## 9. Шаг 6 — открытие PR: поля GitHub-формы

На GitHub: «Compare & pull request»; база — **`leanprover-community/mathlib4:master`**,
head — `<USERNAME>/mathlib4:gauss-sum-crt`.

| Поле формы | Что вводить |
|---|---|
| Title | см. §8 (проверяется ботом; в драфтах проверка отключена) |
| Description | тело по шаблону `.github/PULL_REQUEST_TEMPLATE.md`: текст **над** `---` попадёт в squash-commit, **под** `---` — служебное для ревьюеров |
| depends on | у PR1 зависимостей нет (не заполнять) |
| Create draft pull request | ✅ рекомендуется для первого прохода (CI уже работает) |
| Reviewers/assignees | не трогать (очередь ревью — по меткам/бот) |
| Метки (комментарием в PR) | доступны автору: `awaiting-author`, `awaiting-zulip`, `WIP`, `easy`, `help-wanted`, `please-adopt`, `LLM-generated`, `t-*` |

**Готовый body (EN).** Верхняя часть (до строки `---`) — в commit message, вставлять целиком
в Description:

```markdown
This PR adds the multiplicativity of Gauss sums under the Chinese remainder theorem.
For coprime `m n`, pulling multiplicative characters `χ₁ : MulChar (ZMod m) R'`,
`χ₂ : MulChar (ZMod n) R'` and additive characters `ψ₁`, `ψ₂` back along the two
projections `ZMod (m * n) →+* ZMod m` and `ZMod (m * n) →+* ZMod n` of
`ZMod.chineseRemainder` and multiplying them gives characters of `ZMod (m * n)`, and
  τ(χ₁ ⊗ χ₂, ψ₁ ⊗ ψ₂) = τ(χ₁, ψ₁) * τ(χ₂, ψ₂).

Main results:
* `gaussSum_crt` — the identity above (arbitrary target ring, no assumption on the
  characters);
* `gaussSum_crt_stdAddChar` — the standard additive character form
  `τ(χ₁ ⊗ χ₂, ζ_{mn}) = (χ₁ ⊗ χ₂)(m + n) * τ(χ₁, ζ_m) * τ(χ₂, ζ_n)`, using that the CRT
  product of the standard characters is `ζ_{mn}` shifted by `m + n`.

Supporting API added in the same file:
* `MulChar.compMonoidHom` — pullback of a multiplicative character along a monoid
  homomorphism (Mathlib has `MulChar.ringHomComp`, which composes on the target only, and
  `domRestrict`, its submonoid special case; `AddChar.compAddMonoidHom` is the additive
  analogue);
* `MulChar.compMonoidHom_apply_coe`, `compMonoidHom_apply_of_isUnit`,
  `compMonoidHom_apply_of_not_isUnit`, `MulChar.IsQuadratic.compMonoidHom`,
  `MulChar.IsQuadratic.mul`;
* `ZMod.crtFst`, `ZMod.crtSnd` and their `natCast` lemmas;
* `ZMod.crtStdAddChar`, `ZMod.crtStdAddChar_eq_mulShift`, `ZMod.stdAddChar_one`,
  `Nat.Coprime.add_mul`, `AddChar.zmod_char_eq_iff`.

Motivation: this is the classical CRT decomposition of Gauss sums. Mathlib has the
single-modulus theory (`gaussSum`, `gaussSum_mulShift`, `gaussSum_sq`, …), but no CRT
form: `chineseRemainder` does not occur anywhere in `NumberTheory/GaussSum.lean`
(checked at the time of writing). The result reduces Gauss sums of composite modulus to
their factors, e.g. to compute τ(χ_{5p}) for odd primes p.

References: H. Iwaniec, E. Kowalski, Analytic Number Theory, AMS Colloquium
Publications 53, §3.1.

Provenance: standalone machine-checked development (0 sorry/axiom); ported and re-checked
on master (Lean v4.34.0-rc2); `#print axioms gaussSum_crt` =
[propext, Classical.choice, Quot.sound].

[AI disclosure: <заполнить, если применимо — см. §11>]

---
- [ ] depends on: (nothing)
- [ ] no `sorry`/`axiom`
- [ ] `lake build`, `lake exe lint`, `lake exe lint-style`, `lake exe mk_all`, `lake shake`
- [ ] title follows the commit conventions
```

Перед отправкой — вычитать своими словами (политика §11), заполнить/убрать AI-строку.

---

## 10. Шаг 7 — CI и очередь ревью

1. CI стартует автоматически; ориентир — зелёная галочка в PR. Для PR из форка идёт
   ограниченный прогон (`build_fork.yml`), полный CI — при мердже у мейнтейнеров.
2. Локально статус: `gh pr status`. Красный CI — исправить и запушить (коммит в PR).
3. После зелёного CI PR попадает в очередь ревью: <https://leanprover-community.github.io/queueboard/>.
   Хотите попросить ревью раньше — топик в Zulip-stream **PR reviews**.
4. Открытый PR = ветка заморожена; в `master` своего форка ничего больше не пушить.

---

## 11. Политика AI mathlib (mid-2026) — учесть обязательно

- Писать комментарии в GitHub/Zulip **с помощью LLM нельзя** — отвечать своими словами.
- Если существенная часть кода сгенерирована LLM — добавить в PR комментарий
  `LLM-generated` и **явно объяснить в описании PR**, что сгенерировано и как проверено.
- Автор должен понимать весь контент и обосновать проектные решения без ИИ; иначе PR
  может быть закрыт «без комментариев».
- Практика: до открытия PR обсудить материал в Zulip (§4); за PR закрепить живого
  участника, готового вести ревью-цикл.

---

## 12. Шаг 8 — ревью-цикл

Механика: ревьюер ставит `awaiting-author`; правки — новыми коммитами, ответы — в тредах,
«resolve conversation» по мере закрытия; когда всё готово — снять метку (`-awaiting-author`).
Чек-лист ревьюера (официальный гайд: Style / Documentation / Location / Improvements /
Library integration) и наши заготовки:

| Вопрос ревьюера | Заготовка ответа |
|---|---|
| Почему не общая форма `T ≃+* R × S`? | ZMod-форма — минимальная рабочая; обобщение готовы сделать в этом же PR или follow-up'ом |
| `MulChar.compMonoidHom` — имя? | симметрия с `AddChar.compAddMonoidHom`; обобщает `domRestrict`; готовы переименовать как скажут |
| `Nat.Coprime.add_mul` — имя? | удобно для dot-notation (`h.add_mul`); готовы переименовать/встроить по месту |
| Зачем `zmod_char_eq_iff`, есть `zmod_char_ne_one_iff`? | другая формулировка (равенство двух характеров ⇔ в 1) — нужна для `crtStdAddChar_eq_mulShift`; можем перенести в `AddCharacter.lean` |
| Не дубль ли `gaussSum_mul`? | `gaussSum_mul` — произведение характеров одного модуля; у нас CRT-произведение разных |
| Тесты? | отдельный test-файл не нужен (в mathlib обычно нет); по запросу добавим `example`/числовой пример |
| Откуда `m + n`? | `1/m + 1/n = (m+n)/(mn)` — сдвиг стандартного характера при CRT-произведении |
| Почему файл/папка? | см. §3 — легко переносим |

---

## 13. Шаг 9 — merge и после мерджа

- Мейнтейнер (или сам автор по делегированию `bors d+`) пишет `bors merge` / `bors r+` →
  PR уходит в merge queue (метки `ready-to-merge` → `bors-staging`); после постановки
  в очередь не пушить.
- После мерджа: обновить локальный master; **отдельной задачей** подрезать `ath/lean`:
  заменить локальные копии в `octal_spike.lean` (:39–:197) и `quad_generic.lean` (:466–:541)
  на импорт `Mathlib.NumberTheory.GaussSum.CRT`, перепроверить rc=0 потребителей,
  обновить `ath/lean/mathlib_pr/README.md`.

---

## 14. Что осталось до реальной подачи (оценка)

1. **Автор/шапка** — реальные имя и email в `Copyright`/`Authors`; кто подаёт (от владельца). *Блокер.*
2. **Zulip** — согласовать имя `compMonoidHom`, место файла, включение stdAddChar-формы (§4). 1–3 дня календарно.
3. **Свежий клон + полный прогон** — `lake exe cache get`, `lake build`, `lake exe lint`,
   `lake exe lint-style`, `lake exe mk_all`, `lake shake`; у нас локально прогнан только
   `lean` на пине @5aedf732. Master перепроверен 14.09 (интернет): файлы-предпосылки
   байт-идентичны снапшоту, кроме `MulChar/Basic.lean` (+`@[macro_inline]`, API не
   затронут); шаги повторной сверки — §2.1. ~0.5 дня.
4. **AI-политика** — решить раскрытие (метка `LLM-generated`), назначить отвечающего за ревью (§11).
5. Опционально, если попросят: общая форма `T ≃+* R × S` и перенос `compMonoidHom`
   в `MulChar/Basic.lean` (~0.5–1 день).

Итого: файл готов (правки внесены и перепроверены), runbook готов; до отправки — пункты 1–4.

---

## 15. Ссылки

- How to contribute (fork → PR → lifecycle): <https://leanprover-community.github.io/contribute/how-to-contribute.html>
- Commit style: <https://leanprover-community.github.io/contribute/commit.html>
- PR review guide: <https://leanprover-community.github.io/contribute/pr-review.html>
- Очередь ревью: <https://leanprover-community.github.io/queueboard/>
- Zulip: <https://leanprover.zulipchat.com/> (#mathlib4; stream PR reviews)
- Файлы master, использованные для сверки (fetch 13.09.2026): `Mathlib/NumberTheory/GaussSum.lean`,
  `Mathlib/NumberTheory/MulChar/{Basic,Lemmas,Duality}.lean`, `Mathlib/Data/ZMod/Basic.lean`,
  `Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean`,
  `Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean`, `Mathlib/Data/Nat/GCD/Basic.lean`,
  `lakefile.lean`, `.github/PULL_REQUEST_TEMPLATE.md`, `.github/workflows/check_pr_titles.yaml`,
  `.github/workflows/shake.yaml`.
- Внутренние: `ath/lean/mathlib_pr/gaussSum_crt.lean`, `ath/docs/PR_GAUSS_PREP.md`,
  `ath/docs/final/pr/gaussSum_crt_description.md`, `ath/lean/mathlib_pr/README.md`,
  `ath/docs/PR_PIPELINE.md`.
- Master-sync 14.09.2026: отчёт `ath/docs/PR1_MASTER_SYNC.md`; эндпойнты сверки —
  `https://api.github.com/repos/leanprover-community/mathlib4/commits?path=<PATH>&since=…`,
  `…/contents/<PATH>`, `…/git/ref/heads/master`; `raw.githubusercontent.com/…/master/<PATH>`.
