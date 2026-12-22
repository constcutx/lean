# x_alt_map.md — ИНТЕГРАЦИОННАЯ КАРТА сборки X_{T/2} = −(b+1)·h₋(p) (волна 4)

> Автор: res-γ6 (волна 4), 07.09.2026 ~22:20. READ-ONLY по .lean (карта, не код).
> Цель: точная схема сборки двух финальных файлов из СУЩЕСТВУЮЩИХ лемм
> (a) `x_alt_convolve.lean` — общая теорема X_{T/2} = −(b+1)·h₋(p);
> (b) `x_alt_class_number.lean` — свидетели X = −(b+1)·classNumber(ℚ(√−p)), p = 7/19/23.
> Состояние зафиксировано на 22:19; файлы волны 3 (conv_s3_real.lean, conv_s4.lean,
> witness_p7.lean) ещё могут меняться субагентами res-β1/β2/β3 — перед сборкой
> ПЕРЕПРОВЕРИТЬ сигнатуры и перекомпилировать источники (см. §4).

---

## 0. СВОДКА СОСТОЯНИЯ (что уже есть и чего не хватает)

**Цепочка S1→S6 (conv_plan.md §1) закрыта по шагам, кроме финальной сборки:**
- S1 (определение X) — def, `rfl`-шаг; X := Σ_{i<p−1} sgn(i)·d_i, d_i = (b·r_i)/p.
- S2 (13z: sgn i = (r_i/p)) — **готово** в трёх формах: `z13`/`z13_quadraticChar` (x_alt_hminus.lean,
  ns `XAltHminus`), Int-форма `a2_z13_int`/`a2_form` (x_13z_int.lean, ns `X13zInt`),
  плюс **локальная копия** `r3_z13` внутри conv_s3_real.lean (ConvS3Real).
- S3 (X = E): модель `s3_main` (conv_s3.lean, ConvS3, rc=0) + **КОНКРЕТИКА УЖЕ СДЕЛАНА**:
  conv_s3_real.lean (552 стр., ConvS3Real) доказывает `r3_longdiv` (H1), `r3_z13` (H2),
  `r3_bijection` (H3, сюръективность по мощности — NL9), и **финал `r3_main`** (L544):
  `r3_main (p b) [Fact p.Prime] (hp4 : p % 4 = 3) (hcop) (hord) : s3_X p (r3_d p b) = s3_E p b`.
- S4 (p·E = (b+1)·S) — **УЖЕ СДЕЛАН**: conv_s4.lean (495 стр., ConvS4):
  `s4_main` (L461, NL12, при χ(b)=−1) и `s4_main_of_order` (L490, гипотеза hord, hp7: 7≤p).
- S5 (целость p∣S) — **готово**: `a1_divisibility` (p≥5), `a1_hminus_int` (x_alt_hminus.lean).
- S6 (сборка) — частные свидетели `wh_main7/19/23` (witness_hminus.lean, rc=0);
  **общая теорема НЕ собрана** — это и есть `x_alt_convolve.lean` (§1a).
- classNumber-финалы (i)–(iii): p=7 ⏳ (witness_p7.lean: `sorry` на L557, discr/classNumber ещё нет);
  p=19/23: `integral_basis19/23`, `discr_K19` (L626) / `discr_K23` (L580) **уже готовы**
  (res-β4/β5), classNumber-лемм нет.

**ВАЖНОЕ НАБЛЮДЕНИЕ (экономит всю «тяжёлую» работу волны 4):** conv_s3_real.lean и
conv_s4.lean — самодостаточные файлы (import только Mathlib), оба уже содержат ФИНАЛЫ
своих шагов. Для общей теоремы остаётся написать только «клей»: 3 моста-равенства
между их определениями (s3_E = s4_E, s4_S = dirichletSum, dirichletSum = −p·hminus)
и две calc-цепочки (эскизы в §1a, ~100–200 строк нового кода, сложность 1–2).
Тяжёлые доказательства НЕ повторяются — файлы импортируются (import-механика
рабочая, COMPILE_STATUS.md §«Импорт»: `lean -o f.olean f.lean` + LEAN_PATH).

---

## 1. ЦЕЛЕВАЯ СТРУКТУРА

### 1a. `x_alt_convolve.lean` — ОБЩАЯ ТЕОРЕМА (эскиз)

Новый файл ath/lean/x_alt_convolve.lean (~150–250 строк), namespace `XAltConvolve`.
**Импорт-цепочка (вариант A, рекомендуется):**
```lean
import conv_s3_real    -- ConvS3Real:  r3_r, r3_d, s3_X, s3_E, r3_main (S3-реал, финал)
import conv_s4         -- ConvS4:      s4_E, s4_S, s4_main_of_order, s4_S_eq_range (S4, финал)
import x_alt_hminus    -- XAltHminus:  dirichletSum, hminus, a1_divisibility, a1_hminus_int (S5)
```
Все три источника импортируют только Mathlib и объявляют СВОИ namespace'ы —
пересечений имён нет; в x_alt_convolve использовать ПОЛНЫЕ имена (без `open`).

**Новые леммы-мосты (единственный новый код, сложность 1–2):**
```lean
-- B1: E в ConvS3Real = E в ConvS4 (обе = Σ_{x∈Icc 1 (p-1)} legendreSym p (x:ℤ) * ((b*x)/p : ℕ : ℤ))
theorem bridge_E (p b : ℕ) [Fact p.Prime] : ConvS3Real.s3_E p b = ConvS4.s4_E p b := by
  simp [ConvS3Real.s3_E, ConvS4.s4_E, ConvS4.s4_ls]   -- s4_ls — def-обёртка над legendreSym

-- B2: S в ConvS4 = dirichletSum в XAltHminus
--     (s4_S = Σ_{Icc}; s4_S_eq_range (L192) даёт Σ_{a∈range p} s4_ls p a * (a:ℤ) — это dirichletSum)
theorem bridge_S (p : ℕ) [Fact p.Prime] : ConvS4.s4_S p = XAltHminus.dirichletSum p := by
  rw [ConvS4.s4_S_eq_range]; rfl  -- unfold dirichletSum/s4_ls

-- B3: переписанный a1_hminus_int (L299): "dirichletSum p = -(p:ℤ) * hminus p" при p ≥ 5
theorem bridge_hminus (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p := by
  rcases XAltHminus.a1_hminus_int p hp5 with ⟨h, hh, hd⟩
  simpa [hh] using hd     -- a1_hminus_int: ∃ h, hminus p = h ∧ dirichletSum p = -(p:ℤ)*h
```

**Финальные теоремы (схема доказательства S1→S6 с указанием источника каждого шага):**
```lean
namespace XAltConvolve

-- S-форма (структурная, «публикуемая» версия conv_plan NL15):
theorem x_alt_convolve_sum (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
      = ((b + 1 : ℕ) : ℤ) * XAltHminus.dirichletSum p := by
  calc
    -- S1+S2+S3: X = E  ⟵ ConvS3Real.r3_main (внутри: r3_longdiv/r3_z13/r3_bijection)
    (p : ℤ) * ConvS3Real.s3_X p (ConvS3Real.r3_d p b)
        = (p : ℤ) * ConvS3Real.s3_E p b := by rw [ConvS3Real.r3_main p b hp4 hcop hord]
    -- мост: E(ConvS3Real) = E(ConvS4)
    _ = (p : ℤ) * ConvS4.s4_E p b := by rw [bridge_E p b]
    -- S4: p·E = (b+1)·S ⟵ ConvS4.s4_main_of_order (внутри: s4_term_floor_mod_eq = NL1,
    --     s4_second = NL11 eisenstein_perm, s4_ls_base_neg = NL5)
    _ = ((b + 1 : ℕ) : ℤ) * ConvS4.s4_S p := ConvS4.s4_main_of_order p b hp7 hcop hord
    -- мост: S(ConvS4) = dirichletSum(XAltHminus)
    _ = ((b + 1 : ℕ) : ℤ) * XAltHminus.dirichletSum p := by rw [bridge_S p]

-- h₋-форма (ЦЕЛЬ: X_{T/2} = −(b+1)·h₋(p)):
theorem x_alt_convolve (p b : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (hp4 : p % 4 = 3)
    (hcop : Nat.Coprime b p) (hord : orderOf (b : ZMod p) = p - 1) :
    ConvS3Real.s3_X p (ConvS3Real.r3_d p b) = -((b + 1 : ℕ) : ℤ) * XAltHminus.hminus p := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : p.Prime))
  have hds : XAltHminus.dirichletSum p = -(p : ℤ) * XAltHminus.hminus p :=
    bridge_hminus p (by omega : 5 ≤ p)            -- S5: целость p∣S (a1_hminus_int)
  -- берём x_alt_convolve_sum, подставляем hds, приводим к (p:ℤ)·X = (p:ℤ)·(−(b+1)·hminus),
  -- сокращаем на (p:ℤ) ≠ 0:
  have hX := x_alt_convolve_sum p b hp7 hp4 hcop hord
  -- шаги: rw [hds] at hX;  ring_nf at hX  (нужен факт ((b+1:ℕ):ℤ) = (b:ℤ)+1 — Nat.cast_add);
  -- затем exact mul_left_cancel₀ hpz hX'
```
Комментарии к схеме:
- Гипотезы финала — ровно те, что уже в сигнатурах источников: `hp4 : p % 4 = 3` (нужна
  r3_z13/13z), `hp7 : 7 ≤ p` (нужна s4_ls_base_neg: (p−1) ∤ p/2), `hcop`, `hord`. Ни одной
  новой гипотезы вводить не нужно; `hp7` влечёт `5 ≤ p` для S5.
- X записан как `ConvS3Real.s3_X p (ConvS3Real.r3_d p b)`, где `r3_d p b i = (b·r3_r p b i)/p`,
  `r3_r p b i = (b^i) % p` (комментарий conv_s3_real.lean L540–541) — это в точности
  знакопеременная сумма цифр полного периода T = p−1.
- Ссылки на файлы/шаги: S1 — def (conv_s3_real.lean s3_X/s3_digit_div); S2 — `r3_z13`
  (conv_s3_real.lean, копия a2_form из x_13z_int.lean / z13 из x_alt_hminus.lean);
  S3 — `r3_main` (conv_s3_real.lean); S4 — `s4_main_of_order` (conv_s4.lean);
  S5 — `a1_hminus_int`/`a1_divisibility` (x_alt_hminus.lean); S6 — сборка выше.

**Что придётся СКОПИРОВАТЬ / как организовать импорт (если вариант A не заработает):**
Вариант A требует .olean источников в LEAN_PATH:
```
# рецепт COMPILE_STATUS.md §«Импорт» (проверен end-to-end):
lake env /usr/bin/env          # получить окружение
# LEAN_PATH := <каталог с olean> + существующий LEAN_PATH
lean -o conv_s3_real.olean conv_s3_real.lean
lean -o conv_s4.olean          conv_s4.lean
lean -o x_alt_hminus.olean     x_alt_hminus.lean     # ОБЯЗАТЕЛЬНО перекомпилировать:
                                                      # olean 21:16 мог устареть
lean -o x_alt_convolve.olean   x_alt_convolve.lean
```
Вариант B (страховка, если импорт/олеаны будут мешать): сделать x_alt_convolve.lean
самодостаточным — физически скопировать в него блок ConvS3Real (r3_* + a2-копии + s3-модель,
~420 строк) и блок ConvS4 (s4_*, ~450 строк) и XAltHminus.a1_* (~60 строк) под единым
namespace с префиксом `xc_`. Все доказательства уже написаны — копирование без переписывания,
но файл раздуется до ~1100 строк и будет дублировать источники (двойная поддержка).
**Рекомендация: вариант A; вариант B — только при сбое импорт-механики.**

### 1b. `x_alt_class_number.lean` — СВИДЕТЕЛИ с classNumber (эскиз)

Новый файл ath/lean/x_alt_class_number.lean (~80–120 строк), namespace `XAltClassNumber`.
**Импорт-цепочка:**
```lean
import witness_hminus    -- WitnessHminus: wh_d7/19/23, wh_sgn, wh_main7/19/23, wh_hminus7/19/23
import witness_p7        -- WitnessP7:  K7,  integral_basis,  + (i): classNumber K7  = 1   ⏳
import witness_p19       -- WitnessP19: K19, integral_basis19, discr_K19  + (ii): classNumber K19 = 1  ⏳
import witness_p23       -- WitnessP23: K23, integral_basis23, discr_K23  + (iii): classNumber K23 = 3 ⏳
```
**Схема (p = 7; p = 19/23 — по образцу, с wh_main19/23 и wh_hminus19/23):**
```lean
-- мост h₋-значение ↔ classNumber (для каждого p свой; через равенство числу, БЕЗ общей
-- теоремы h₋(p)=h(−p)) — поставляется пунктами (i)–(iii):
--   witness_class7  : NumberField.classNumber WitnessP7.K7 = 1     [из (i)]
--   witness_class19 : NumberField.classNumber WitnessP19.K19 = 1   [из (ii)]
--   witness_class23 : NumberField.classNumber WitnessP23.K23 = 3   [из (iii)]

theorem class7_witness :
    (∑ i ∈ Finset.range 6, (WitnessHminus.wh_d7 i : ℤ) * WitnessHminus.wh_sgn i)
      = -((10 + 1 : ℕ) : ℤ) * (NumberField.classNumber WitnessP7.K7 : ℤ) := by
  rw [WitnessHminus.wh_main7]     -- X = -11 * wh_hminus 7   (witness_hminus.lean, rc=0)
  rw [WitnessHminus.wh_hminus7]   -- wh_hminus 7 = 1         (norm_num-свидетель)
  rw [witness_class7]             -- classNumber K7 = 1      (пункт (i))
  norm_num
-- аналогично: class19_witness (X = -11 * classNumber K19), class23_witness (X = -33 * classNumber K23)
```
Что нужно от волны 3/4 (входы (i)–(iii), все НЕ готовы на 22:19; см. LEAN_TODO §4.2):
- **(i) p = 7**: убрать `sorry` (witness_p7.lean L557, `linIndep_Z_coe` — res-β1 в процессе);
  доказать `discr K7 = −7` (в p19/p23 такие леммы УЖЕ есть — `discr_K19`/`discr_K23`,
  образец готов; p7 отстал); оформить `instance : NumberField K7` (K7 = AdjoinRoot f7 —
  поле над ℚ с finrank 2; `CharZero` выводится, конечномерность из finrank_K7/
  PowerBasis); затем 7 < π² → `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`
  → `classNumber_eq_one_iff` → classNumber K7 = 1.
- **(ii) p = 19**: classNumber K19 = 1 (Minkowski-перебор: ⌊M⌋₊ = 2, p = 2 инертен
  при −19 ≡ 5 (mod 8); входы integral_basis19/discr_K19 готовы). Сложность 4, риск С–В.
- **(iii) p = 23**: classNumber K23 = 3 (расщепление (2), порядок класса 3). Сложность 5,
  риск В. Правило остановки: если застрянет — публиковать x_alt_class_number для p = 7/19.
- Замечание: x_alt_class_number можно писать каркасом сразу (теоремы class7/19/23_witness
  с гипотезами-леммами witness_class7/19/23 как параметрами), а сами witness_class*
  добавить по готовности (i)–(iii) — тогда файл собирается независимо от скорости (iii).

---

## 2. КАРТА ЗАВИСИМОСТЕЙ (лемма → файл/namespace → куда нужна)

| Лемма / блок | Файл (namespace) | Суть | Куда нужна |
|---|---|---|---|
| `sgn`, `sgn_*`, `sum_sgn_two_mul` | x_alt_finset.lean **(без ns!)** | (−1)^i в ℤ | эталон знака; в сборку НЕ импортируется (везде свои копии: s3_sgn, wh_sgn, a2_sgn) |
| `midy_reduce_k1` | x_alt_finset.lean (без ns) | редукция к полупериоду (Миди) | контрольный путь (Alt1); в основной сборке НЕ нужен (заменён 13z-путём) |
| `midy_telescope`, `x_alt_p7`, `x_alt_p7_class_number` | x_alt_finset.lean (без ns) | T≡0 mod 4; первый свидетель p=7 | история/эталон; НЕ импортируются |
| `dirichletSum`, `hminus` | x_alt_hminus.lean (XAltHminus) | S(p), h₋(p) := −S(p)/p | x_alt_convolve (B2/B3, финал); class-файл (эталон) |
| `z13`, `z13_quadraticChar` | x_alt_hminus.lean (XAltHminus) | 13z (ZMod-форма) | вход res-a2 (не прямой импорт в сборку) |
| `a1_sum_range_zmod`, `a1_char_sum_mul_zero`, `a1_sum_char_zero`, `a1_dirichletSum_zmod_zero`, `a1_divisibility`, `a1_hminus_int` | x_alt_hminus.lean (XAltHminus) | S5: целость p∣S, p ≥ 5 | x_alt_convolve: B3/`bridge_hminus` (h₋-форма) |
| `a2_z13_int`, `a2_form`, `a2_sgn_*` | x_13z_int.lean (X13zInt) | Int-13z: sgn i = (r_i/p) | источник для ConvS3Real.r3_z13 (там ЛОКАЛЬНАЯ копия — импорт не нужен) |
| `dr_*` (15 лемм) | digits_rests.lean (DigitsRests) | арифметика цифр/остатков: dr_mul_div_eq_sub_mod_int (=NL1), dr_mod_lt, dr_mod_ne_zero_of_not_dvd (NL7) | кирпичи для conv_s3_real/conv_s4 (скопированы/переписаны) |
| `cb0_term_floor_mod_eq`, `cb0_ls_mod_nat`, `cb0_ls_zero`, `cb0_sum_Icc_eq_range` | conv_batch0.lean (ConvBatch0) | NL1, NL3, NL2-мост | копии в conv_s4 (s4_term_floor_mod_eq и др.) |
| `cb1_*` мосты range↔Icc, `cb1_ls_base_neg` (NL5), `cb1_residue_injOn` (NL8), `cb1_mul_left_bijective`, `cb1_zmod_pow_inj` | conv_batch1.lean (ConvBatch1) | NL2, NL5, NL8, биекции ZMod | копии: NL5 → s4_ls_base_neg (conv_s4); NL8/биекции → r3_* (conv_s3_real) |
| `s3_main`, `s3_sum_bij_rests`, `s3_main_mul_comm`, `s3_X`, `s3_E` | conv_s3.lean (ConvS3) | S3 в модели H1–H3 (обход B) | модель для conv_s3_real (там копия в ConvS3Real) |
| `r3_r`, `r3_d`, `r3_longdiv` (H1), `r3_z13` (H2), `r3_bijection` (H3), `r3_injOn`, `r3_surj_mem`, **`r3_main`** | conv_s3_real.lean (ConvS3Real) | **S3-реал ФИНАЛ: s3_X p (r3_d p b) = s3_E p b** (hp4, hcop, hord) | **import в x_alt_convolve** (S3) |
| `s4_E`, `s4_S`, `s4_term_floor_mod_eq` (NL1), `s4_second` (NL11 eisenstein_perm), `s4_ls_base_neg` (NL5), `s4_S_eq_range`, **`s4_main`**, **`s4_main_of_order`** | conv_s4.lean (ConvS4) | **S4 ФИНАЛ: (p:ℤ)·E = (b+1:ℕ:ℤ)·S** (s4_main_of_order: hp7, hcop, hord) | **import в x_alt_convolve** (S4) |
| `wh_d7/19/23`, `wh_sgn`, `wh_sum7/19/23`, `wh_dirichletSum7/19/23`, `wh_hminus7/19/23`, **`wh_main7/19/23`** | witness_hminus.lean (WitnessHminus) | численные свидетели h₋: X = −11·hminus(p) | **import в x_alt_class_number** |
| `K7`, `omega`, `integral_basis`, `linIndep_*` ⏳(sorry L557), ⏳discr, ⏳classNumber | witness_p7.lean (WitnessP7) | поле ℚ(√−7), 𝓞 = ℤ[ω] | x_alt_class_number (p=7), пункт (i) |
| `K19`, `integral_basis19`, `discr_K19` ✅ | witness_p19.lean (WitnessP19) | поле ℚ(√−19), 𝓞, discr=−19 | x_alt_class_number (p=19), пункт (ii) |
| `K23`, `integral_basis23`, `discr_K23` ✅ | witness_p23.lean (WitnessP23) | поле ℚ(√−23), 𝓞, discr=−23 | x_alt_class_number (p=23), пункт (iii) |
| (mathlib) `NumberField.classNumber`, `classNumber_eq_one_iff`, `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`, `Algebra.discr` | Mathlib.NumberTheory.NumberField.ClassNumber / Discriminant | число классов, Минковский | пункты (i)–(iii), импорты уже есть в witness_p7 |

Цепочка «главного пути» (без альтернатив):
`digits_rests/batch0/batch1 (кирпичи)` → `conv_s3_real (S3) + conv_s4 (S4) + x_alt_hminus (S5)`
→ **x_alt_convolve (S6, общая)**; параллельно `witness_p7/p19/p23 (i–iii)` + `witness_hminus`
→ **x_alt_class_number (свидетели)**.

---

## 3. КОНФЛИКТЫ ИМЁН ПРИ ОБЪЕДИНЕНИИ

### 3.1 Файлы БЕЗ namespace (все имена — в корневом namespace!)
Собрано скриптом (grep по `^(def|lemma|theorem|abbrev|instance|namespace)`):
- **x_alt_finset.lean**: `sgn`, `sgn_zero`, `sgn_two_mul`, `sgn_two_mul_add_one`,
  `sgn_add_two_mul`, `sgn_add_one`, `sgn_add_two_mul_add_one`, `midy_reduce_k1`, `d7`,
  `x_alt_p7`, `midy_p7_hcomp`, `x_alt_p7_class_number`, `sum_sgn_two_mul`, `midy_telescope`.
- **midy_telescope.lean**: `sgn`, `sgn_even`, `sgn_odd`, `sgn_add_two_mul`, `sgn_two_mul`,
  `sgn_two_mul_add_one`, `midy_pair`, `midy_telescope_pair_sum`, `sgn_sum_2k`, `sgn_sum_4k`.
- **cyclic_basic.lean**: `cyclic_mul`, `cyclic_mul_comm`, `mul_div_kp`, `cyclic_mul_kp`,
  `casting_out`, `pow10_pos`, `cyclic_plus_one`, `cast_base`, `cast_any`, `cast_pow`,
  `cyclic_unique`, `cyclic_eq_mod`, `pow_mod_one_weak`, `expand_full`,
  `cast_any_from_expand`, `cyclic_pred_mod`, `cycle_full`, `pow_add_mod`,
  `shift_periodic`, `mul_mod_left`, `shift_comp`, `expand_qr`, `mul_kR`, `quotient_eq`,
  `complement_mod`, `complement_any`, `mul_lt_mul_of_pos`.
- **cyclic_mathlib.lean**: `fermat10`, `orderOf_10_dvd`, `legendre10_sq`,
  `dvd_div_iff_sym`, `theorem_I`.
- **theorem_12jj.lean**: `primitive_root_not_square`, `ten_ne_zero`, `full10_12jj`.
- **theorem_12kk.lean**: `ten_ne_zero`, `theorem_I`, `even_k_iff_legendre_one`.
- **first_full_digit.lean**: `first_full_digit`. (probe_analytic.lean — НЕ компилируется, вне игры.)

**Реальные дубли при импорте двух таких файлов одновременно (ошибка «already declared»):**
| Имя | Файл 1 | Файл 2 |
|---|---|---|
| `sgn`, `sgn_two_mul`, `sgn_two_mul_add_one`, `sgn_add_two_mul` | x_alt_finset.lean | midy_telescope.lean |
| `ten_ne_zero` | theorem_12jj.lean | theorem_12kk.lean |
| `theorem_I` | cyclic_mathlib.lean | theorem_12kk.lean |

**План разрешения:** в сборку волны 4 эти файлы НЕ импортируются (x_alt_convolve и
x_alt_class_number строятся на namespace-файлах conv_s3_real/conv_s4/x_alt_hminus/
witness_hminus/witness_p*). Если в будущем понадобится импортировать x_alt_finset.lean
или midy_telescope.lean — обернуть содержимое в namespace (`XAltFinset`, `MidyTelescope`)
или переименовать коллизии (`sgn` → `af_sgn` и т.п.); делать это ТОЛЬКО владельцу файла,
не в интеграционном файле.

### 3.2 «Квази-дубли» — одинаковые имена в РАЗНЫХ namespace (НЕ конфликт, но осторожность)
| Группа имён | Где определены | Статус |
|---|---|---|
| `s3_sgn`, `s3_X`, `s3_E`, `s3_longdiv`, `s3_z13`, `s3_bijection`, `s3_main`, … | ConvS3 (conv_s3.lean) И ConvS3Real (conv_s3_real.lean) — полные копии | разные имена (`ConvS3.s3_main` vs `ConvS3Real.s3_main`) — импорт обоих файлов допустим; НЕ делать `open ConvS3` + `open ConvS3Real` одновременно (неоднозначность) |
| `a2_sgn`, `a2_z13_int`, `a2_form`, `a2_pow_half_eq_neg_one`, … | X13zInt (x_13z_int.lean) И копии в ConvS3Real | то же; в x_alt_convolve импортируется только conv_s3_real — неоднозначности нет |
| `rat_integer_of_isIntegral`, `isIntegral_rat_of_alg`, `int_of_isIntegral_rat`, `isIntegral_int_rat`, `int_elem`, `alg_rat_int`, `coord_two`, `smul_coord_alg`, `coord_sq_*`, … | WitnessP7, WitnessP19, WitnessP23 | отдельные namespace — ок; импорт всех трёх в x_alt_class_number безопасен при полных именах |
| `integral_basis` (p7, без суффикса) vs `integral_basis19`/`integral_basis23` | WitnessP7 / P19 / P23 | ок (разные имена в разных ns); если p19/p23 захотят переименовать в единый стиль — только владельцы |

### 3.3 instance-конфликты
- WitnessHminus: `instPrime7/19/23 : Fact (Nat.Prime 7/19/23)` — уникальны, полезны для
  вычисления legendreSym в x_alt_class_number.
- WitnessP7: `instance : Fact (Irreducible f7)` (L57); p19/p23 — аналогичные для f19/f23
  (разные типы — не конфликтуют). Совместный импорт witness_hminus + witness_p7/p19/p23
  instance-коллизий не создаёт.
- ⚠️ ВНИМАНИЕ: если пункты (i)–(iii) будут оформлять `instance : NumberField K7/K19/K23` —
  в witness_p7/p19/p23 (по одному на файл), при импорте всех трёх проблем нет (разные типы).

---

## 4. ПОРЯДОК СБОРКИ (рекомендация)

1. **Дождаться фиксации волны 3**: conv_s3_real.lean (r3_main, без sorry), conv_s4.lean
   (s4_main_of_order, без sorry), witness_p19/p23.lean rc=0. Для p=7 — res-β1 должен снять
   `sorry` L557 (linIndep_Z_coe). Перепроверить сигнатуры `r3_main`, `s4_main_of_order`
   (они могут слегка поменяться у владельцев).
2. **Пункты (i)–(iii)** (classNumber p=7/19/23) — в witness_p7/p19/p23 (или отдельными
   файлами-продолжениями, если владельцы решат; тогда обновить импорты в §1b).
   Порядок: (i) p=7 → (ii) p=19 → (iii) p=23 (риск В; стоп-правило: публиковать 7/19).
3. **Скомпилировать источники в .olean** (рецепт COMPILE_STATUS.md §«Импорт»;
   каталог olean в начале LEAN_PATH; перекомпилировать ВСЕ, включая x_alt_hminus.olean
   — его версия на диске от 21:16 могла устареть):
   `lean -o x_alt_hminus.olean x_alt_hminus.lean`, затем
   `lean -o conv_s3_real.olean conv_s3_real.lean`, `lean -o conv_s4.olean conv_s4.lean`,
   `lean -o witness_hminus.olean witness_hminus.lean`,
   `lean -o witness_p7.olean witness_p7.lean` (и p19/p23).
   Порядок важен только для файлов с импортами: источники раньше потребителей.
4. **x_alt_convolve.lean**: импорты conv_s3_real/conv_s4/x_alt_hminus; мосты bridge_E/S/hminus;
   теоремы x_alt_convolve_sum и x_alt_convolve (эскиз §1a). Компиляция `lean -o`.
   Если импорт-механика сбоит — вариант B (самодостаточная склейка, §1a).
5. **x_alt_class_number.lean**: импорты witness_hminus/witness_p7/p19/p23; теоремы
   class7/19/23_witness (§1b). Можно писать каркасом сразу, witness_class* — по готовности (i)–(iii).
6. **Финал**: прогнать `python3.10 ath/lean/compile_all.py` (обновит compile_results.json),
   обновить COMPILE_STATUS.md, LEAN_TODO.md §0/§4.1 (статусы NL15/S6/фаза 3/4), lean_setup.md
   (счётчик теорем), память роя. Без git-коммитов (фиксирует родитель).

**Риски сборки:** (а) устаревшие .olean (всегда перекомпилировать перед потребителем);
(б) «утечка» изменений сигнатур волны 3 (перепроверить r3_main/s4_main_of_order в момент
сборки); (в) p=23 classNumber (iii) — самый рискованный пункт, стоп-правило из LEAN_TODO §4.2;
(г) в x_alt_convolve не использовать `open ConvS3`/`open ConvS4`/`open ConvS3Real` вместе —
только полные имена.

---

## РЕЗЮМЕ

- **Главный вывод:** тяжёлая часть волны 4 уже сделана волной 3 — conv_s3_real.lean
  (`r3_main`, S3-реал) и conv_s4.lean (`s4_main_of_order`, S4/NL12) содержат ФИНАЛЫ шагов;
  общая теорема x_alt_convolve собирается из них + x_alt_hminus (S5) тремя леммами-мостами
  (s3_E = s4_E; s4_S = dirichletSum; dirichletSum = −p·hminus) и двумя calc-цепочками
  (~100–200 строк нового кода, сложность 1–2). Копировать тяжёлые доказательства НЕ нужно.
- **Свидетели x_alt_class_number**: цепочка wh_main (X = −11·hminus) + wh_hminus = n +
  classNumber K = n (rw-цепочки, ~5 строк на p). Блокеры — пункты (i)–(iii) LEAN_TODO §4.2:
  p=7 (снять sorry L557, discr, classNumber=1), p=19 (входы discr_K19 готовы), p=23 (риск В;
  стоп-правило — публиковать 7/19).
- **Конфликты имён:** в сборке участвуют ТОЛЬКО namespace-файлы (ConvS3Real, ConvS4,
  XAltHminus, WitnessHminus, WitnessP7/19/23) — пересечений нет. Реальные дубли живут в
  файлах БЕЗ namespace (x_alt_finset ↔ midy_telescope: sgn/sgn_two_mul/sgn_two_mul_add_one/
  sgn_add_two_mul; theorem_12jj ↔ theorem_12kk: ten_ne_zero; cyclic_mathlib ↔ theorem_12kk:
  theorem_I) — они в сборку не входят; при будущем импорте — обернуть в namespace.
  «Квази-дубли» (ConvS3↔ConvS3Real, X13zInt↔ConvS3Real-копии, одинаковые имена в
  WitnessP7/19/23) — разные namespace, не конфликтуют; правило: полные имена, без совместного open.
- **Порядок сборки:** фиксация волны 3 → (i) p=7 → (ii) p=19 → (iii) p=23 →
  перекомпиляция источников с `-o` в LEAN_PATH → x_alt_convolve.lean → x_alt_class_number.lean
  → compile_all.py + обновление статусных md.
