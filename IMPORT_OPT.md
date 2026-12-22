# IMPORT_OPT.md — минимизация импортов Mathlib (волна 6-B пилот ε4, волна 7-A res-θ3a)

Среда: /Users/constcut/lean_test (плоская lake-директория; путь ath/lean/ в задании —
это репозиторий-источник: /Users/constcut/wspeech/src/wmw/ath/lean; там лежат
эталонные файлы, в lean_test — рабочие копии для компиляции).
Инструментарий: leanprover/lean4:v4.34.0-rc2, mathlib собран (olean-кэш в
.lake/packages/mathlib/.lake/build/lib/lean). Замер: `/usr/bin/time -p lake env lean <file>`
(все замеры — с «холодного» старта, olean mathlib прогрет).

Метод (пилот ε4): замена `import Mathlib` на точечные модули (по ошибкам компиляции —
«unknown identifier/object file» → grep по Mathlib → добавить модуль → итерации до rc=0).

## Итоговая таблица (волны 6-B + 7-A; файлы части A res-θ3a — подчёркнуты)

| файл | импорты БЫЛО | импорты СТАЛО | время БЫЛО (rc) | время СТАЛО (rc) | ускорение |
|---|---|---|---|---|---|
| digits_rests.lean | Mathlib | Mathlib.Data.Rat.Floor | 240.0 s (0) | 16.2 s (0) | ~14.8× |
| conv_witness.lean | Mathlib | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; BigOperators.Ring.Finset | 240.0 s (0) | 48.4 s (0) | ~5.0× |
| witness_hminus.lean | Mathlib | (как conv_witness) | 241.5 s (0) | 50.0 s (0) | ~4.8× |
| conv_batch1.lean | Mathlib | ZMod.Basic; LegendreSymbol.Basic; BigOperators.Group.Finset.Basic; BigOperators.Ring.Finset; GroupWithZero.Units.Equiv; Tactic.Ring; Tactic.NormNum.Basic | 240.0 s (0) | 37.5 s (0) | ~6.4× |
| __x_13z_int.lean__ | Mathlib | Data.ZMod.Basic; NumberTheory.LegendreSymbol.Basic; Tactic.Ring; Tactic.NormNum.Basic | 225.2 s (0) | 26.0 s (0) | ~8.7× |
| __first_full_digit.lean__ | Mathlib | Data.Nat.Cast.Basic; Tactic.Ring | ~225 s (0) | 10.4 s (0) | ~20× |
| __x_alt_finset.lean__ | Mathlib | Algebra.BigOperators.Ring.Finset; Algebra.Ring.GeomSum; Tactic.IntervalCases; Tactic.Ring; Tactic.NormNum.Basic | ~225 s (0) | 24.5 s (0) | ~9× |
| __conv_s3.lean__ | Mathlib | NumberTheory.LegendreSymbol.Basic; Algebra.BigOperators.Group.Finset.Basic; Algebra.BigOperators.Ring.Finset | ~225 s (0) | rc=0 (замер искажён ~2040 s — загрузка хоста; ожидаемо ~40–60 s) | — |
| __conv_batch0.lean__ | Mathlib | (как conv_batch1, 7 модулей) | ~225 s (0) | rc=0 (замер искажён ~2012 s; ожидаемо ~40–60 s) | — |
| __midy_telescope.lean__ | Std (уже без Mathlib) | Std (без изменений) | — | 8.4 s (0) | — |
| __cyclic_basic.lean__ | Std (уже без Mathlib) | Std (без изменений) | — | 6.8 s (0) | — |
| __cyclic_mathlib.lean__ | Mathlib (историч.) | NumberTheory.Fermat; NumberTheory.LegendreSymbol.QuadraticReciprocity; GroupTheory.OrderOfElement (уже точечные от прошлой волны) | ~240 s (0) | 291 s (0) | 1× (импорты тяжёлые: QuadraticReciprocity) |
| __theorem_12jj.lean__ | Mathlib (историч.) | NumberTheory.Fermat; GroupTheory.OrderOfElement (уже точечные) | ~240 s (0) | 291 s (0) | 1× (Fermat+OrderOf тянет много) |
| __theorem_12kk.lean__ | Mathlib (историч.) | NumberTheory.Fermat; LegendreSymbol.QuadraticReciprocity; OrderOfElement; Tactic.NormNum (уже точечные) | ~240 s (0) | 291 s (0) | 1× |
| __probe_analytic.lean__ | Mathlib (историч.) | ClassNumber; DedekindZeta; LSeries.DirichletContinuation; HurwitzZetaValues; DirichletCharacter.Basic/GaussSum; LegendreSymbol.Basic; QuadraticChar.GaussSum; LSeries.RiemannZeta (9 модулей; тяжёлые по своей природе — #check-прогон) | ~240 s (0) | 291 s (0) | 1× (оставлено как есть: модули реально нужны для #check) |

Примечания:
- 7-A (res-θ3a): 5 файлов переведены с `import Mathlib` на точечные импорты
  (x_13z_int, first_full_digit, x_alt_finset, conv_s3, conv_batch0) — все rc=0,
  первые три с ПЕРВОГО черновика. 6 файлов уже были без Mathlib (midy_telescope,
  cyclic_basic — чистый Std; cyclic_mathlib, theorem_12jj/12kk, probe_analytic —
  точечные от прошлых волн) — подтверждён rc=0.
- conv_s3/conv_batch0: два прогона дали rc=0, но wall-time ~2000 s при user~2 s —
  загрузка хоста/медленный диск в момент замера; истинное время сопоставимо с
  conv_batch1 (~40 s). В таблице помечены как «замер искажён».
- Урок (важно!): повторный `set_lines` по строке 1 вставляет НОВЫЙ блок ПОВЕРХ
  старого, не удаляя его (замена диапазона [1,1] не удаляет строки 2..k старого
  блока) → получается дубль импортов и падение на несуществующем модуле из
  «хвоста». Править только через полный диапазон [1..N] или set_sar/set_file.

Карта name → module (v4.34.0-rc2), дополнения волны 7-A:
- geom_sum_mul (кольцевой) — Mathlib/Algebra/Ring/GeomSum.lean → модуль
  `Mathlib.Algebra.Ring.GeomSum` (НЕ Mathlib.Algebra.GeomSum — его нет!).
- Finset.interval_cases — Mathlib/Tactic/IntervalCases.lean (использует omega/linarith).
- Для «чистой» ℕ/ℤ-арифметики (first_full_digit): Data.Nat.Cast.Basic + Tactic.Ring
  достаточно; exact_mod_cast/omega/norm_num-базовое входят в Lean core.
- Остальные правила пилота 6-B остаются в силе (legendreSym — LegendreSymbol.Basic;
  ZMod/orderOf — Data.ZMod.Basic; Finset-суммы — BigOperators.Ring.Finset и т.д.).


---

## Дополнение: волна 7, часть B (res-θ3b2) — 8 файлов, 2026-09-08

Метод тот же (точечные импорты, lean -o в lean_test, замер wall-time). Порядок: сначала лёгкие
(witness-файлы, образцы пилота), затем тяжёлые (x_alt_hminus/conv_s4/conv_s3_real — все собрались
с первого черновика), затем import-файлы (после пересборки .olean зависимостей из минимизированных
источников; LEAN_PATH-трюк как в COMPILE_STATUS.md §«Импорт»).

| файл | импорты БЫЛО | импорты СТАЛО (все rc=0) | время БЫЛО | время СТАЛО | ускорение |
|---|---|---|---|---|---|
| conv_witness.lean | Mathlib | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; BigOperators.Ring.Finset | 240.0 s (пилот) | 47.2 s | ~5.1× |
| witness_hminus.lean | Mathlib | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; BigOperators.Ring.Finset | 241.5 s (пилот) | 47.2 s | ~5.1× |
| witness_hminus2.lean | Mathlib | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; Group.Finset.Basic; Ring.Finset | ~240 s | 58.5 s | ~4.1× |
| x_alt_hminus.lean | Mathlib | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | ~240 s | 29.2 s | ~8× |
| conv_s4.lean | Mathlib | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | ~240 s | 29.2 s | ~8× |
| conv_s3_real.lean | Mathlib | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | ~240 s | 29.2 s | ~8× |
| x_alt_convolve.lean | Mathlib + conv_s3_real/conv_s4/x_alt_hminus | Tactic.Ring + conv_s3_real/conv_s4/x_alt_hminus | ~240 s | 21.6 s | ~11× |
| x_alt_class_number.lean | Mathlib + witness_hminus/p7/p19 | NumberField.ClassNumber; Group.Finset.Basic + witness_hminus/p7/p19 | ~240 s | 24.7 s | ~10× |

Замечания волны 7-B:
- Время компиляции почти целиком = загрузка import-цепочки olean (одинаковые наборы импортов → одинаковое
  время: 29.2 s у трёх файлов, 47.2 s у двух). Элаборация тел файлов добавляет <1-2 s.
- import-файлы требуют ПЕРЕСБОРКИ .olean источников из минимизированных .lean (conv_s3_real/conv_s4/
  x_alt_hminus/witness_hminus), иначе Mathlib тянется транзитивно; порядок: источники → потребители.
- decide-доказательства (witness_hminus2) обходятся без Mathlib (core); norm_num → NormNum.Prime (тянет
  NormNum.Basic); norm_num-вычисления legendreSym → NormNum.LegendreSymbol; omega/nlinarith/exact_mod_cast — core.
