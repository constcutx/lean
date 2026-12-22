# Компиляция ath/lean/*.lean — статус

Отчёт: res-g3 (волна 2), прогон 2026-09-07 21:08–21:47 (два захода: полный + повтор упавших).
Скрипт: **ath/lean/compile_all.py** (запуск: `python3.10 ath/lean/compile_all.py`; per-file timeout 300 c по умолчанию,
переопределяется env `COMPILE_TIMEOUT`; в прогоне использован 420 из-за сильной конкуренции CPU — параллельно
работали ~10 субагентов). Среда: lean 4.34.0-rc2 (elan), lake, mathlib @ 5aedf732, полный olean-кэш mathlib.
Песочница компиляции: /Users/constcut/lean_test (файлы копируются туда, .lake/lakefile НЕ менялись).

## Импорт-механика: как получить .olean и включить import между нашими файлами

1. **`lean f.lean` (даже через `lake env`) НЕ создаёт .olean вообще** — olean пишется только при явном
   `-o out.olean` (подтверждено: `lake env lean t1.lean` → rc=0, t1.olean нет нигде; опция `-o/--o` в `lean --help`).
   Именно поэтому раньше `import` между файлами был невозможен.
2. `lake env lean -o f.olean f.lean` кладёт olean по указанному пути (например, рядом с исходником).
3. Для `import t1` каталог с `t1.olean` должен лежать в **LEAN_PATH**. `lake env` строит LEAN_PATH только из
   `.lake/packages/*/.lake/build/lib/lean`, `.lake/build/lib/lean` и sysroot-каталога lean — каталог исходников (cwd)
   туда НЕ входит, поэтому olean рядом с .lean «невидим» для `lake env lean`.
4. **Рабочий рецепт** (использован в compile_all.py): получить окружение командой `lake env /usr/bin/env`,
   в `LEAN_PATH` подставить ВПЕРЁД каталог с olean (lean_test), и запускать сам бинарь
   `lean -o <stem>.olean <stem>.lean`. Проверено end-to-end:
   * t1.lean (лемма, чистый Lean) → `-o t1.olean` → t2.lean с `import t1`, использующий лемму → **rc=0**;
   * t3.lean (`import Mathlib`) → `-o t3.olean` → t4.lean с `import Mathlib` + `import t3`, использующий теорему t3 → **rc=0**.
   ВАЖНО: декларации модуля t1 попадают в корневой namespace (доступны как `t1_const`, не `t1.t1_const`).
5. Альтернативы (НЕ применялись — не трогаем чужое/`.lake`): (a) зарегистрировать файлы как модули в lakefile.lean
   (`lean_lib`) и `lake build <Module>` — lake сам разложит olean в `.lake/build/lib/lean/`; (b) писать olean сразу
   в `.lake/build/lib/lean/` — он уже в LEAN_PATH. Оба варианта меняют lakefile/.lake и потому оставлены как опция.

## Результаты

Первый прогон: 18 файлов, 13 OK / 5 FAIL. Повтор 5 упавших через ~30 мин (после правок владельцев): 4 стали OK.

| файл | финальный статус | rc | время | примечание |
|---|---|---|---|---|
| conv_batch0.lean | OK | 0 | 116 s | 1-й прогон FAIL (310 s) — файл правился владельцем |
| conv_batch1.lean | OK | 0 | 146 s | 1-й прогон FAIL (270 s) — файл правился владельцем |
| conv_s3.lean | OK | 0 | 112 s | 1-й прогон FAIL (211 s) — файл правился владельцем |
| cyclic_basic.lean | OK | 0 | 3 s | import Std (без Mathlib) |
| cyclic_mathlib.lean | OK | 0 | 43 s | |
| digits_rests.lean | OK | 0 | 188 s | |
| first_full_digit.lean | OK | 0 | 204 s | |
| midy_telescope.lean | OK | 0 | 3 s | import Std (без Mathlib) |
| **probe_analytic.lean** | **FAIL** | 1 | 24–46 s | стабильная ошибка кода (файл не менялся с 20:03): `probe_analytic.lean:28:7 unknown identifier 'legendreSym'`; `:30:7 unknown constant 'DirichletCharacter.GaussSum'` |
| theorem_12jj.lean | OK | 0 | 9 s | |
| theorem_12kk.lean | OK | 0 | 4 s | |
| witness_hminus.lean | OK | 0 | 113 s | |
| witness_p19.lean | OK | 0 | 21 s | |
| witness_p23.lean | OK | 0 | 25 s | |
| witness_p7.lean | OK | 0 | 18 s | 1-й прогон FAIL (17 s): файл активно правился (5.9 → 19.4 КБ); повтор после правки OK, только linter-warnings |
| x_13z_int.lean | OK | 0 | 168 s | |
| x_alt_finset.lean | OK | 0 | 120 s | |
| x_alt_hminus.lean | OK | 0 | 112 s | файл вырос 7.4 → 14.6 КБ во время прогона; компилировалась версия 14.6 КБ (21:16) |

**Итого на 21:47: 17/18 OK; единственный стабильный FAIL — probe_analytic.lean** (ошибки имён в коде, не инфраструктура).

Оговорки:
* файлы conv_batch0/1, conv_s3, witness_p7, witness_p19/23, x_alt_hminus, digits_rests, witness_hminus, x_13z_int
  правились другими субагентами в ходе/вокруг прогона — статус в таблице соответствует версии на момент компиляции;
* olean-файлы всех rc=0 компиляций лежат рядом с исходниками: `/Users/constcut/lean_test/<name>.olean` — они пригодны
  для `import` (нужен lean_test в LEAN_PATH, см. выше);
* артефакты прогона: `ath/lean/compile_results.json` (перезаписывается каждым запуском скрипта).
