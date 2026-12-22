# LINTER_CLEAN.md — чистка linter-warnings (res-ε3, волна 6-B)

Дата: 2026-09-07. Среда компиляции: /Users/constcut/lean_test (`lake env lean <file>`, копия файла).
Правки вносились в `ath/lean/`, копия синхронизирована в `/Users/constcut/lean_test/`.

## Итог по файлам: warnings до → после, rc

| Файл | Warnings до | Правки | Warnings после | rc |
|---|---|---|---|---|
| conv_witness.lean | 0 | — | 0 | 0 |
| conv_batch0.lean | 0 | — | 0 | 0 |
| digits_rests.lean | 0 | — | 0 | 0 |
| x_13z_int.lean | 0 | — (в файле уже стоит `set_option linter.style.haveILetI false`) | 0 | 0 |
| conv_batch1.lean | 0 | — | 0 | 0 |
| conv_s3.lean | 0 | — | 0 | 0 |
| conv_s3_real.lean | 0 | — | 0 | 0 |
| conv_s4.lean | 1 | удалена строка `haveI : NeZero p := ⟨ne_of_gt hp0⟩` (s4_phi_surj, ~стр. 309): `NeZero p` выводится глобально из `[Fact p.Prime]` (проверено probe-файлом `probe_inst.lean`), локальный haveI был лишним | 0 | 0 |
| x_alt_hminus.lean | 3 | (1) удалена `letI : NeZero p := ...` в `a1_sum_char_zero` (~стр. 251); (2) `simpa [Int.cast_mul] using (map_sum ...)` → `simp [Int.cast_mul]` в `a1_dirichletSum_zmod_zero` (~стр. 274, совет linter.unnecessarySimpa); (3) удалена `letI : NeZero p := ...` в `a1_dirichletSum_zmod_zero` (~стр. 284) | 0 | 0 |

Итого: 9 файлов, warnings 4 → 0, все rc = 0. Каждый файл компилировался до и после правок.

## Типы найденных warnings
- `linter.style.haveILetI` (4 шт.: 1× haveI, 2× letI в conv_s4/x_alt_hminus): цель — proposition,
  локальные инстансы `NeZero p` дублировали глобальный вывод из `[Fact p.Prime]` → строки просто удалены
  (проверено probe: `example (p : ℕ) [Fact p.Prime] : NeZero p := by infer_instance` — rc=0).
- `linter.unnecessarySimpa` (1 шт.: x_alt_hminus): `simpa [Int.cast_mul] using (map_sum ...)` →
  `simp [Int.cast_mul]` (map_sum — @[simp]-лемма, h не нужен).

## Примечания
- Файлы conv_witness/conv_batch0/digits_rests/x_13z_int/conv_batch1/conv_s3/conv_s3_real уже были
  чистыми (0 warnings) — ничего не менялось (правило «не трогай не-warning»).
- Правки минимальны и не меняют логику доказательств; все файлы перекомпилированы после правок: rc=0.
- Остальные ath/lean/*.lean не затрагивались.
