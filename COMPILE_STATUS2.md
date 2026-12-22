# Компиляция ath/lean/*.lean — СРЕЗ 2 (COMPILE_STATUS2)

Отчёт: res-ε5 (волна 6-B, инфраструктура), прогон 2026-09-07 23:09:56–23:36:59 (1623 c ≈ 27 мин),
пере-прогон 2 упавших файлов 23:38:28–23:43:21 (rerun_failed.py, таймаут 420 c/файл).
Скрипт: **ath/lean/compile_all.py** (`python3.10 ath/lean/compile_all.py`; per-file timeout 300 c — дефолт скрипта,
COMPILE_TIMEOUT не задавался; тяжёлые файлы в этот раз уложились). Среда: lean 4.34.0-rc2 (elan), lake, mathlib
@ 5aedf732 (та же, что в срезе 1). Песочница: /Users/constcut/lean_test (общая с другими субагентами — туда пишут
и чужие процессы; lean_test/conv_batch1.lean в конце прогона отличался от ath-версии из-за чужой перезаписи,
на результаты не влияет — compile_all копирует файл непосредственно перед компиляцией).

Срез 1 (res-g3, 21:47): 18 файлов → **17 OK, 1 FAIL** (probe_analytic). Срез 2 (22 файла) → **20 OK, 2 FAIL**.
Финальный «зелёный» прогон планируется после завершения всех волн — данный отчёт фиксирует промежуточное состояние.

## Результаты

| # | файл | размер | rc | время | sorry | примечание |
|---|---|---|---|---|---|---|
| 1 | conv_batch0.lean | 9543 | 0 | 256 s | 0 | |
| 2 | conv_batch1.lean | 12811 | 0 | 186 s | 0 | |
| 3 | conv_s3.lean | 10429 | 0 | 141 s | 0 | |
| 4 | conv_s3_real.lean | 25671 | 0 | 105 s | 0 | |
| 5 | conv_s4.lean | 23354 | 0 | 71 s | 0 | правился ВО ВРЕМЯ прогона (md5 изменился), но до копирования в lean_test — компилировалась финальная версия (копия == ath), OK достоверен |
| 6 | conv_witness.lean | 7559 | 0 | 80 s | 0 | |
| 7 | cyclic_basic.lean | 10855 | 0 | 2 s | 0 | import Std (без Mathlib) |
| 8 | cyclic_mathlib.lean | 2261 | 0 | 26 s | 0 | |
| 9 | digits_rests.lean | 7966 | 0 | 112 s | 0 | |
| 10 | first_full_digit.lean | 2931 | 0 | 63 s | 0 | |
| 11 | midy_telescope.lean | 6458 | 0 | 1 s | 0 | import Std (без Mathlib) |
| 12 | probe_analytic.lean | 1723 | 0 | 10 s | 0 | **в срезе 1 FAIL** (unknown `legendreSym`/`DirichletCharacter.GaussSum`, версия 20:03); файл правился 21:51 — теперь OK |
| 13 | theorem_12jj.lean | 2598 | 0 | 3 s | 0 | |
| 14 | theorem_12kk.lean | 5144 | 0 | 4 s | 0 | |
| 15 | witness_hminus.lean | 6023 | 0 | 71 s | 0 | |
| 16 | **witness_hminus2.lean** | 12222 | **1** | 204 s | 0 | стабильный FAIL (пере-прогон rc=1 254 s): `:581/:584 error: Tactic 'simp' failed — (deterministic) timeout, maxHeartbeats 3000000`. Не ошибка кода, а перерасход heartbeats; лечится `set_option maxHeartbeats` / упрощением simp |
| 17 | witness_p19.lean | 27625 | 0 | 15 s | 0 | |
| 18 | witness_p23.lean | 26094 | 0 | 5 s | 0 | |
| 19 | **witness_p7.lean** | 32529 | **1** | 5 s (35 s) | 0 | стабильный FAIL (пере-прогон rc=1 35 s): `:613:4 Type mismatch` (linIndep_Z_coe vs coeZLin∘b7vec), `:680:55 Application type mismatch` (`Algebra.discr_localizationLocalization ℤ … ℚ` — ℚ вместо Submonoid ℤ). Версия от 22:35 (после OK в срезе 1 файл вырос 19.4→32.5 КБ); правится владельцем — статус ПРОМЕЖУТОЧНЫЙ |
| 20 | x_13z_int.lean | 13172 | 0 | 79 s | 0 | |
| 21 | x_alt_finset.lean | 7032 | 0 | 81 s | 0 | |
| 22 | x_alt_hminus.lean | 14373 | 0 | 96 s | 0 | правился ВО ВРЕМЯ прогона (md5 изменился), но до копирования — компилировалась финальная версия (копия == ath), OK достоверен |

**Итого: 22 файла → 20 rc=0 (OK) / 2 rc=1 (FAIL) / 0 TIMEOUT. Во ВСЕХ 22 файлах sorry = 0, admit = 0, axiom = 0** (критерий «0 sorry» выполнен полностью).

## Динамика относительно среза 1 (21:47)

* 18 файлов среза 1: 17 OK сохранили OK; probe_analytic FAIL → OK (правка 21:51).
* Новые файлы среза 1: conv_s3_real, conv_s4, conv_witness, witness_hminus2 (+4) — все OK, кроме witness_hminus2 (см. выше).
* Регрессий у ранее OK-файлов нет.
* Единственные FAIL — witness_p7 и witness_hminus2: оба активно правятся владельцами (последние mtime 22:34–22:35,
  ДО прогона; во время прогона не менялись). Статус обоих — **промежуточный**: текущие версии не собраны,
  финальный «зелёный» прогон после завершения волн покажет итог.

## Кто правился во время прогона (23:09–23:37)

Сравнение md5 ath/lean/*.lean на старте и после прогона:
* **conv_s4.lean** — изменён (23395→23354 б) — скомпилирован OK по финальной версии (копия в lean_test == ath).
* **x_alt_hminus.lean** — изменён (14647→14373 б) — скомпилирован OK по финальной версии (копия == ath).
* witness_p7/p19/p23 и прочие — не менялись во время прогона; `x_alt_convolve.lean` по-прежнему отсутствует в ath/lean.

## Топ-уровневые имена (namespace + ключевые теоремы; полный список: ath/lean/sorry_audit.json)

| файл | namespace | ключевые теоремы (последние в файле) |
|---|---|---|
| conv_batch0.lean | ConvBatch0 | cb0_ls_mod_nat, cb0_ls_mod_nat_ls, cb0_ls_zero, cb0_sum_Icc_eq_range |
| conv_batch1.lean | ConvBatch1 | cb1_mul_left_injective, cb1_sum_univ_mul_left, cb1_zmod_pow_inj, cb1_residue_injOn |
| conv_s3.lean | ConvS3 | s3_main, s3_X_mul_comm, s3_E_mul_comm, s3_main_mul_comm |
| conv_s3_real.lean | ConvS3Real | r3_injOn, r3_surj_mem, r3_bijection, r3_main |
| conv_s4.lean | ConvS4 | s4_pred_not_dvd_half, s4_ls_base_neg, s4_main, s4_main_of_order |
| conv_witness.lean | ConvWitness | cw_S23, cw_main7, cw_main19, cw_main23 |
| cyclic_basic.lean | (корень) | cyclic_mul, cyclic_unique, complement_any, mul_lt_mul_of_pos (27 теорем) |
| cyclic_mathlib.lean | (корень) | fermat10, orderOf_10_dvd, legendre10_sq, theorem_I |
| digits_rests.lean | DigitsRests | dr_mul_div_eq_sub_mod(_int), dr_cast_int, dr_floor_nat_eq_int |
| first_full_digit.lean | (корень) | first_full_digit |
| midy_telescope.lean | (корень) | midy_pair, midy_telescope_pair_sum, sgn_sum_2k, sgn_sum_4k |
| probe_analytic.lean | (корень) | #check-зонд аналитики (classNumber, dedekindZeta, LFunction, gaussSum, quadraticChar) |
| theorem_12jj.lean | (корень) | primitive_root_not_square, ten_ne_zero, full10_12jj |
| theorem_12kk.lean | (корень) | ten_ne_zero, theorem_I, even_k_iff_legendre_one |
| witness_hminus.lean | WitnessHminus | wh_hminus23, wh_main7, wh_main19, wh_main23 |
| witness_hminus2.lean | WitnessHminus2 | wh2_main47, wh2_main59, wh2_main167, wh2_main223 |
| witness_p19.lean | WitnessP19 | f19/omega19/b19/b19Q…, discr_K19 (цель — class number p=19) |
| witness_p23.lean | WitnessP23 | discr_K23 (цель — class number p=23) |
| witness_p7.lean | WitnessP7 | witness7_classNumber_one (цель — class number p=7) |
| x_13z_int.lean | X13zInt | a2_z13_quadraticChar, a2_z13_zmod, a2_form, a2_sgn_half_pm1 |
| x_alt_finset.lean | (корень) | x_alt_p7, x_alt_p7_class_number, sum_sgn_two_mul, midy_telescope |
| x_alt_hminus.lean | XAltHminus | a1_sum_char_zero, a1_dirichletSum_zmod_zero, a1_divisibility, a1_hminus_int |

## Артефакты

* `ath/lean/compile_results.json` — перезаписан прогоном среза 2 (22 записи: file/status/rc/sec).
* `ath/lean/sorry_audit.py` + `ath/lean/sorry_audit.json` — sorry/admit/axiom-аудит (регэкспы по коду с вырезанными
  комментариями `--` и `/- -/`), критерий «0 sorry»; для каждого файла: размер, число sorry/admit/axiom со строками,
  полный список деклараций.
* `ath/lean/rerun_failed.py` + `ath/lean/rerun_failed.log` — пере-прогон FAIL-файлов с полным выводом lean
  (для текстов ошибок).
* olean-файлы всех rc=0 компиляций лежат в `/Users/constcut/lean_test/<name>.olean` (пригодны для import
  при lean_test в LEAN_PATH; механика — см. COMPILE_STATUS.md).
* Снапшот md5 на старте: `/Users/constcut/lean_test/mtime_snapshot_start.json`.

Оговорки: lean_test — общая песочница, другие агенты параллельно пишут туда свои копии; статусы FAIL
(witness_p7, witness_hminus2) соответствуют версиям файлов 22:34–22:35 и могут устареть в любой момент —
это промежуточный срез, финальный «зелёный» прогон будет после завершения всех волн.
