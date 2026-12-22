# FINAL_STATUS.md — полный контрольный прогон (res-F0d, M1, 58 файлов)

> База 56 файлов: прогон res-F0c 09.09.2026 01:05–01:44 (процесс #842; 2336 с ≈ 39 мин).
> До-прогон res-F0d 09.09.2026 10:15:39–10:17:46 (процесс #857; 127 с): 2 новых файла M1 после F0c-56 —
> coeff_identity7.lean (K7c, импортирует coeff_identity_final + witness_p7) и x_alt_half_n2.lean (S2, импортирует x_alt_half_n),
> поверх готовых .olean в lean_test (coeff_identity_final/analytic_ground/analytic_factor/analytic_coeff/analytic_L/witness_p7/x_alt_half_n);
> оба rc=0 с первого прохода (RERUN-уровень, 2 параллельных воркера, таймаут 3000 с); .lean не менялись.
> Lean 4.34.0-rc2 @ leanprover/lean4:v4.34.0-rc2; схема: compile_one.py (lean -o с env, LEAN_PATH=lean_test; копия ath/lean -> lean_test, .olean пишется рядом).

| файл | rc | время, с |
|---|---|---|
| GIRSTMAIR_DEMO.lean | 0 | 131.1 |
| coeff_identity7.lean | 0 | 53.2 |
| conv_batch0.lean | 0 | 20.0 |
| conv_batch1.lean | 0 | 193.3 |
| conv_s3.lean | 0 | 20.0 |
| conv_s3_real.lean | 0 | 31.3 |
| conv_s4.lean | 0 | 31.3 |
| conv_witness.lean | 0 | 63.7 |
| cyclic_basic.lean | 0 | 3.8 |
| cyclic_mathlib.lean | 0 | 59.9 |
| cyclic_shift_number.lean | 0 | 226.1 |
| dft_probe.lean | 0 | 1.9 |
| dft_symmetry.lean | 0 | 224.2 |
| digits_rests.lean | 0 | 179.0 |
| first_full_digit.lean | 0 | 17.8 |
| free_digits.lean | 0 | 210.1 |
| grams.lean | 0 | 202.6 |
| midy_general.lean | 0 | 94.5 |
| midy_telescope.lean | 0 | 7.2 |
| midy_zmod.lean | 0 | 98.2 |
| orbit_classes.lean | 0 | 200.1 |
| orbit_expansion.lean | 0 | 172.7 |
| orbit_legendre.lean | 0 | 197.1 |
| orbit_shift.lean | 0 | 171.0 |
| orbit_symmetry.lean | 0 | 12.8 |
| theorem_12jj.lean | 0 | 11.3 |
| theorem_12kk.lean | 0 | 8.6 |
| unfolded_reverse.lean | 0 | 202.2 |
| witness_half.lean | 0 | 4.8 |
| witness_half_other.lean | 0 | 3.0 |
| witness_hminus.lean | 0 | 28.7 |
| witness_hminus2.lean | 0 | 49.2 |
| witness_k3.lean | 0 | 49.9 |
| witness_k3_other.lean | 0 | 40.2 |
| witness_k4.lean | 0 | 21.9 |
| witness_more.lean | 0 | 113.9 |
| witness_numerator.lean | 0 | 70.7 |
| witness_numerator2.lean | 0 | 57.7 |
| witness_p19.lean | 0 | 111.6 |
| witness_p23.lean | 0 | 87.8 |
| witness_p7.lean | 0 | 53.8 |
| witness_sumhalf.lean | 0 | 189.9 |
| witness_xh13.lean | 0 | 23.6 |
| witness_xh2_13.lean | 0 | 5.5 |
| x_13z_int.lean | 0 | 30.4 |
| x_alt_class_number.lean | 0 | 93.3 |
| x_alt_convolve.lean | 0 | 51.4 |
| x_alt_finset.lean | 0 | 6.9 |
| x_alt_half.lean | 0 | 100.3 |
| x_alt_half_full.lean | 0 | 131.1 |
| x_alt_half_full2.lean | 0 | 94.8 |
| x_alt_half_n2.lean | 0 | 123.6 |
| x_alt_half_pre.lean | 0 | 154.2 |
| x_alt_hminus.lean | 0 | 7.1 |
| x_alt_k3.lean | 0 | 97.8 |
| x_alt_k3_full.lean | 0 | 96.8 |
| x_alt_master.lean | 0 | 9.7 |
| x_alt_numerator.lean | 0 | 6.8 |

**ИТОГО: 58/58 rc=0.**

Примечания:
* 58/58 rc=0: 56 файлов из F0c без изменений + до-прогон F0d двух новых M1-файлов (2 строки таблицы добавлены к F0c-56).
* coeff_identity7.lean: индивидуально у K7c rc=0 (115 c); в до-прогоне поверх .olean coeff_identity_final/witness_p7/analytic_* — rc=0 за 53.2 с.
* x_alt_half_n2.lean: индивидуально у S2 rc=0 (187 c); в до-прогоне поверх x_alt_half_n.olean — rc=0 за 123.6 с.
* Обновлены .olean в lean_test: coeff_identity7.olean, x_alt_half_n2.olean; дерево ath/lean во время прогона не менялось (mtime-changed: none), FAIL-retry не понадобился.
* FAIL/стабильных проблем: 0.
