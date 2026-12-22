# IMPORT_B.md — прогресс минимизации импортов Mathlib (волна 7, часть B, res-θ3b2)

Среда: /Users/constcut/lean_test (lake env lean, lean 4.34.0-rc2, mathlib собран; замер через cc.py,
тот же метод, что в пилоте IMPORT_OPT.md: wall-time процесса lean -o). Источник правок — репозиторий
ath/lean/*.lean (правки вносились в репозиторий, затем cp в lean_test и компиляция оттуда).
Базовая линия «было»: import Mathlib ≈ 240 s на этой машине (замер пилота IMPORT_OPT.md:
digits_rests/conv_witness/witness_hminus/conv_batch1 = 240.0-241.5 s; контент-файлы волны 2 под
конкуренцией: x_alt_hminus 112 s, witness_hminus 113 s).

| файл | импорты СТАЛО (все rc=0) | время СТАЛО | было (import Mathlib) | ускорение |
|---|---|---|---|---|
| conv_witness.lean | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; BigOperators.Ring.Finset | 47.2 s | 240.0 s (пилот) | ~5.1× |
| witness_hminus.lean | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; BigOperators.Ring.Finset | 47.2 s | 241.5 s (пилот) | ~5.1× |
| witness_hminus2.lean | LegendreSymbol.Basic; NormNum.LegendreSymbol; NormNum.Prime; Group.Finset.Basic; Ring.Finset | 58.5 s | ~240 s (оценка) | ~4.1× |
| x_alt_hminus.lean | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | 29.2 s | 112 s (волна 2) / ~240 s | ~3.8-8× |
| conv_s3_real.lean | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | 29.2 s | ~240 s (оценка) | ~8× |
| conv_s4.lean | LegendreSymbol.Basic; Group.Finset.Basic; Ring.Finset; Tactic.Ring; NormNum.Prime | 29.2 s | ~240 s (оценка) | ~8× |
| x_alt_convolve.lean (import-файл) | Mathlib.Tactic.Ring + conv_s3_real + conv_s4 + x_alt_hminus | 21.6 s | ~240 s (Mathlib) | ~11× |
| x_alt_class_number.lean (import-файл) | NumberField.ClassNumber; Group.Finset.Basic + witness_hminus + witness_p7 + witness_p19 | 24.7 s | ~240 s (Mathlib) | ~10× |

Замечания:
- 8/8 файлов rc=0 с ПЕРВОГО черновика импортов (итераций по ошибкам не потребовалось).
- Все import-файлы собраны с предварительно пересобранными .olean зависимостей:
  conv_s3_real.olean, conv_s4.olean, x_alt_hminus.olean, witness_hminus.olean — из минимизированных
  источников (иначе import-цепочка тянет Mathlib транзитивно).
- Порядок сборки важен: источники раньше потребителей (conv_s3_real/conv_s4/x_alt_hminus/witness_hminus
  → x_alt_convolve; witness_hminus → x_alt_class_number).
- Время компиляции определяется почти полностью загрузкой import-цепочки olean
  (файлы, импортирующие один и тот же набор, дают одинаковое время: 29.2 s у трёх, 47.2 s у двух).
- omega/nlinarith/exact_mod_cast — Lean core (импорт не нужен); norm_num — NormNum.Prime тянет NormNum.Basic;
  norm_num-вычисления legendreSym — NormNum.LegendreSymbol; decide-доказательства — core.
- Файлы части A (x_13z_int, conv_s3, x_alt_finset, conv_batch0) и чужие (witness_p7/p19/p23 и др.) НЕ трогались.
