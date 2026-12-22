-- probe_ax_rn_hygiene.lean — kernel-сертификат RN-гигиены (LEANIFY §104, A12).
-- Проверяет, что mod-8-замыкание `rn_lucas_solve_odd_large_mod8` (rnagell_lean.lean)
-- и сопутствующие модулярные леммы зависят ТОЛЬКО от [propext, Classical.choice,
-- Quot.sound] — без sorry/axiom/admit/unsafe и компиляторно-доверенных тактик
-- (все 24 прежних нативных вычислительных тактики заменены на decide/norm_num;
-- ядро пересчитывает арифметику ZMod).
import rnagell_lean

-- §104: цель — rn_lucas_solve_odd_large_mod8 (mod-64-цепочка: step16 + базы j=7..14 + h64)
#print axioms Rnagell.lucas_s_zmod64_step16
#print axioms Rnagell.lucas_s_zmod64_sq_add_seven_ne_zero_of_odd
#print axioms Rnagell.lucas_s_zmod64_sq_add_seven_ne_zero_of_ne_five
#print axioms Rnagell.rn_lucas_solve_odd_large_mod8
-- опора mod-64-периодичности
#print axioms Rnagell.lucas_s_period_zmod
-- прочие заменённые места файла (mod 8 / mod 4 / значение s₂₆)
#print axioms Rnagell.zmod8_four_mul_self_add_self_all
#print axioms Rnagell.lucas_s_mod8_chain
#print axioms Rnagell.lucas_s_odd_index_mod_eight
#print axioms Rnagell.lucas_s_sq_add_seven_mod8
#print axioms Rnagell.lucas_s_twenty_six
#print axioms Rnagell.lucas_t_mod4_chain
#print axioms Rnagell.rn_lucas_solve_odd_t
-- мост условия к Р-Н (не затронут, контроль)
#print axioms Rnagell.lucas_solve_eq_rn
