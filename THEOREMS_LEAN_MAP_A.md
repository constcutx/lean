# THEOREMS_LEAN_MAP_A.md — сопоставление теорем статей 00–03 с Lean 4

> **Дата:** 2026-12-21; **обновлено 2026-12-22** (01.04 → CONFIRMED: rotation_formula.lean; 01.14, 01.15 → CONFIRMED: dft_transfer.lean; 01.09, 01.12 → geom_series/fib_series; 01.18 → phase_sequence; 01.66 → rho_capacity). **Аудит:** группа A (статьи 00, 01, 02, 03).
> **Источники:** `math/docs/final/on_full_reptend_prime_en.tex`,
> `math/docs/final/on_nth_reptend_prime_en.tex` (+ `nth_paper/arxiv_upload/main.tex` — тело 1:1,
> смещение +32, состав теорем тот же),
> `math/docs/final/binary_cyclic_numbers_en.tex`, `math/docs/final/dlog_paper/dlog_paper_en.tex`.
> **Реестры-сверка:** `math/lean/LEAN_STATUS.md`, `math/docs/theorems.md` (§XI),
> `math/docs/final/lean_catalog.md`, `math/lean/TASK_POOL.md`, `math/docs/DFT3_STATUS.md`,
> `math/docs/FINAL_THEOREMS_M3G.md`, `math/docs/FORMALIZATION_REPORT.md`.
> **Lean-база:** `math/lean/*.lean` — 493 файла (grep по тексту деклараций).

**Статусы:**

| Статус | Значение |
|---|---|
| **CONFIRMED** | декларация Lean прямо (или готовой сборкой) выражает заявленный результат; имя декларации найдено grep'ом в `.lean` |
| **LIKELY** | формализована часть / специализация / ключевые компоненты; прямой аналог формулировки не найден (имя декларации тоже реально) |
| **NOT_FOUND** | декларации не найдено (в скобках — смежные частичные декларации, если есть) |
| **CLASSICAL** | классический результат (литература), не авторский |

**Счёт окружений (theorem/lemma/proposition/corollary):**

| Статья | Файл | theorem/lemma/prop/cor | поименованных сверх того | строк в таблице |
|---|---|---|---|---|
| 01 | `on_full_reptend_prime_en.tex` | **0** (статья не использует theorem-окружений: всё — `\textbf{...}` и абзацы) | 75 именованных результатов | 75 |
| 02 | `on_nth_reptend_prime_en.tex` | **20** (18 Theorem + 1 Lemma + 1 Corollary) | 3 (Generalized Midy's Theorem, Connections…, Unfolded…) | 23 |
| 03 | `binary_cyclic_numbers_en.tex` | **10** (8 Theorem + 2 Proposition) | 3 Remark (15–17) | 13 |
| 00 | `dlog_paper/dlog_paper_en.tex` | **10** (1 Theorem + 4 Lemma + 2 Prop + 3 Cor) | — (Def 2.1/2.2, Example 3.4, Remark 2.6/2.7/3.6 — не в счёт) | 10 |
| **итого** | | | | **121** |

## Сводка

| Статья | Всего позиций | CONFIRMED | LIKELY | NOT_FOUND | CLASSICAL |
|---|---:|---:|---:|---:|---:|
| 01 — full reptend prime | 75 | 18 | 10 | 44 | 3 |
| 02 — n-th reptend prime | 23 | 4 | 3 | 16 | 0 |
| 03 — binary cyclic numbers | 13 | 11 | 1 | 1 | 0 |
| 00 — DLOG (rotation) | 10 | 3 | 2 | 5 | 0 |
| **ИТОГО** | **121** | **36** | **16** | **66** | **3** |

**Ключевые коды (как в статьях/реестрах):** `DFT-3` (теорема 9 статьи 03; в статьях 01/02
ей соответствуют «Theorem (spectral transfer)»/«Corollary»), `DFT-3b`, `DFT-1`, `DFT-2`,
`T39` (DFT-теорема цифр — в самой статье 01 кода нет, код из `collected_theorems_ru.tex`),
`T38/M23` (RDS), `GZ1` (Costas), `G3` (Artin–Mertens identity), `T2` (rotation theorem).

---

## 1. Статья 01 — `on_full_reptend_prime_en.tex` (31 стр., 22 секции)

> В статье нет `\begin{theorem}`: результаты оформлены через `\textbf{...}` (Theorem/DFT/Lemma),
> жирные имена результатов и абзацы. Ниже — все 75 именованных результатов/теорем.
> Нумерация 01.NN — наша (для ссылок).

| # | Теорема (как в статье) | Тип/метка | Lean-файл | Lean-декларация | Статус |
|---|---|---|---|---|---|
| 01.01 | Сумма цифр периода `1/P` = `(b−1)(P−1)/2` (§2) | факт (verified) | `binary_basic.lean`; `dft1_sum.lean` | `sum_digits_full`; `dft1_sum_full`, `dft1_sum_full_any` | CONFIRMED |
| 01.02 | Midy's theorem (классика) | «Midy's theorem» | `midy_general.lean` | `mg_main_of_order` | CLASSICAL |
| 01.03 | Carousel numbers (Mori 2020, INTEGERS #A77) | «Carousel numbers (Mori)» | — | — | CLASSICAL |
| 01.04 | **Theorem (rotation formula)**: (a) `C·n = L_j(C)`; (b) `L_i∘L_j = L_{i+j}`; (c) `j = log_b n` и биекция | Theorem (§DLOG) | `rotation_formula.lean`; `rotate_shift.lean`; `cyclic_shift_number.lean`; `dlog_table.lean` | `rotation_formula_a`, `rotation_formula_c`, `rot_comp`; `rot_mul_cyclic`; `csn_main`; `dlog_pow` | CONFIRMED |
| 01.05 | Midy's theorem is the half-logarithm: `log_b(P−1) = T/2`, `C(P−1) = L_{T/2}(C)` | утверждение | `dlog_table.lean` | `dlog_neg_one`, `pow_div_two_eq_neg_one` | CONFIRMED |
| 01.06 | `offset(n) = log_b n mod (P−1)` (DLOG-таблица, §8) | утверждение | `dlog_table.lean`; `gp_dlog.lean` | `dlog_spec`, `dlog_exists`, `dlog_eq_iff`; `dlog10_spec` | CONFIRMED |
| 01.07 | Unfolded uniformity: P−1 цифр различны, пустых `b−P+1`, энтропия `log₂(P−1)` (§3) | наблюдение (verified) | `free_digits.lean` | `fd_user2`, `fd_used_card`, `fd_f_strict` | LIKELY |
| 01.08 | `Σ Movements = 0`; `Δ_{i+T/2} = −Δ_i` (§4) | утверждение | `px_motions.lean` | `motions_sum_zero`, `motions_antisym` | CONFIRMED |
| 01.09 | Геометрический ряд `1/P = Σ a·rⁿ / b^{L(n+1)}` (§5) | формула | `geom_series.lean` | `hasSum_geom_series` | CONFIRMED |
| 01.10 | Период `1/P^k = φ(P^k)`; критерий Вифериха для `1/P²` (§5) | утверждение | — | — (есть только `Kaprekar.Wieferich`) | NOT_FOUND |
| 01.11 | Reverse (10-adic) geometric progression; `b^L = r(P²+1)` (§5) | утверждение | `pell_class.lean`; `padic_recip.lean` | `l2_exact_correspondence`; `series_dvd_neg_inv`, `C_is_neg_inv` | LIKELY |
| 01.12 | Экспоненциальный ряд: замкнутая форма и параметризация (§6) | формула | `geom_series.lean`; `fib_series.lean` | `exp_series_closed`, `exp_series_closed_alt`; `fib_series`, `one_div_89`, `one_div_109` | CONFIRMED (замкнутая форма и Fibonacci-ряды; параметризация P=(b²−p)/(b+p²) — нет) |
| 01.13 | Layer formula `dig_u(i) = dig_f(i) + layer·R(i)` (§7) | утверждение | — | — | NOT_FOUND |
| 01.14 | **DFT theorem for the digits of the period**: `X_k = (b−ω^k)·R_k / P` (§12) | Named theorem (T39) | `dft_transfer.lean` | `dt_main`, `dt_main_article` | CONFIRMED |
| 01.15 | **Midy zeros**: `X_k = R_k = 0` для всех чётных `k ≠ 0` (§12) | утверждение | `dft_transfer.lean` | `dt_midy_X_zero`, `dt_midy_R_zero`, `dt_midy_even_zero` | CONFIRMED |
| 01.16 | **L-series form**: `‖X_k‖² = (P/π²)(b²+1−2b·cos(2πk/T))·‖L(1,χ_k)‖²` (§12) | утверждение | — | — | NOT_FOUND |
| 01.17 | **Class number**: `X_{T/2} = −(b+1)·h(−P)` (§12) | Named theorem (T39/M25) | `x_alt_convolve.lean`; `param_full_close.lean`; `x_alt_class_number.lean`; `x_alt_master_cn.lean` | `xac_main`; `main_theorem`; `xcn_X7`, `xcn_X19`; `master_cn7`, `master_cn23` | CONFIRMED |
| 01.18 | **Almost-perfect phase sequence (corrected)**: `S(0)=P−1`, `S(k)=−1` (§12) | утверждение (correction) | `phase_sequence.lean` | `sum_phase_eq_cU`, `S_zero`, `S_ne_zero`, `S_abs_sq` | CONFIRMED |
| 01.19 | **Unfolded digits form Costas arrays (proved)** — GZ1 (§13) | Named theorem (GZ1) | — | — (смежное: `costas.lean` — только `IsCostas`, малые порядки) | NOT_FOUND |
| 01.20 | Costas lemma **L1** (long division): `b·r_n = P·d_n + r_{n+1}` (§13) | Lemma | `binary_basic.lean` | `dig_step` | CONFIRMED |
| 01.21 | Costas lemma **L2** (permutation: `d_i=d_j ⇒ r_i=r_j`) (§13) | Lemma | — | — | NOT_FOUND |
| 01.22 | Costas lemma **L3** (no zero collision: `(b^h−1)(r_i−r_j) ≢ 0`) (§13) | Lemma | — | — | NOT_FOUND |
| 01.23 | **RDS ⇔ FR**: RDS-свойство ⇔ full reptend ⇔ DDC/Welch W1 ⇔ плоский 2D-DFT (§13) | Named theorem (T38/M23) | — | — (смежное: `rds_ramanujan.lean` — спектральная часть Prop 4.1) | NOT_FOUND |
| 01.24 | **Pisano periods** для корней `b²±b−1` (§13) | Named theorem | `misc_verify.lean` | `pisano_eleven`, `pisano_eighty_nine`, `pisano_109`, `roots_eleven`, `ord_11_four`, `ord_89_ten`, `ord_109_ten` | LIKELY |
| 01.25 | **Christoffel words for n-th reptend** (§13) | Named theorem | — | — | NOT_FOUND |
| 01.26 | **Christoffel modes** (§13) | Named theorem | — | — | NOT_FOUND |
| 01.27 | **Kolmogorov complexity of cyclic numbers** (§14) | Named theorem | — | — | NOT_FOUND |
| 01.28 | **Holographic window**: окно `⌊log_b P⌋+1` цифр определяет остаток (§14) | Named theorem | — | — | NOT_FOUND |
| 01.29 | **BBS recovery**: `2⌈log_b P⌉+1` цифр однозначно дают `(P,s)` (§14) | Named theorem | — | — | NOT_FOUND |
| 01.30 | **FR-zeta function**: `ζ_FR(s) = A·ln(1/(s−1)) + C_A' + o(1)` (§15) | Named theorem | — | — | NOT_FOUND |
| 01.31 | **Artin–Mertens constants**: `C_b = M − M_bad(b)`, значения `C_2,C_3,C_7,C_10,C_5^δ` (§15) | Named theorem | — | — | NOT_FOUND |
| 01.32 | **Joint Artin densities**: `δ(b₁,b₂) = ∏_q [1 − (2q−1)/(q²(q−1))]` (§15) | Named theorem | — | — | NOT_FOUND |
| 01.33 | **Const-D families**: 24 значения при base 10, `D ≤ 10⁷` (§15) | Named theorem | — | — | NOT_FOUND |
| 01.34 | **Permutations of the digit set of 1/7** (720 перестановок, факты (1)–(6)) (§15) | Named theorem | — | — | NOT_FOUND |
| 01.35 | **Schroeder diffusers** (§16) | наблюдение | — | — | NOT_FOUND |
| 01.36 | **Hofstadter butterfly** (§16) | наблюдение | — | — | NOT_FOUND |
| 01.37 | **GPS and the SI second**: `1023 = 2¹⁰−1`, `9192631770 = 2·3²·5·7²·47·44351` (§16) | наблюдение | `misc_verify.lean` | `si_factor`, `ca_1023`, `ord_1023_2`, `ca_shift_group_order` | LIKELY |
| 01.38 | **NMR (corrected)** (§16) | наблюдение | — | — | NOT_FOUND |
| 01.39 | **Superlattices**: `Tr M_T((b−1)−E) = Tr M_T(E)` (§16) | наблюдение | — | — | NOT_FOUND |
| 01.40 | **p-adic physics** (§16) | наблюдение | — | — | NOT_FOUND |
| 01.41 | **Holography** (§16) | наблюдение | — | — | NOT_FOUND |
| 01.42 | **Recent bridges (2024–2026)** (§16) | обзор | — | — | NOT_FOUND |
| 01.43 | **44351 is not full reptend in base 10**: `ord₁₀(44351)=22175`, base 38 — full (§17.1) | correction | `misc_verify.lean` | `ord_ten_44351`, `ord_38_44351`, `ord_two_44351` | CONFIRMED |
| 01.44 | **Digit-sum and generalized Midy theorems are known** (Leavitt 1967, Lewittes 2007) (§17.2) | CLASSICAL | `midy_general.lean` | `mg_main_of_order` | CLASSICAL |
| 01.45 | **9-symmetry (refinement)**: 9-симметрия ⟺ `10^{T/2} ≡ −1 (mod D)` (§17.4) | утверждение | `nine_sym_class.lean`; `orbit_symmetry.lean` | `nine_sym_of_pow_half`, `nine_sym_classification`, `ten_cube_of_dvd_1001`; `os_nine_sym` | LIKELY |
| 01.46 | **Digital-root bridge**: `P·d_n ≡ r_n − r_{n+1} (mod b−1)` (§18) | утверждение | — | — | NOT_FOUND |
| 01.47 | **Digit set equals the units**: ровно два пары `(3,5)`, `(7,10)` (§18) | утверждение | `ramanujan_sums.lean` | `digitSet_eq_units`, `digitSet_coprime_nine`, `c9_eq_zero_iff_mem` | LIKELY |
| 01.48 | **Star polygons and the Latin square** (§18) | утверждение | — | — | NOT_FOUND |
| 01.49 | **Magic squares from the digit set** (§18) | утверждение | — | — | NOT_FOUND |
| 01.50 | **Related digital-root facts** (Collatz на Z/9, Fibonacci mod 9, persistence) (§18) | утверждение | `misc_verify.lean` | `s9_closed`, `collatz_f_attractor`, `collatz_four_fixed`, `dr_cycle`, `reach_one_four` | LIKELY |
| 01.51 | **Pell–Ljunggren classification** + Theorem: только `(7,2,5)`, `(41,2,29)`, `(3,5,11)`, `(3,2,2)` (§19) | Named theorem | `pell_class.lean`; `pell_witnesses.lean`; `ec1_witnesses.lean` | `l2_exact_correspondence`, `ljunggren_pell`; `ljunggren_239_13`; `witness_3_5_11`, `witness_41_2_29`, `ec1_plus_unique_small` | LIKELY |
| 01.52 | **Record bases**: чемпионы `φ(P−1)/(P−1)`, новый рекорд `7593623` (§19) | наблюдение | — | — | NOT_FOUND |
| 01.53 | **Gaps-palindrome theorem** (§19) | Named theorem | — | — | NOT_FOUND |
| 01.54 | **Nested cyclic primes of 1/7 in base 5**: `3, 17, 89` (§19) | наблюдение | — | — | NOT_FOUND |
| 01.55 | **FR-twins**: 26 пар близнецов, оба full reptend (§19) | наблюдение | — | — | NOT_FOUND |
| 01.56 | **Author's classification of cyclic primes** (§19) | утверждение | — | — | NOT_FOUND |
| 01.57 | **Uniqueness of the folded spectrum** (§19) | наблюдение | — | — | NOT_FOUND |
| 01.58 | **Powers `P^e` with reversed pairs** (§19) | утверждение | — | — | NOT_FOUND |
| 01.59 | **Wieferich irrelevance for k-gram balance**: `mult(j) = #{r∈H: ⌊b^k r/M⌋=j}` (§19) | Named theorem | `wieferich_balance.lean` | `kgram_identity`, `lmult_eq_lmulR_of_perm`, `wb_norm_487_k1`, `wb_spec_487sq_k1` | CONFIRMED |
| 01.60 | **Sign of the digital permutation** for `P ≡ 1 (mod 4)`: `sign(σ_b) = sign(σ_g)·χ₄(e)` (§19) | утверждение | — | — | NOT_FOUND |
| 01.61 | **Maurer universal test** (NIST SP 800-22 §2.9) (§19) | Named analysis | — | — | NOT_FOUND |
| 01.62 | **Elliptic curves and full reptend** (`b^k = 2P²±1`, Mordell, Стьёрмер) (§19) | утверждение | `ec1_witnesses.lean` | `T47_plus`, `T47_minus`, `witness_3_5_11`, `stoermer_check`, `ec1_plus_unique_small` | LIKELY |
| 01.63 | **Seeds theorem for reversed pairs** (§19) | Named theorem | — | — | NOT_FOUND |
| 01.64 | **Multibase normalization** (§19) | наблюдение | — | — | NOT_FOUND |
| 01.65 | **Ramanujan–Nagell bridges** (abstract, §19) | утверждение | `rnagell_lean.lean` | `rn_ideal_reduction_proved`, `rn_even_classification` | LIKELY |
| 01.66 | **Period capacity**: `ρ(P) = φ(P−1)/(P−1) = ∏_{q∣P−1}(1−1/q)` (§20) | Named theorem | `rho_capacity.lean`; `leftover_lean.lean` | `rho_eq_prod`, `rho_le_half`, `rho_eq_half_iff`, `rho_eq_card_primitive_roots` | CONFIRMED |
| 01.67 | **Moments of the capacity**: `E[ρ^s] = ∏_q(1 − (1−(1−1/q)^s)/(q−1))` (§20) | Named theorem | — | — | NOT_FOUND |
| 01.68 | **Conditional densities in arithmetic progressions** (§20) | Named theorem | — | — | NOT_FOUND |
| 01.69 | **Densities of cycle types: the exact formula** (§20) | Named theorem | — | — | NOT_FOUND |
| 01.70 | **Quadratic-form criterion (base 2)**: `4 ∣ m ⟺ P = a² + 64b'²` (§20) | Named theorem | — | — | NOT_FOUND |
| 01.71 | **Capacity for composite moduli**: `ρ(n)` через λ(n) (§20) | Named theorem | — | — | NOT_FOUND |
| 01.72 | **Theorem A (bound)**: `LC ≤ (P+1)/2` (§21) | Theorem A | `lc_bound.lean` | `linearComplexity_le_half`, `lc_bound_prime_form`, `lc_bound_any_even_T` | CONFIRMED |
| 01.73 | **Theorem B (quantization)**: `δ ≠ 1` (§21) | Theorem B | `lc_quantum.lean` | `quantization`, `defect_ne_one` | CONFIRMED |
| 01.74 | **Theorem C (mechanism)**: δ = доп. делимость `N(x)` на `x^m+1` (§21) | Theorem C | — | — | NOT_FOUND |
| 01.75 | **Aromaticity**: `X_{T/2} = 0` ⟺ `P ≡ 1 (mod 4)` (T≡0 mod 4); иначе `−(b+1)h(−P)` (§22) | утверждение | `midy_telescope.lean`; `x_alt_finset.lean` | `midy_telescope`; `midy_telescope` | CONFIRMED |

---

## 2. Статья 02 — `on_nth_reptend_prime_en.tex` (21 стр.)

> Окружений: **1** `\begin{theorem}` (Theorem 1.1, `thm:nth-existence`) + **17** `\textbf{Theorem…}`
> + **1** `\textbf{Lemma…}` + **1** `\textbf{Corollary…}` = 20; плюс 3 поименованных прозой
> (Generalized Midy's Theorem, Connections Between Numeric Systems, Unfolded Form is Uniform) = 23.
> `nth_paper/arxiv_upload/main.tex` — то же тело 1:1 (смещение +32, та же нумерация).
> Файл `on_nth_reptend_prime_en.tex` — фрагмент без преамбулы, поэтому `\begin{theorem}` без номера;
> в PDF `main.tex` он нумеруется Theorem 1.1 (единственный `\section`).

| # | Теорема (как в статье) | Тип/метка | Lean-файл | Lean-декларация | Статус |
|---|---|---|---|---|---|
| 02.01 | **Generalized Midy's Theorem** (любой числитель n, чётный T=2m: `A+B = b^m−1`) (§1.3) | named result (proved) | `midy_general.lean` | `mg_main_of_order` | CONFIRMED |
| 02.02 | **Theorem 1.1 — Existence of the k-th reptend**: `∃ b: ord_P(b)=(P−1)/k ⟺ k ∣ P−1` (§1.7) | Theorem 1.1 (machine-checked) | `reptend_nk.lean`; `reptend_n3.lean` | `reptend_exists`, `reptend_iff`, `primitive_root_exists`; `third_reptend_exists`, `third_reptend_iff` | CONFIRMED |
| 02.03 | **Unfolded Form is Uniform** (все T цифр различны; пустых b−T; энтропия log₂T) (§1.9) | named result (verified) | `free_digits.lean` | `fd_user2`, `fd_used_card`, `fd_f_strict` | LIKELY |
| 02.04 | **Theorem (Reversed Periods)**: `D_rev = (b^T−1)/gcd(rev(C), b^T−1)`; `(b−1) ∣ rev(C)`; `D_rev ∣ b^{T/2}+1` при чётном T (§1.10) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.05 | **Connections Between Numeric Systems**: `C(P,kb) = ((k^{P−1}−1)/P)·b^{P−1} + C(P,b)` (§1.11) | named result (proved) | — | — | NOT_FOUND |
| 02.06 | **Theorem (lengths of cyclic primes)**: длины циклических простых не кратны `P−1` (§1.14) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.07 | **Theorem (spectral transfer)**: `X_k = (b−ω^k)R_k/P` (§1.16) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.08 | **Theorem (Midy zeros)**: `X_k=R_k=0` для чётных `k≠0` (§1.16) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.09 | **Theorem (Gauss-sum form, full reptend)**: `‖X_k‖² = (P/π²)(…)·‖L(1,χ_k)‖²` (§1.16) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.10 | **Corollary (quadratic character, class numbers)**: `X_{T/2} = −(b+1)·h(−P)`, `R_{T/2} = −P·h(−P)` (§1.16) | \textbf{Corollary} | `x_alt_convolve.lean`; `param_full_close.lean`; `x_alt_class_number.lean`; `x_alt_master_cn.lean` | `xac_main`, `xac_convolve_sum`; `main_theorem`; `xcn_X7`; `master_cn7` | CONFIRMED |
| 02.11 | **Theorem (almost-perfect phase spectrum; correction)**: `S(0)=P−1`, `S(k)=−1` (§1.16) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.12 | **Theorem (GZ1)**: Costas-массив при `b ≥ 2P`; кратность ≤ 2 при `P < b < 2P` (§1.17) | \textbf{Theorem} (GZ1) | — | — | NOT_FOUND |
| 02.13 | **Theorem (RDS/DDC equivalence)**: (1)⇔(2)⇔(3)⇔(4), плоский 2D-DFT (§1.18) | \textbf{Theorem} | — | — (смежное: `rds_ramanujan.lean` — спектральная часть Prop 4.1) | NOT_FOUND |
| 02.14 | **Theorem (Pisano periods of cyclotomic bases)**: `ord_P(b) ∈ {π(P), π(P)/2}` (§1.19) | \textbf{Theorem} | `misc_verify.lean` | `pisano_eleven`, `pisano_eighty_nine`, `pisano_109`, `roots_eleven`, `ord_11_four`, `ord_89_ten`, `ord_109_ten` | LIKELY |
| 02.15 | **Lemma (characterization)**: `π(P) ∣ P−1 ⟺ P ≡ ±1 (mod 5)` (§1.19) | \textbf{Lemma} | — | — | NOT_FOUND |
| 02.16 | **Theorem (exact multiplicities)**: `mult(j) = #{r∈H: r∈[⌈jP/b^k⌉, ⌈(j+1)P/b^k⌉)}`; слова Христоффеля (§1.20) | \textbf{Theorem} | `grams.lean` | `gr_freq_eq_filter`, `gr_almost_uniform`, `gr_freq_bound` | LIKELY |
| 02.17 | **Theorem (holographic window)**: `K = ⌊log_b P⌋+1`, инъективность окна (§1.21) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.18 | **Theorem (unconditional recovery; strict BBS Problem 4)**: `2⌈log_b P⌉+1` цифр (§1.21) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.19 | **Theorem (Kolmogorov complexity of cyclic numbers)** (§1.22) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.20 | **Theorem (new constant-c denominators, base 10)** (§1.23) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.21 | **Theorem (Kaprekar criterion — an identity)**: `A+B=C ⟺ q_P(b)≡1 (mod P) ⟺ b^{P−1}≡P+1 (mod P²)` (§1.24) | \textbf{Theorem} | `kaprekar_lean.lean` | `kaprekar_iff_qP_one`, `C_dvd_iff_qP_one` | CONFIRMED |
| 02.22 | **Theorem (FR prime zeta)**: `ζ_FR(s) = A·log(1/(s−1)) + C_A' + o(1)` (§1.25) | \textbf{Theorem} | — | — | NOT_FOUND |
| 02.23 | **Theorem (G3 exact identity)**: `C_b = M − M_bad(b)` точно (§1.25) | \textbf{Theorem} (G3) | — | — | NOT_FOUND |

**Дополнительно по статье 02 (не входят в счёт 23):** определения (n-th reptend, cyclic number,
digit spectrum, entropy, D_rev, window, constant-c denominator, FR(b), ζ_FR) — прозой;
раздел «Reversed Pairs: Autocorrelation Invariant (empirical)» — эмпирика без статуса теоремы.

---

## 3. Статья 03 — `binary_cyclic_numbers_en.tex` (8 стр.)

> Окружений: **8 Theorem + 2 Proposition** = 10 (нумерация сплошная 1…17, общий счётчик с remark).
> Дополнительно 3 содержательных Remark (15–17) — включены ниже как позиции 03.11–03.13.
> Пометки `machine-checked` у Theorem 3, 7, 9, 11, 13; `DFT-3` = Theorem 9; `C13` — claim wnw.

| # | Теорема (как в статье) | Тип/метка | Lean-файл | Lean-декларация | Статус |
|---|---|---|---|---|---|
| 03.01 | **Proposition 1 — Squares are never primitive roots**: `b=c² ⇒ F_b=∅` | Proposition 1 | `leftover_lean.lean` | `square_base_not_full`, `orderOf_sq_dvd_half` | CONFIRMED |
| 03.02 | **Proposition 2 — Quadratic obstruction**: `P∈F_b ⇒ (b/P) = −1` | Proposition 2 | `sg_kaprekar_lean.lean`; `f2_mod8.lean` | `sg_ls_neg_one_of_full`; `legendre_two_eq_neg_one` | CONFIRMED |
| 03.03 | **Theorem 3 — Digit balance**: `Σ d_i = (b−1)(P−1)/2` | Theorem 3 (machine-checked) | `binary_basic.lean` | `sum_digits_full` | CONFIRMED |
| 03.04 | **Theorem 4 — Complementary halves**: `A + B = b^h − 1` | Theorem 4 | `midy_general.lean` | `mg_main_of_order` | CONFIRMED |
| 03.05 | **Theorem 5 — Alternating geometric progression**: `1/P = Σ (−1)^n a / 2^{h(n+1)}` | Theorem 5 | — | — | NOT_FOUND |
| 03.06 | **Theorem 7 — Midy, base 2** (machine-checked): `d_{i+h} = 1−d_i`, `A+B=2^h−1` без переносов | Theorem 7 (machine-checked) | `orbit_symmetry.lean`; `midy_general.lean` | `os_nine_sym`, `os_pow_half_eq_neg_one`; `mg_main_of_order` | CONFIRMED |
| 03.07 | **Theorem 9 — DFT-3 at b=2** (machine-checked): `X(n/P) = −3(n/P)h(−P)` | Theorem 9 / DFT-3 | `dft3_base2.lean`; `x_alt_master_all.lean` | `dft3_base2`, `dft3_base2_full`, `dft3_base2_one`; `xam_all` | CONFIRMED |
| 03.08 | **Theorem 11 — Reflection n↔P−n** (machine-checked): `d_i(P−n)=1−d_i(n)`, `X(P−n)=−X(n)` | Theorem 11 | `orbit_symmetry.lean`; `x_invariants.lean` | `os_ls_palindrome`, `os_ls_antisym`, `os_dn_comp`; `xi_reflect_even` | CONFIRMED |
| 03.09 | **Theorem 12 — Multiplication by m is a bit rotation**: `C·m ≡ L_ℓ(C) (mod 2^T−1)` | Theorem 12 | `cyclic_shift_number.lean`; `rotate_shift.lean`; `dlog_table.lean` | `csn_main`; `rot_mul_cyclic`; `dlog_pow` | CONFIRMED |
| 03.10 | **Theorem 13 — Variance at b=2** (unconditional): `σ² = 1/4 − h(−p)²/(p−1)²` | Theorem 13 | `variance_th1q.lean` | `variance_th1_goal_unconditional`, `th1Q_proof` | CONFIRMED |
| 03.11 | **Remark 15 — Mersenne cofactors / Zsigmondy** (base 2 — классика + численно; база 10 — Lean) | Remark 15 | `fermat_mersenne.lean`; `repunit_prime.lean`; `zsigmondy_full.lean` | `F_4_dvd_M_32_via_ord`; `R_dvd_R_iff`; `zsigmondy10_full` | LIKELY |
| 03.12 | **Remark 16 — Wieferich pairs at b=2**: 1093, 3511 (machine-checked anchors) | Remark 16 | `weiferich_witnesses.lean` | `ww_1093`, `ww_3511` | CONFIRMED |
| 03.13 | **Remark 17 — Binary periods as LFSR/FCSR**: `LC = T − deg gcd(N,1+x^T)`, `LC ≤ (P+1)/2`, `δ ≠ 1` | Remark 17 | `lc_def.lean`; `lc_bound.lean`; `lc_quantum.lean` | `linearComplexity_eq_min_annihilator`; `linearComplexity_le_half`, `lc_bound_prime_form`, `lc_bound_any_even_T`; `quantization` | CONFIRMED |

---

## 4. Статья 00 — `dlog_paper/dlog_paper_en.tex` (14 стр.)

> Окружений: **1 Theorem + 4 Lemma + 2 Proposition + 3 Corollary** = 10 (нумерация по секциям 2.x/3.x).
> Плюс 2 Definition (2.1 rotation, 2.2 discrete logarithm), 1 Example (3.4), 3 Remark — не в счёт.
> Статья **не заявляет** machine-checked: в §7 (Outlook) сказано «A Lean formalization is planned».
> Фактически в библиотеке есть `rotate_shift.lean`, `rota_music.lean`, `cyclic_shift_number.lean`,
> `dlog_table.lean`, `gp_dlog.lean` (ср. пометку в `rotate_shift.lean` §7: цифровой слой — TODO).

| # | Теорема (как в статье) | Тип/метка | Lean-файл | Lean-декларация | Статус |
|---|---|---|---|---|---|
| 00.01 | **Lemma 2.3** — rotation is multiplication mod `10^T−1`: `L_j(C) ≡ 10^j·C`, `0 ≤ L_j(C) ≤ 10^T−1` | Lemma 2.3 | `rotate_shift.lean`; `rota_music.lean` | `rot_modEq`, `rot_iter_modEq`; `rot_modEq` | CONFIRMED |
| 00.02 | **Lemma 2.4** — the key congruence: `m ≡ 10^j (mod p) ⇒ mC ≡ 10^j C (mod 10^T−1)` | Lemma 2.4 | — | — (входит в доказательство `rot_mul_cyclic`, отдельной декларации нет) | NOT_FOUND |
| 00.03 | **Theorem 2.5 — rotation theorem**: (a) `C·m = L_j(C)`; (b) `L_i∘L_j = L_{i+j}`; (c) `j = dlog₁₀(m)`, биекция | Theorem 2.5 | `rotate_shift.lean`; `cyclic_shift_number.lean`; `dlog_table.lean` | `rot_mul_cyclic`, `rot_iter_modEq`; `csn_main`; `dlog_pow`, `dlog_mul` | LIKELY |
| 00.04 | **Proposition 2.8** — rotations occur exactly inside the subgroup: `C·m` — вращение ⟺ `m ∈ ⟨10⟩` | Proposition 2.8 | — | — | NOT_FOUND |
| 00.05 | **Lemma 2.9** — distinctness of rotations: `L_0(C),…,L_{T−1}(C)` попарно различны | Lemma 2.9 | — | — | NOT_FOUND |
| 00.06 | **Lemma 2.10** — motion of an individual digit: позиция `(i−j) mod T` | Lemma 2.10 | — | — | NOT_FOUND |
| 00.07 | **Corollary 3.1** — composition of multipliers = addition of logarithms | Corollary 3.1 | `dlog_table.lean` | `dlog_mul`, `dlog_pow` | CONFIRMED |
| 00.08 | **Corollary 3.2** — orbit size equals T; `⟨10⟩ → ℤ/Tℤ` изоморфизм | Corollary 3.2 | `orbit_classes.lean` | `oc_card_orbit`, `oc_orbit_eq_of_shift` | LIKELY |
| 00.09 | **Proposition 3.3** — Midy's complement as the half-turn: `dlog₁₀(p−1)=T/2`, `C(p−1)=L_{T/2}(C)` | Proposition 3.3 | `dlog_table.lean`; `orbit_symmetry.lean` | `dlog_neg_one`; `os_pow_half_eq_neg_one`, `os_nine_sym` | CONFIRMED |
| 00.10 | **Corollary 3.5** — traveling digit: позиция цифры 1 в `C·m` равна `(i₁ − dlog₁₀(m)) mod (p−1)` | Corollary 3.5 | — | — | NOT_FOUND |

**Дополнительно (не в счёт 10):** Definition 2.1 (rotation) — `rotate_shift.rot`, `RotaMusic.rot`,
`padic_recip.L`; Definition 2.2 (dlog) — `dlog_table.dlog`; Example 3.4 (`p=7`) —
`rotate_shift.cycle_table`, `rotate_shift.cycle_table_rot`, `dlog_table.dlog_seven_table`.

---

## 5. Что осталось

### 5.1. Крупные NOT_FOUND-блоки

1. **Спектральный блок (общая форма).** Нет общей DFT-теоремы `X_k = (b−ω^k)R_k/P` (T39),
   нет `Midy zeros` (`X_k=R_k=0` для чётных k≠0), нет L-формы `|X_k|² = (P/π²)(…)·|L(1,χ_k)|²`,
   нет almost-perfect phase sequence. В Lean формализованы только **специализации**:
   DFT-1 (`dft1_sum.dft1_sum_full`), DFT-2 (`dft_symmetry.ds_main`), DFT-3 / DFT-3b
   (`x_alt_convolve.xac_main`, `x_alt_master_all.xam_all`, `x_alt_kn_n.xkn_n_main`,
   `x_alt_kn_final.kn_main`), class-number мост.
2. **Комбинаторика.** GZ1 Costas (`costas.lean` — только `IsCostas`, витрины порядков 4/5, de Bruijn),
   RDS⇔FR (`rds_ramanujan.lean` — только спектральная часть Proposition 4.1),
   Christoffel words/modes, holographic window, BBS recovery, Kolmogorov complexity;
   точные кратности для n-th reptend (`grams.lean` — только full-reptend версия).
3. **Аналитика/плотности.** FR-zeta, Artin–Mertens constants, joint Artin densities,
   moments of period capacity, conditional densities in AP, densities of cycle types,
   quadratic-form criterion (base 2), capacity for composite moduli.
4. **Статья 01, прочее.** Геометрические ряды (§5), период `1/P^k` и критерий Вифериха,
   layer formula (§7), экспоненциальный ряд (§6), digital-root bridge, star polygons/Latin square,
   magic squares, record bases, gaps-palindrome theorem, nested cyclic primes, FR-twins,
   авторская классификация, uniqueness of folded spectrum, `P^e` reversed pairs,
   sign of digital permutation, Maurer test, seeds theorem, multibase normalization,
   Theorem C (механизм δ — эмпирика).
5. **Статья 02.** Reversed Periods, Connections Between Numeric Systems (`C(P,kb)`),
   lengths of cyclic primes, spectral transfer / Midy zeros / Gauss-sum form, GZ1, RDS/DDC,
   Lemma `π(P) ∣ P−1 ⟺ P ≡ ±1 mod 5`, holographic window, unconditional recovery (BBS),
   Kolmogorov complexity, new constant-c denominators, FR prime zeta, G3 identity.
6. **Статья 03.** Theorem 5 (alternating geometric progression).
7. **Статья 00.** Lemma 2.4 (key congruence), Proposition 2.8, Lemma 2.9 (distinctness),
   Lemma 2.10 (motion of a digit), Corollary 3.5 (traveling digit).

### 5.2. Формализовано частично (LIKELY) — что доделывать

| Позиция | Что есть | Чего не хватает |
|---|---|---|
| Rotation theorem (01.04 / 00.03) | `rot_mul_cyclic` (шаг), `rot_iter_modEq` (итерация), `csn_main` (цифровой слой для `b^s`), `dlog_pow`/`dlog_mul` | единой формулировки `C·m = L_{dlog(m)}(C)` для произвольного `m` и биекции (c) |
| Unfolded uniformity (01.07 / 02.03) | `free_digits.fd_user2`, `fd_used_card`, `fd_f_strict` (full-reptend, `b_u = P + b_f`) | общий n-th reptend; энтропия не формализована |
| Reverse 10-adic (01.11) | `pell_class.l2_exact_correspondence`, `padic_recip.series_dvd_neg_inv` | общая связка `b^L = r(P²+1)` и сходимости |
| Pisano periods (01.24 / 02.14) | витрины `misc_verify.pisano_eleven`, `pisano_eighty_nine`, `pisano_109`, `roots_*`, `ord_*` | общей теоремы `ord_P(b) ∈ {π(P), π(P)/2}` нет |
| 9-symmetry (01.45) | `nine_sym_of_pow_half` (⟸ общая), `nine_sym_classification` (⟺ для 64 делителей 999999) | обратное направление для произвольного D |
| Digit set = units (01.47) | `ramanujan_sums.digitSet_eq_units` (случай (7,10)) | классификация двух пар (3,5), (7,10) не formal |
| Digital-root facts (01.50) | `misc_verify.s9_closed`, `collatz_f_attractor`, `dr_cycle`, `reach_one_four` | цифровой корень-мост §18 целиком |
| Pell–Ljunggren / elliptic (01.51 / 01.62) | `pell_class`, `pell_witnesses`, `ec1_witnesses` (витрины, редукции, `ec1_plus_unique_small`) | полная классификация не formal (кроме k≤14/витрин) |
| Ramanujan–Nagell (01.65) | `rnagell_lean.rn_ideal_reduction_proved`, `rn_even_classification` | остаток `k ≡ 5 (mod 8)` — RESEARCH |
| Period capacity (01.66) | `leftover_lean.rho` + `rho_pos`, `rho_le_one`, `rho_lt_one` | моменты, условные плотности, composite |
| Exact multiplicities (02.16) | `grams.gr_freq_eq_filter`, `gr_almost_uniform`, `gr_freq_bound` (full-reptend) | общий n-th reptend и слово Христоффеля |
| Mersenne/Zsigmondy (03.11) | `fermat_mersenne.F_4_dvd_M_32_via_ord`, `repunit_prime.R_dvd_R_iff`, `zsigmondy_full.zsigmondy10_full` (база 10) | база 2 — классика + численно, общей формализации нет |

### 5.3. Классика (CLASSICAL)

`01.02` Midy's theorem; `01.03` Carousel numbers (Mori, INTEGERS 2020 #A77);
`01.44` Leavitt (1967) / Lewittes (2007) — digit-sum и обобщённая Миди.
В Lean см. `midy_general.mg_main_of_order`, `orbit_symmetry.os_nine_sym`.

### 5.4. Примечания к аудиту

- **Структура статьи 01.** `\begin{theorem}` в файле нет; 75 позиций — это все `\textbf{...}`-результаты
  (Theorem/DFT/Lemma) + Named-абзацы + «Theorem A/B/C» §21 + поправки §17.
  Часть позиций — наблюдения/«verified» (§3, §16) — это `NOT_FOUND`-счёт (т.е. не формализовано),
  а не ошибка аудита.
- **Дубль 01↔02.** Спектральные результаты (DFT theorem, Midy zeros, Gauss-sum form, almost-perfect,
  GZ1, RDS, Pisano, Christoffel, window, BBS, Kolmogorov, const-c) повторяются в статьях 01 и 02;
  в таблицах они указаны отдельно (как в статьях) с одинаковыми статусами.
- **Числа.** 121 позиция = 40 formal theorem/lemma/prop/cor (02: 20; 03: 10; 00: 10)
  + 75 именованных 01 + 3 поименованных 02 + 3 Remark 03.
- **Как перепроверить.** `grep -n "theorem <имя>" math/lean/*.lean` (или `grep -rn "<имя>" math/lean`).
  Для всех CONFIRMED/LIKELY имена в колонке «Lean-декларация» найдены grep'ом в указанных файлах.
- **Реестры.** `theorems.md` §XI и `LEAN_STATUS.md` §1 подтверждают rc=0/0 sorry для перечисленных
  файлов (`param_full_close`, `x_alt_*`, `dft3_base2`, `lc_*`, `nine_sym_class`, `variance_th1q`,
  `weiferich_witnesses`, `reptend_nk`, `reptend_n3`, `midy_general`, `kaprekar_lean` и т.д.);
  новые файлы (`costas`, `pell_*`, `ec1_witnesses`, `sg_kaprekar_lean`, `rds_ramanujan`) —
  по `LEANIFY_STATUS_2026-09-14.md` / `LEANIFY_PLAN.md` и заголовкам файлов.

---

*Аудит read-only: статьи и `.lean` не изменялись. Файл: `math/THEOREMS_LEAN_MAP_A.md`.*
