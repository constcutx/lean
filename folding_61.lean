import Mathlib

open scoped BigOperators

-- ============================================================
-- folding_61.lean — ФОЛДИНГ ПО МОДУЛЮ 2⁶¹−1 (LEANIFY §100, агент A11)
-- ============================================================
-- Корректность блочного приведения БЕЗ деления:
--     X = Σ_i 2^(61·i)·x_i  (61-битные блоки x_i)
--   ⟹ X ≡ Σ_i x_i   (mod 2⁶¹−1),
-- т.е. приведение по 61-битным блокам — это сумма блоков. В железе
-- `x % 2⁶¹ = x & (2⁶¹−1)` (маска) и `x / 2⁶¹ = x >> 61` (сдвиг), поэтому
-- каждый шаг фолдинга `x ↦ (x & M) + (x >> 61)` — одно сложение 61-битных
-- слов. Модуль `2⁶¹−1 = 2305843009213693951` — простое Мерсенна, типовой
-- модуль быстрых хешей и DWT-арифметики.
-- Обобщение: `b^k − 1` вместо `2⁶¹−1` (§1). Связь с casting out nines
-- (k = 1, b = 10: блоки = цифры, Σ цифр ≡ число mod 9) — §5.
--
-- Численные источники (ROTARITH): ath/research/rotational_arithmetic.md
-- §3.1, §5 и rotational_arithmetic_run.txt:
--   • 100 000-битное число mod 2⁶¹−1 — 1639 сложений 61-битных слов
--     (1639 фолдингов, деления нет);
--   • a·b (122 бита) mod 2⁶¹−1 — 2 фолдинга; 244-битное число — 3 фолдинга;
--   • блок-сумма mod (b^k−1) = «casting out nines» (k=6: e2e ×3.6, T=10⁵);
--   • ускорения поворотов ×28…×465 против арифметики кольца (T=10⁴).
--
-- БЕЗ sorry/axiom/native_decide. Реестры проекта не изменяются.
-- ============================================================

namespace Folding61

/-! ## §1. Блочное приведение по модулю b^k − 1 -/

/-- БАЗОВЫЙ ФАКТ: `b^k ≡ 1 [MOD b^k − 1]` — блоковый множитель «обнуляется»
по модулю Мерсенна `b^k − 1`. Доказательство: `b^k = (b^k − 1) + 1`,
и `(b^k − 1) ∣ (b^k − 1)`. -/
theorem pow_modEq_one (b k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    b ^ k ≡ 1 [MOD b ^ k - 1] := by
  have h1 : 1 ≤ b ^ k := by
    have h := pow_pos (by omega : 0 < b) k
    omega
  exact ((Nat.modEq_iff_dvd' h1).mpr dvd_rfl).symm

/-- Следствие: каждый блоковый множитель `b^(k·i)` сравним с 1
по модулю `b^k − 1` (индукция по числу блоков i). -/
theorem pow_mul_modEq_one (b k i : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    b ^ (k * i) ≡ 1 [MOD b ^ k - 1] := by
  induction i with
  | zero =>
      have h : b ^ (k * 0) = 1 := by rw [Nat.mul_zero, pow_zero]
      rw [h]
  | succ i ih =>
      have h : b ^ (k * (i + 1)) = b ^ (k * i) * b ^ k := by
        rw [Nat.mul_succ, Nat.pow_add b (k * i) k]
      rw [h]
      simpa using ih.mul (pow_modEq_one b k hb hk)

/-- ЛЕММА КОРРЕКТНОСТИ БЛОЧНОГО ПРИВЕДЕНИЯ (общая форма, модуль `b^k − 1`).
Если `N`-блочное число записано как `X = Σ_i b^(k·i)·x_i`, то
`X ≡ Σ_i x_i (mod b^k − 1)`: каждый блоковый множитель заменяется на 1.
Именно это делает фолдинг; деление при этом не нужно. -/
theorem blocks_modEq_sum (b k N : ℕ) (x : ℕ → ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range N, b ^ (k * i) * x i) ≡
      (∑ i ∈ Finset.range N, x i) [MOD b ^ k - 1] := by
  refine Nat.ModEq.sum fun i _ => ?_
  have h : b ^ (k * i) * x i ≡ 1 * x i [MOD b ^ k - 1] :=
    (pow_mul_modEq_one b k i hb hk).mul (Nat.ModEq.refl (x i))
  simpa using h

/-- ТОЧНОСТЬ: если сумма блоков уже меньше модуля, она И ЕСТЬ остаток —
фолдинг завершён (дальнейшие приведения не нужны). -/
theorem blocks_mod_eq_sum_of_lt (b k N : ℕ) (x : ℕ → ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hsum : (∑ i ∈ Finset.range N, x i) < b ^ k - 1) :
    (∑ i ∈ Finset.range N, b ^ (k * i) * x i) % (b ^ k - 1) =
      ∑ i ∈ Finset.range N, x i := by
  have h := blocks_modEq_sum b k N x hb hk
  rw [Nat.ModEq] at h
  rwa [Nat.mod_eq_of_lt hsum] at h

/-- Двухблочная форма (произвольные b, k): `b^k·x1 + x0 ≡ x1 + x0`.
Это шаг фолдинга для числа из двух блоков: `x1` — старший, `x0` — младший. -/
theorem blocks_two_modEq (b k x0 x1 : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    b ^ k * x1 + x0 ≡ x1 + x0 [MOD b ^ k - 1] := by
  have h : b ^ k * x1 ≡ x1 [MOD b ^ k - 1] := by
    have hh := (pow_modEq_one b k hb hk).mul (Nat.ModEq.refl x1)
    simpa using hh
  exact h.add_right x0

/-- Трёхблочная форма: `b^(2k)·x2 + b^k·x1 + x0 ≡ x2 + x1 + x0`. -/
theorem blocks_three_modEq (b k x0 x1 x2 : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    b ^ (k * 2) * x2 + b ^ k * x1 + x0 ≡ x2 + x1 + x0 [MOD b ^ k - 1] := by
  have h2 : b ^ (k * 2) * x2 ≡ x2 [MOD b ^ k - 1] := by
    have hh := (pow_mul_modEq_one b k 2 hb hk).mul (Nat.ModEq.refl x2)
    simpa using hh
  have h1 : b ^ k * x1 ≡ x1 [MOD b ^ k - 1] := by
    have hh := (pow_modEq_one b k hb hk).mul (Nat.ModEq.refl x1)
    simpa using hh
  exact (h2.add h1).add_right x0

/-! ## §2. Шаг фолдинга `x ↦ (x % b^k) + (x / b^k)` -/

/-- ШАГ ФОЛДИНГА `foldStep b k x = (x % b^k) + (x / b^k)`.
Для `b = 2`, `k = 61` это `(x & (2⁶¹−1)) + (x >> 61)` — маска и сдвиг,
в железе одно сложение 61-битных слов без деления. -/
def foldStep (b k x : ℕ) : ℕ := x % (b ^ k) + x / (b ^ k)

/-- Шаг фолдинга сохраняет класс вычета: `foldStep b k x ≡ x [MOD b^k − 1]`
(для ВСЕХ x, без граничных условий). -/
theorem foldStep_modEq (b k x : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) :
    foldStep b k x ≡ x [MOD b ^ k - 1] := by
  have h1 : x / (b ^ k) ≡ (x / (b ^ k)) * b ^ k [MOD b ^ k - 1] := by
    have h := (pow_modEq_one b k hb hk).mul_left (x / (b ^ k))
    simpa [mul_one] using h.symm
  rw [foldStep]
  refine (Nat.ModEq.add_left (x % (b ^ k)) h1).trans ?_
  have h2 : x % (b ^ k) + (x / (b ^ k)) * b ^ k = x := Nat.mod_add_div' x (b ^ k)
  simpa [h2] using Nat.ModEq.refl x

/-- Вспомогательное: при `2 ≤ b`, `1 ≤ k` имеем `2 ≤ b^k`. -/
theorem two_le_pow (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) : 2 ≤ b ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 1 ≤ b ^ j := by
    have h := pow_pos (by omega : 0 < b) j
    omega
  calc 2 = 2 * 1 := (Nat.mul_one 2).symm
    _ ≤ b * b ^ j := Nat.mul_le_mul hb h1
    _ = b ^ (1 + j) := by rw [Nat.pow_add b 1 j, pow_one]

/-- СТРОГОЕ УБЫВАНИЕ: пока число не «одноблочно» (`b^k ≤ x`), шаг фолдинга
строго уменьшает его — цикл фолдинга завершается. -/
theorem foldStep_lt (b k x : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (hx : b ^ k ≤ x) :
    foldStep b k x < x := by
  have hM2 : 2 ≤ b ^ k := two_le_pow b k hb hk
  have hq : 0 < x / (b ^ k) := Nat.div_pos hx (by omega)
  have hqM : x / (b ^ k) < (x / (b ^ k)) * b ^ k := by
    calc x / (b ^ k) = (x / (b ^ k)) * 1 := (Nat.mul_one _).symm
      _ < (x / (b ^ k)) * b ^ k :=
          Nat.mul_lt_mul_of_pos_left (by omega : 1 < b ^ k) hq
  have hdecomp : x = (x / (b ^ k)) * b ^ k + x % (b ^ k) :=
    (Nat.div_add_mod' x (b ^ k)).symm
  rw [foldStep]
  omega

/-- СТАБИЛЬНОСТЬ: одноблочное число (`x < b^k`) фолдинг не меняет. -/
theorem foldStep_stable (b k x : ℕ) (hx : x < b ^ k) : foldStep b k x = x := by
  rw [foldStep, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, add_zero]

/-- ГРАНИЧНЫЙ СЛУЧАЙ «ВСЕ ЕДИНИЦЫ»: `b^k − 1` — неподвижная точка фолдинга
(как вычет это 0). -/
theorem foldStep_ones (b k : ℕ) (hb : 1 ≤ b) :
    foldStep b k (b ^ k - 1) = b ^ k - 1 := by
  apply foldStep_stable
  have h : 0 < b ^ k := pow_pos (by omega : 0 < b) k
  omega

/-- ОДИН ШАГ на двухблочном числе: если младший блок `x0 < b^k`, то
`foldStep b k (b^k·x1 + x0) = x0 + x1` — в точности сумма блоков
(для b = 2 это `(x0 + x1)` из маски и сдвига). -/
theorem foldStep_two_blocks (b k x0 x1 : ℕ) (hb : 1 ≤ b) (h0 : x0 < b ^ k) :
    foldStep b k (b ^ k * x1 + x0) = x0 + x1 := by
  rw [foldStep, Nat.mul_add_mod, Nat.mod_eq_of_lt h0,
    Nat.mul_add_div (pow_pos (by omega : 0 < b) k) x1 x0,
    Nat.div_eq_of_lt h0, add_zero]

/-! ### §2.1 Витрины шага фолдинга (малые числа) -/

/-- Витрина (b = 2, k = 8): 16-битное число 43981 = 171·256 + 205
(блоки 0xAB = 171, 0xCD = 205); прямой остаток mod 255 = 121 = 0x79. -/
theorem byte_mod : (171 * 256 + 205) % 255 = 121 := by norm_num

/-- Первый фолдинг: 205 + 171 = 376 (<< 2^16, но ещё ≥ 255). -/
theorem byte_fold_first : foldStep 2 8 (171 * 256 + 205) = 376 := by decide

/-- Второй фолдинг: 376 = 1·256 + 120 → 1 + 120 = 121 < 255 — готово. -/
theorem byte_fold_second : foldStep 2 8 376 = 121 := by decide

/-- То же цепочкой: два фолдинга дают точный остаток. -/
theorem byte_two_folds : (foldStep 2 8)^[2] (171 * 256 + 205) = 121 := by decide

/-! ## §3. Специализация: модуль 2⁶¹ − 1 -/

/-- ФОЛДИНГ 2⁶¹−1 (главная форма): число `X = Σ_i 2^(61·i)·x_i` сравнимо
с суммой 61-битных блоков по модулю `2⁶¹−1`. -/
theorem fold61 (N : ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ Finset.range N, 2 ^ (61 * i) * x i) ≡
      (∑ i ∈ Finset.range N, x i) [MOD 2 ^ 61 - 1] :=
  blocks_modEq_sum 2 61 N x (by norm_num) (by norm_num)

/-- Два блока: `2⁶¹·x1 + x0 ≡ x1 + x0 (mod 2⁶¹−1)`. -/
theorem fold61_two (x0 x1 : ℕ) :
    2 ^ 61 * x1 + x0 ≡ x1 + x0 [MOD 2 ^ 61 - 1] :=
  blocks_two_modEq 2 61 x0 x1 (by norm_num) (by norm_num)

/-- Три блока: `2¹²²·x2 + 2⁶¹·x1 + x0 ≡ x2 + x1 + x0 (mod 2⁶¹−1)`. -/
theorem fold61_three (x0 x1 x2 : ℕ) :
    2 ^ (61 * 2) * x2 + 2 ^ 61 * x1 + x0 ≡ x2 + x1 + x0 [MOD 2 ^ 61 - 1] :=
  blocks_three_modEq 2 61 x0 x1 x2 (by norm_num) (by norm_num)

/-- ТОЧНОСТЬ для двух блоков: если сумма блоков меньше модуля, она и есть
остаток (один фолдинг — окончательный). -/
theorem fold61_two_exact (x0 x1 : ℕ) (h : x1 + x0 < 2 ^ 61 - 1) :
    (2 ^ 61 * x1 + x0) % (2 ^ 61 - 1) = x1 + x0 := by
  have hmod := fold61_two x0 x1
  rw [Nat.ModEq, Nat.mod_eq_of_lt h] at hmod
  exact hmod

/-! ### §3.1 Витрины 2⁶¹−1 (norm_num) -/

/-- Витрина: `2⁶¹ ≡ 1 (mod 2⁶¹−1)`. -/
theorem showcase_61_pow : 2 ^ 61 ≡ 1 [MOD 2 ^ 61 - 1] :=
  pow_modEq_one 2 61 (by norm_num) (by norm_num)

/-- Витрина (два блока): число `2⁶¹·12345 + 6789` → остаток 19134. -/
theorem showcase_61_two : (2 ^ 61 * 12345 + 6789) % (2 ^ 61 - 1) = 19134 := by
  norm_num

/-- Та же витрина через лемму точности: 19134 = 12345 + 6789. -/
theorem showcase_61_two' : (2 ^ 61 * 12345 + 6789) % (2 ^ 61 - 1) = 12345 + 6789 :=
  fold61_two_exact 6789 12345 (by norm_num)

/-- Шаг фолдинга на той же витрине: сумма блоков 6789 + 12345. -/
theorem showcase_61_two_fold :
    foldStep 2 61 (2 ^ 61 * 12345 + 6789) = 6789 + 12345 :=
  foldStep_two_blocks 2 61 6789 12345 (by norm_num) (by norm_num)

/-- Витрина (три блока): `2¹²²·7 + 2⁶¹·11 + 13` → 7 + 11 + 13 = 31. -/
theorem showcase_61_three :
    (2 ^ (61 * 2) * 7 + 2 ^ 61 * 11 + 13) % (2 ^ 61 - 1) = 31 := by
  norm_num

/-- Граничная витрина: `(2⁶¹−1) mod (2⁶¹−1) = 0` (класс нуля). -/
theorem showcase_61_ones : (2 ^ 61 - 1) % (2 ^ 61 - 1) = 0 := Nat.mod_self _

/-! ### §3.2 Счётчики блоков (числа ROTARITH-прогона) -/

/-- 100 000-битное число = 1640 блоков по 61 биту (100000 = 61·1639 + 21). -/
theorem blocks_100000 : (100000 + 61 - 1) / 61 = 1640 := by norm_num

/-- Линейная блок-сумма 1640 блоков — 1639 сложений; ровно «1639» из
ROTARITH (1639 сложений 61-битных слов, деления нет). -/
theorem additions_100000 : (100000 + 61 - 1) / 61 - 1 = 1639 := by norm_num

/-- 244-битное число = 4 блока → 3 сложения («3 фолдинга» ROTARITH). -/
theorem folds_244 : (244 + 61 - 1) / 61 - 1 = 3 := by norm_num

/-! ## §4. Итерации фолдинга: сходимость к каноническому остатку -/

/-- Итерация фолдинга сохраняет класс вычета:
`(foldStep b k)^[n] x ≡ x [MOD b^k − 1]`. -/
theorem fold_iter_modEq (b k : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (n x : ℕ) :
    (foldStep b k)^[n] x ≡ x [MOD b ^ k - 1] := by
  induction n with
  | zero => exact Nat.ModEq.refl x
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (foldStep_modEq b k _ hb hk).trans ih

/-- СХОДИМОСТЬ: за конечное число шагов фолдинг приводит X к «однословному»
`r < b^k`, сравнимому с X по модулю `b^k − 1` (сильная индукция;
на каждом шаге число строго убывает, `foldStep_lt`). -/
theorem exists_fold_lt (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (X : ℕ) :
    ∃ n r, r = (foldStep b k)^[n] X ∧ r < b ^ k ∧ r ≡ X [MOD b ^ k - 1] := by
  induction X using Nat.strongRecOn with
  | ind X ih =>
      by_cases hX : X < b ^ k
      · exact ⟨0, X, rfl, hX, Nat.ModEq.refl X⟩
      · have hlt : foldStep b k X < X := foldStep_lt b k X hb hk (by omega)
        obtain ⟨n, r, hr, hrb, hmod⟩ := ih (foldStep b k X) hlt
        refine ⟨n + 1, r, ?_, hrb, hmod.trans (foldStep_modEq b k X (by omega) hk)⟩
        rw [Function.iterate_succ_apply]
        exact hr

/-- КАНОНИЧНОСТЬ: результат фолдинга `r` даёт канонический остаток:
`r % (b^k − 1) = X % (b^k − 1)`. Остаётся один финальный «заворот»
`r = b^k − 1 ↦ 0` (граничный случай всех единиц). -/
theorem fold_exists_canonical (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (X : ℕ) :
    ∃ n, (foldStep b k)^[n] X < b ^ k ∧
      (foldStep b k)^[n] X % (b ^ k - 1) = X % (b ^ k - 1) := by
  obtain ⟨n, r, hr, hrb, hmod⟩ := exists_fold_lt b k hb hk X
  refine ⟨n, ?_, ?_⟩
  · rwa [← hr]
  · have h : r % (b ^ k - 1) = X % (b ^ k - 1) := hmod
    rwa [← hr]

/-- Если финальное слово `r ≠ b^k − 1`, то оно В ТОЧНОСТИ равно остатку
`X % (b^k − 1)` (без финального заворота). -/
theorem fold_eq_remainder_of_ne (b k : ℕ) (hb : 2 ≤ b) (hk : 1 ≤ k) (X : ℕ) :
    ∀ n r, r = (foldStep b k)^[n] X → r < b ^ k → r ≠ b ^ k - 1 →
      r ≡ X [MOD b ^ k - 1] → r = X % (b ^ k - 1) := by
  intro n r _ hrb hne hmod
  have h : r % (b ^ k - 1) = X % (b ^ k - 1) := hmod
  have hM2 : 2 ≤ b ^ k := two_le_pow b k hb hk
  have hrlt : r < b ^ k - 1 := by omega
  rw [Nat.mod_eq_of_lt hrlt] at h
  exact h

/-- Специализация §4 на 2⁶¹−1: фолдинг приводит любое X к 61-битному слову. -/
theorem fold61_reduces (X : ℕ) :
    ∃ n r, r = (foldStep 2 61)^[n] X ∧ r < 2 ^ 61 ∧ r ≡ X [MOD 2 ^ 61 - 1] :=
  exists_fold_lt 2 61 (by norm_num) (by norm_num) X

/-- Специализация §4 на 2⁶¹−1 (канонический остаток). -/
theorem fold61_canonical (X : ℕ) :
    ∃ n, (foldStep 2 61)^[n] X < 2 ^ 61 ∧
      (foldStep 2 61)^[n] X % (2 ^ 61 - 1) = X % (2 ^ 61 - 1) :=
  fold_exists_canonical 2 61 (by norm_num) (by norm_num) X

/-! ## §5. Связь с casting out nines (k = 1, b = 10) -/

/-- CASTING OUT NINES (mathlib `Nat.modEq_nine_digits_sum`):
`n ≡ сумма цифр(n) [MOD 9]`. Это блок-приведение при k = 1: цифры —
однозначные блоки в базе 10. -/
theorem casting_out_nines (n : ℕ) : n ≡ (Nat.digits 10 n).sum [MOD 9] :=
  Nat.modEq_nine_digits_sum n

/-- Общая форма (mathlib `Nat.modEq_digits_sum`): если база `b'` сравнима
с 1 по модулю `b`, то сумма цифр записи по базе `b'` сравнима с числом
по модулю `b` (b = 9, b' = 10 — классическое правило девяток). -/
theorem casting_out_nines_general (b b' : ℕ) (h : b' % b = 1) (n : ℕ) :
    n ≡ (Nat.digits b' n).sum [MOD b] :=
  Nat.modEq_digits_sum b b' h n

/-- k = 1 в лемме блочного приведения: сумма «одноразрядных блоков»
сравнима с числом по модулю `b − 1`. -/
theorem blocks_one_modEq (b N : ℕ) (x : ℕ → ℕ) (hb : 1 ≤ b) :
    (∑ i ∈ Finset.range N, b ^ i * x i) ≡
      (∑ i ∈ Finset.range N, x i) [MOD b - 1] := by
  simpa using blocks_modEq_sum b 1 N x hb (by norm_num)

/-- Витрина: сумма цифр 142857 = 27. -/
theorem nines_digits_sum_142857 : (Nat.digits 10 142857).sum = 27 := by decide

/-- Витрина: 142857 ≡ 27 [MOD 9] (девятки выбрасываются). -/
theorem nines_142857 : (142857 : ℕ) ≡ 27 [MOD 9] := by
  have h := Nat.modEq_nine_digits_sum 142857
  rwa [nines_digits_sum_142857] at h

/-- 9 ∣ 142857. -/
theorem nine_dvd_142857 : 9 ∣ 142857 := by norm_num

/-- k = 1, b = 10: шаг фолдинга `x ↦ x%10 + x/10` — это и есть выбрасывание
девяток (ср. `Nat.modEq_nine_digits_sum`). -/
theorem nine_fold_step (n : ℕ) : foldStep 10 1 n ≡ n [MOD 9] :=
  foldStep_modEq 10 1 n (by norm_num) (by norm_num)

/-- ЦЕПОЧКА ФОЛДИНГА цифр: 142857 → 14292 → 1431 → 144 → 18 → 9
(пять шагов «последняя цифра + хвост»); 9 ≡ 0 (mod 9). -/
theorem fold_chain_142857 : (foldStep 10 1)^[5] 142857 = 9 := by decide

/-- Цепочка сохраняет класс вычета: итог 9 ≡ 142857 (mod 9). -/
theorem fold_chain_142857_modEq :
    (foldStep 10 1)^[5] 142857 ≡ 142857 [MOD 9] :=
  fold_iter_modEq 10 1 (by norm_num) (by norm_num) 5 142857

/-- Стабилизация: 9 = 10 − 1 — неподвижная точка («все девятки»). -/
theorem fold_stable_nine : foldStep 10 1 9 = 9 := by
  have h := foldStep_ones 10 1 (by norm_num)
  norm_num at h
  exact h

/-- Мост: 9 ≡ 142857 (mod 9) — итог цепочки равен классу исходного числа. -/
theorem nines_chain_eq : (9 : ℕ) ≡ 142857 [MOD 9] := by
  have h := fold_chain_142857_modEq
  rw [fold_chain_142857] at h
  exact h

/-- 9 — класс нуля по модулю 9. -/
theorem nine_modEq_zero : (9 : ℕ) ≡ 0 [MOD 9] := by decide

/-- Блочная сумма k = 6 (модуль 999999 = 10⁶−1): запись
`142857142857 = 10⁶·142857 + 142857` сравнима с `142857 + 142857`. -/
theorem block6_modEq :
    10 ^ 6 * 142857 + 142857 ≡ 142857 + 142857 [MOD 10 ^ 6 - 1] :=
  blocks_two_modEq 10 6 142857 142857 (by norm_num) (by norm_num)

/-- Витрина k = 6: остаток `142857142857 mod 999999 = 285714 = 142857 + 142857`
(истинная сумма блоков меньше модуля — фолдинг точный). -/
theorem block6_mod : (142857142857 : ℕ) % 999999 = 285714 := by norm_num

/-- Тот же фолдинг шагом: `foldStep 10 6 142857142857 = 285714`. -/
theorem block6_fold : foldStep 10 6 142857142857 = 285714 := by
  rw [foldStep]
  norm_num

/-- Разложение на блоки: 142857142857 = 10⁶·142857 + 142857. -/
theorem block6_decomp : 142857142857 = 142857 * 10 ^ 6 + 142857 := by norm_num

/-! ## §6. Честный TODO (за рамками файла) -/

-- 1) ПРОИЗВОДИТЕЛЬНОСТЬ. Замеры ROTARITH (×28…×465 для поворотов,
--    ×3.6 e2e для блок-суммы k=6, 1639 сложений для 100000 бит, 3 фолдинга
--    для 244 бит) — эмпирика; здесь формализованы только арифметические
--    счётчики блоков/сложений (§3.2), не тайминги.
-- 2) БИТОВЫЙ СЛОЙ. Тождества `x % 2^k = x &&& (2^k − 1)` и `x / 2^k = x >>> k`
--    — отдельный слой Nat-битовых операций; здесь `%`/`/` — их математическая
--    модель (в железе это маска и сдвиг).
-- 3) ЧИСЛО ШАГОВ. Оценка «сколько именно фолдингов» (≈ ℓ/k для ℓ-битного
--    числа, линейная блок-сумма) в файле не формализована: доказано
--    существование конечного числа шагов (`exists_fold_lt`), а не его оценка.
-- 4) ПРОСТОТА 2⁶¹−1 (простое Мерсенна) — вне этого файла (см. ferma_mersenne).

end Folding61
