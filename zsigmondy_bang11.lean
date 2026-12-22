import Mathlib
import zsigmondy_bang10

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false

/-!
# Bang's theorem — component 11: ядро Ш4 (оценки значений `Φ_n(a,b)`)

Одиннадцатая компонента серии (`zsigmondy_bang_pilot.lean` … `zsigmondy_bang10.lean`).
Компоненты 7–8 закрыли полиномиальный слой **Ш1** (гомогенизированный
`cyclotomic₂ n R = (cyclotomic n R).homogenize (φ n)`, БВ-разложение, телескопы,
степени), компонента 9 — **Ш2** (мост `q ∣ Φ_n(x,y) ⟺ orderOf (x/y) = n`),
компонента 10 — **Ш3** (показатели `v_q(Φ_n)`, критерий
`n = q^{v_q(n)}·orderOf (x/y)` для нечётных `q`).

Эта компонента закрывает **Ш4 — арифметические оценки значений** (порт §Real/§Int
draft-PR #28895 на наш API серии):

* `Φ_n(a,b) = Φ_n(a/b)·b^{φ(n)}` над полем (Ш1) + mathlib-оценки
  `sub_one_pow_totient_lt_cyclotomic_eval`, `sub_one_pow_totient_le_cyclotomic_eval`,
  `cyclotomic_eval_lt_add_one_pow_totient` дают над `ℝ`:
  * ⭐ `(a−b)^{φ(n)} < Φ_n(a,b)` при `1 < n`, `0 < b < a` (строгая нижняя);
  * `(a−b)^{φ(n)} ≤ Φ_n(a,b)` без ограничения на `n` (нестрогая нижняя);
  * ⭐ `Φ_n(a,b) < (a+b)^{φ(n)}` при `2 < n`, `0 < b < a` (строгая верхняя);
  * `Φ_n(a,b) ≤ (a+b)^{φ(n)}` без ограничения на `n` (нестрогая верхняя);
  * `0 < Φ_n(a,b)` (положительность);
* перенос на `ℤ` (каст-слой `intCast_eval_cyclotomic₂_real`): те же пять оценок
  в целых (`sub_pow_totient_lt_eval_cyclotomic₂_int`, `…_le_…`,
  `eval_cyclotomic₂_lt_add_pow_totient_int`, `…_le_…`, `eval_cyclotomic₂_pos_int`);
* следствия «обособленные» для сборки Биркгофа–Вандивера (Ш5):
  `1 < Φ_n(a,b)` (при `1 < n`), `Φ_n(a,b) ≠ 1`, `2 ≤ Φ_n(a,b)`,
  `2^{φ(n)} ≤ Φ_n(a,b)` при `a − b ≥ 2` (граница «двойки» для
  `2^{p−1} < p`-противоречия);
* витрины (ядро/`norm_num`, без нативных решателей).

Честный статус: теорема Банга (`BangStatement`) здесь не утверждается; хвост Ш3
(`q = 2`) и сборка Ш5 (BV-противоречие + исключения) — следующие волны.
Отчёт: `ath/research/zsigmondy_pr11_report.md`.
-/

namespace ZsigmondyBang11

open Polynomial MvPolynomial ZsigmondyBang7 ZsigmondyBang8 ZsigmondyBang9 ZsigmondyBang10

-- ============================================================
-- §0. КАСТ-СЛОЙ ℤ → ℝ ДЛЯ ЗНАЧЕНИЙ Φ_n
-- ============================================================

/-- Приведение значения `Φ_n(a,b)` над `ℤ` в `ℝ`:
`↑(Φ_n(a,b)) = Φ_n(↑a, ↑b)` (частный случай `eval_map_cyclotomic₂` из Ш2
при `f = Int.castRingHom ℝ`). Служит мостом для оценок: все неравенства
доказываются над `ℝ`, затем возвращаются в `ℤ`. -/
theorem intCast_eval_cyclotomic₂_real (n : ℕ) (a b : ℤ) :
    ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      = MvPolynomial.eval ![(a : ℝ), (b : ℝ)] (cyclotomic₂ n ℝ) := by
  have h : (fun i : Fin 2 => (((![a, b] i : ℤ) : ℝ))) = ![(a : ℝ), (b : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  simpa [h] using eval_map_cyclotomic₂ (Int.castRingHom ℝ) n ![a, b]

-- ============================================================
-- §1. ОЦЕНКИ НАД ℝ (ядро Ш4)
-- ============================================================

/-- ⭐ **Строгая нижняя оценка над `ℝ`** (ядро Ш4; аналог #28895
`sub_pow_totient_lt_eval_cyclotomic₂_real`): при `1 < n` и `0 < b < a`

`(a − b)^{φ(n)} < Φ_n(a, b)`.

Доказательство: `Φ_n(a,b) = Φ_n(a/b)·b^{φ(n)}` (Ш1, `eval_cyclotomic₂`), слева
`(a−b)^{φ(n)} = (a/b − 1)^{φ(n)}·b^{φ(n)}`, а mathlib-лемма
`sub_one_pow_totient_lt_cyclotomic_eval` даёт `(a/b − 1)^{φ(n)} < Φ_n(a/b)`
(так как `a/b > 1`); умножение на `b^{φ(n)} > 0` сохраняет строгость. -/
theorem sub_pow_totient_lt_eval_cyclotomic₂_real {n : ℕ} {a b : ℝ} (hn : 1 < n)
    (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc (a - b) ^ n.totient
      = (a / b - 1) ^ n.totient * b ^ n.totient := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ a hb']
    _ < (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        mul_lt_mul_of_pos_right (sub_one_pow_totient_lt_cyclotomic_eval (by omega) hq)
          (pow_pos hb _)
    _ = MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := (eval_cyclotomic₂ n a b hb').symm

/-- **Нестрогая нижняя оценка над `ℝ`** (без ограничения на `n`; случай `n ≤ 1`
поглощён `∀ n`-версией mathlib): `(a − b)^{φ(n)} ≤ Φ_n(a, b)` при `0 < b < a`. -/
theorem sub_pow_totient_le_eval_cyclotomic₂_real {n : ℕ} {a b : ℝ} (hab : b < a)
    (hb : 0 < b) :
    (a - b) ^ n.totient ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc (a - b) ^ n.totient
      = (a / b - 1) ^ n.totient * b ^ n.totient := by
        rw [← mul_pow, sub_mul, one_mul, div_mul_cancel₀ a hb']
    _ ≤ (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        mul_le_mul_of_nonneg_right (sub_one_pow_totient_le_cyclotomic_eval hq n)
          (pow_pos hb _).le
    _ = MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) := (eval_cyclotomic₂ n a b hb').symm

/-- ⭐ **Строгая верхняя оценка над `ℝ`** (аналог #28895
`eval_cyclotomic₂_lt_add_pow_totient_real`): при `2 < n` и `0 < b < a`

`Φ_n(a, b) < (a + b)^{φ(n)}`.

Доказательство: `Φ_n(a/b) < (a/b + 1)^{φ(n)}` (mathlib
`cyclotomic_eval_lt_add_one_pow_totient`) и умножение на `b^{φ(n)} > 0`. -/
theorem eval_cyclotomic₂_lt_add_pow_totient_real {n : ℕ} {a b : ℝ} (hn : 2 < n)
    (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) < (a + b) ^ n.totient := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hq : 1 < a / b := (one_lt_div hb).mpr hab
  calc MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ)
      = (Polynomial.cyclotomic n ℝ).eval (a / b) * b ^ n.totient :=
        eval_cyclotomic₂ n a b hb'
    _ < (a / b + 1) ^ n.totient * b ^ n.totient :=
        mul_lt_mul_of_pos_right (cyclotomic_eval_lt_add_one_pow_totient (by omega) hq)
          (pow_pos hb _)
    _ = (a + b) ^ n.totient := by
        rw [← mul_pow]
        congr 1
        rw [add_mul, one_mul, div_mul_cancel₀ a hb']

/-- **Нестрогая верхняя оценка над `ℝ`**: `Φ_n(a, b) ≤ (a + b)^{φ(n)}` при
`0 < b < a`; случаи `n = 0, 1, 2` разбираются вручную (там верхняя оценка —
тождество или прямая арифметика), для `n > 2` работает строгая версия. -/
theorem eval_cyclotomic₂_le_add_pow_totient_real {n : ℕ} {a b : ℝ} (hab : b < a)
    (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) ≤ (a + b) ^ n.totient := by
  rcases le_or_gt n 2 with h | h
  · interval_cases n
    · simp [cyclotomic₂_zero]
    · simp [cyclotomic₂_one]
      linarith [hb.le]
    · simp [cyclotomic₂_two]
  · exact (eval_cyclotomic₂_lt_add_pow_totient_real h hab hb).le

/-- **Положительность над `ℝ`**: при `0 < b < a` значение `Φ_n(a,b)` положительно
(следует из нестрогой нижней оценки: `0 < (a−b)^{φ(n)} ≤ Φ_n(a,b)`). -/
theorem eval_cyclotomic₂_pos_real {n : ℕ} {a b : ℝ} (hab : b < a) (hb : 0 < b) :
    0 < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℝ) :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hab) _) (sub_pow_totient_le_eval_cyclotomic₂_real hab hb)

-- ============================================================
-- §2. ОЦЕНКИ НАД ℤ (перенос каст-слоем §0)
-- ============================================================

/-- ⭐ **Строгая нижняя оценка в `ℤ`** (ключевая для сборки Ш5; аналог #28895
`sub_pow_totient_lt_eval_cyclotomic₂_int`): при `1 < n`, `0 < b < a`

`(a − b)^{φ(n)} < Φ_n(a, b)`.

Перенос: неравенство доказывается над `ℝ` (лемма §1), затем возвращается по
`Int.cast_lt` (каст-слой `intCast_eval_cyclotomic₂_real`, приведение
`Int.cast_pow`/`Int.cast_sub`). -/
theorem sub_pow_totient_lt_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hn : 1 < n)
    (hab : b < a) (hb : 0 < b) :
    (a - b) ^ n.totient < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have hcast : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : (((a - b) ^ n.totient : ℤ) : ℝ)
      < ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_pow, hcast, intCast_eval_cyclotomic₂_real]
    convert sub_pow_totient_lt_eval_cyclotomic₂_real hn hab' hb'
  exact_mod_cast hreal

/-- **Нестрогая нижняя оценка в `ℤ`** (без ограничения на `n`): при `0 < b < a`
`(a − b)^{φ(n)} ≤ Φ_n(a, b)`. -/
theorem sub_pow_totient_le_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hab : b < a)
    (hb : 0 < b) :
    (a - b) ^ n.totient ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have hcast : ((a - b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : (((a - b) ^ n.totient : ℤ) : ℝ)
      ≤ ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_pow, hcast, intCast_eval_cyclotomic₂_real]
    convert sub_pow_totient_le_eval_cyclotomic₂_real hab' hb'
  exact_mod_cast hreal

/-- **Положительность в `ℤ`**: при `0 < b < a` значение `Φ_n(a,b)` положительно
(следует из нестрогой нижней оценки и `(a−b)^{φ(n)} > 0`). -/
theorem eval_cyclotomic₂_pos_int {n : ℕ} {a b : ℤ} (hab : b < a) (hb : 0 < b) :
    0 < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
  lt_of_lt_of_le (pow_pos (by omega : (0 : ℤ) < a - b) _) (sub_pow_totient_le_eval_cyclotomic₂_int hab hb)

/-- ⭐ **Строгая верхняя оценка в `ℤ`**: при `2 < n`, `0 < b < a`
`Φ_n(a, b) < (a + b)^{φ(n)}` (используется в разборе исключений Ш5). -/
theorem eval_cyclotomic₂_lt_add_pow_totient_int {n : ℕ} {a b : ℤ} (hn : 2 < n)
    (hab : b < a) (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) < (a + b) ^ n.totient := by
  have hcast : ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      < (((a + b) ^ n.totient : ℤ) : ℝ) := by
    rw [intCast_eval_cyclotomic₂_real, Int.cast_pow, hcast]
    convert eval_cyclotomic₂_lt_add_pow_totient_real hn hab' hb'
  exact_mod_cast hreal

/-- **Нестрогая верхняя оценка в `ℤ`**: `Φ_n(a, b) ≤ (a + b)^{φ(n)}` при
`0 < b < a`. -/
theorem eval_cyclotomic₂_le_add_pow_totient_int {n : ℕ} {a b : ℤ} (hab : b < a)
    (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) ≤ (a + b) ^ n.totient := by
  have hcast : ((a + b : ℤ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
  have hab' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hab
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hreal : ((MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) : ℤ) : ℝ)
      ≤ (((a + b) ^ n.totient : ℤ) : ℝ) := by
    rw [intCast_eval_cyclotomic₂_real, Int.cast_pow, hcast]
    convert eval_cyclotomic₂_le_add_pow_totient_real hab' hb'
  exact_mod_cast hreal

-- ============================================================
-- §3. СЛЕДСТВИЯ ДЛЯ СБОРКИ Ш5 (знак, ≠ 1, граница двойки)
-- ============================================================

/-- При `1 < n` и `0 < b < a` значение строго больше `1`
(`1 = 1^{φ(n)} ≤ (a−b)^{φ(n)} < Φ_n(a,b)`). Это ровно та форма, в которой
`Φ ≠ 1` нужно финальному аргументу Биркгофа–Вандивера. -/
theorem one_lt_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hn : 1 < n) (hab : b < a)
    (hb : 0 < b) :
    1 < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
  calc (1 : ℤ) ≤ (a - b) ^ n.totient :=
        one_le_pow₀ (show (1 : ℤ) ≤ a - b by omega)
    _ < MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
        sub_pow_totient_lt_eval_cyclotomic₂_int hn hab hb

/-- `Φ_n(a,b) ≠ 1` — следствие `one_lt_eval_cyclotomic₂_int`. -/
theorem ne_one_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hn : 1 < n) (hab : b < a)
    (hb : 0 < b) :
    MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) ≠ 1 :=
  ne_of_gt (one_lt_eval_cyclotomic₂_int hn hab hb)

/-- `2 ≤ Φ_n(a,b)` при `1 < n`, `0 < b < a` (в `ℤ` из `1 < Φ`). -/
theorem two_le_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hn : 1 < n) (hab : b < a)
    (hb : 0 < b) :
    2 ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have h := one_lt_eval_cyclotomic₂_int hn hab hb
  omega

/-- **Граница «двойки»** (`a − b ≥ 2`): `2^{φ(n)} ≤ Φ_n(a, b)` — специализация
нестрогой нижней оценки; форма `2^{p−1} ≤ p` из BV-сборки при `n = p` простом. -/
theorem two_pow_totient_le_eval_cyclotomic₂_int {n : ℕ} {a b : ℤ} (hab : b + 2 ≤ a)
    (hb : 0 < b) :
    (2 : ℤ) ^ n.totient ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) := by
  have h2 : (2 : ℤ) ≤ a - b := by omega
  have hab' : b < a := by omega
  calc (2 : ℤ) ^ n.totient ≤ (a - b) ^ n.totient :=
        pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h2 n.totient
    _ ≤ MvPolynomial.eval ![a, b] (cyclotomic₂ n ℤ) :=
        sub_pow_totient_le_eval_cyclotomic₂_int hab' hb

-- ============================================================
-- §4. ВИТРИНЫ (числовые; ядро/norm_num, без нативных решателей)
-- ============================================================

/-- Витрина §2 (положительность): `0 < Φ_6(2,1)` (значение `3`). -/
theorem demo_pos_six :
    0 < MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 6 ℤ) :=
  eval_cyclotomic₂_pos_int (by norm_num) (by norm_num)

/-- Витрина §1 (положительность над `ℝ`): `0 < Φ_6(2,1)`. -/
theorem demo_pos_real_six :
    0 < MvPolynomial.eval ![(2 : ℝ), 1] (cyclotomic₂ 6 ℝ) :=
  eval_cyclotomic₂_pos_real (by norm_num) (by norm_num)

/-- Витрина §3: `1 < Φ_5(2,1)` (значение `31`). -/
theorem demo_one_lt_five :
    1 < MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 5 ℤ) :=
  one_lt_eval_cyclotomic₂_int (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §3: `Φ_6(2,1) ≠ 1` (значение `3`). -/
theorem demo_ne_one_six :
    MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 6 ℤ) ≠ 1 :=
  ne_one_eval_cyclotomic₂_int (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §3: `2 ≤ Φ_8(2,1)` (значение `17`). -/
theorem demo_two_le_eight :
    2 ≤ MvPolynomial.eval ![(2 : ℤ), 1] (cyclotomic₂ 8 ℤ) :=
  two_le_eval_cyclotomic₂_int (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §2 (нижняя строгая): `(3−2)^{φ(3)} = 1 < Φ_3(3,2) = 19`. -/
theorem demo_lower_lt_three_two :
    ((3 : ℤ) - 2) ^ (3 : ℕ).totient < MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 3 ℤ) :=
  sub_pow_totient_lt_eval_cyclotomic₂_int (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §2 (нижняя нестрогая): `(3−1)^{φ(6)} = 4 ≤ Φ_6(3,1) = 7`. -/
theorem demo_lower_le_six_three_one :
    ((3 : ℤ) - 1) ^ (6 : ℕ).totient ≤ MvPolynomial.eval ![(3 : ℤ), 1] (cyclotomic₂ 6 ℤ) :=
  sub_pow_totient_le_eval_cyclotomic₂_int (by norm_num) (by norm_num)

/-- Витрина §2 (верхняя строгая): `Φ_6(3,1) = 7 < (3+1)^{φ(6)} = 16`. -/
theorem demo_upper_lt_six_three_one :
    MvPolynomial.eval ![(3 : ℤ), 1] (cyclotomic₂ 6 ℤ) < ((3 : ℤ) + 1) ^ (6 : ℕ).totient :=
  eval_cyclotomic₂_lt_add_pow_totient_int (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §2 (верхняя нестрогая): `Φ_12(3,2) = 61 ≤ (3+2)^{φ(12)} = 625`. -/
theorem demo_upper_le_twelve_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 12 ℤ) ≤ ((3 : ℤ) + 2) ^ (12 : ℕ).totient :=
  eval_cyclotomic₂_le_add_pow_totient_int (by norm_num) (by norm_num)

/-- Витрина §1 (нижняя строгая над `ℝ`): `(5−1)^{φ(3)} = 16 < Φ_3(5,1) = 31`. -/
theorem demo_lower_lt_real_five :
    ((5 : ℝ) - 1) ^ (3 : ℕ).totient < MvPolynomial.eval ![(5 : ℝ), 1] (cyclotomic₂ 3 ℝ) :=
  sub_pow_totient_lt_eval_cyclotomic₂_real (by norm_num) (by norm_num) (by norm_num)

/-- Витрина §3 (граница двойки): `2^{φ(5)} = 16 ≤ Φ_5(3,1) = 121`. -/
theorem demo_two_pow_le_five_three_one :
    (2 : ℤ) ^ (5 : ℕ).totient ≤ MvPolynomial.eval ![(3 : ℤ), 1] (cyclotomic₂ 5 ℤ) :=
  two_pow_totient_le_eval_cyclotomic₂_int (by norm_num) (by norm_num)

/-- Витрина §2 (сэндвич): `1 < Φ_12(3,2) = 61 < 5^4 = 625`. -/
theorem demo_sandwich_twelve :
    ((3 : ℤ) - 2) ^ (12 : ℕ).totient < MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 12 ℤ)
      ∧ MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 12 ℤ)
          < ((3 : ℤ) + 2) ^ (12 : ℕ).totient :=
  ⟨sub_pow_totient_lt_eval_cyclotomic₂_int (by norm_num) (by norm_num) (by norm_num),
   eval_cyclotomic₂_lt_add_pow_totient_int (by norm_num) (by norm_num) (by norm_num)⟩

/-- Витрина-якорь Ш1 (значение, вычисленное компонентой 7): `Φ_3(3,2) = 19` —
сверка нижней строгой оценки `1 < 19`. -/
theorem demo_value_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 3 ℤ) = 19 :=
  demo_three_three_two

/-- Витрина-якорь Ш1 (значение, вычисленное компонентой 8): `Φ_12(3,2) = 61` —
сверка сэндвича `1 < 61 < 625`. -/
theorem demo_value_twelve_three_two :
    MvPolynomial.eval ![(3 : ℤ), 2] (cyclotomic₂ 12 ℤ) = 61 :=
  demo_twelve_three_two

-- ============================================================
-- §5. ЧЕСТНЫЙ СТАТУС (комментарий)
-- ============================================================
--
-- Закрыто этой компонентой (ядро Ш4 — оценки значений Φ_n(a,b)):
--   * §0: `intCast_eval_cyclotomic₂_real` — каст значения ℤ → ℝ;
--   * §1 (над ℝ): ⭐ `sub_pow_totient_lt_eval_cyclotomic₂_real` (строгая нижняя),
--     `sub_pow_totient_le_eval_cyclotomic₂_real` (нестрогая нижняя),
--     ⭐ `eval_cyclotomic₂_lt_add_pow_totient_real` (строгая верхняя),
--     `eval_cyclotomic₂_le_add_pow_totient_real` (нестрогая верхняя),
--     `eval_cyclotomic₂_pos_real` (положительность);
--   * §2 (над ℤ): те же пять оценок — `sub_pow_totient_lt_eval_cyclotomic₂_int`,
--     `sub_pow_totient_le_eval_cyclotomic₂_int`, `eval_cyclotomic₂_pos_int`,
--     `eval_cyclotomic₂_lt_add_pow_totient_int`,
--     `eval_cyclotomic₂_le_add_pow_totient_int`;
--   * §3: `one_lt_eval_cyclotomic₂_int` (Φ > 1 при 1 < n),
--     `ne_one_eval_cyclotomic₂_int`, `two_le_eval_cyclotomic₂_int`,
--     `two_pow_totient_le_eval_cyclotomic₂_int` (граница «двойки» a−b ≥ 2);
--   * §4: 14 витрин (положительность, Φ > 1, Φ ≠ 1, 2 ≤ Φ, нижние/верхние
--     строгие и нестрогие оценки, сэндвич, граница двойки, якорные значения).
--
-- Математическая опора: `eval_cyclotomic₂` (Ш1) + три mathlib-леммы
-- `sub_one_pow_totient_lt_cyclotomic_eval`, `sub_one_pow_totient_le_cyclotomic_eval`,
-- `cyclotomic_eval_lt_add_one_pow_totient`; перенос ℤ ↔ ℝ — каст-слой §0.
-- Идейный образец — §Real/§Int draft-PR #28895; реализация самодостаточна
-- на нашем API серии (ср. `sub_pow_totient_lt_eval_cyclotomic₂_int` и др.).
--
-- Не закрыто (см. `ath/docs/ZSIGMONDY_SERIES_REPORT.md`):
--   * Ш3-хвост: случай `q = 2` (`padicValInt_two_cyclotomic₂_two_pow`,
--     LTE для двойки), распространение §4–§5 компоненты 10 на `q = 2`;
--   * Ш5 — сборка противоречия Биркгофа–Вандивера (`Φ_n(a,b) = p`,
--     `n ∣ p − 1`, `2^{p−1} < p` из оценок этой компоненты) и исключения
--     (`n = 2`, `(a,b) = (2,1), n = 6`, `a − b = 1`); теорема Банга
--     (`BangStatement` пилота) эта компонента не утверждает.
--
-- Инженерные заметки: перенос на ℤ сделан без `rify` — вручную
-- (`Int.cast_pow` + явная `hcast : ↑(a−b) = ↑a − ↑b` + `convert`); в этом
-- варианте `convert` закрывает векторную запись `↑ ∘ ![a,b]` автоматически.
-- Верхняя нестрогая оценка для малых `n` (0,1,2) разобрана `interval_cases`.
-- Оценки симметричны только внешне: нижняя требует `a > b > 0` (знак `a−b`),
-- верхняя — тех же условий плюс `n > 2` для строгости (случаи `n ≤ 2` —
-- равенства/прямые неравенства).

end ZsigmondyBang11
