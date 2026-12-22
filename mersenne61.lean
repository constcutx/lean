import Mathlib

/-!
# mersenne61.lean — M₆₁ = 2⁶¹ − 1 простое: тест Люка–Лемера как вычисление

Витрина LEANIFY №5 (блок A «Ферма / Мерсенн»): `Nat.Prime (mersenne 61)`,
где `mersenne 61 = 2⁶¹ − 1 = 2305843009213693951` — восьмое простое Мерсенна
(Первушин 1883, Зеельхофф 1886) и «рабочая лошадка» ротационной арифметики проекта
(`folding_61.lean`: приведение по модулю 2⁶¹ − 1 без деления).

## Метод

Тест Люка–Лемера: `s₀ = 4`, `s_{i+1} = s_i² − 2`; `M_p = 2^p − 1` простое
⟺ `s_{p−2} ≡ 0 (mod M_p)`. Достаточность даёт теорема mathlib
`lucas_lehmer_sufficiency` (Mathlib/NumberTheory/LucasLehmer.lean).

Вычисление: последовательность остатков `s_i mod M₆₁` считается рекурсией
`LucasLehmer.norm_num_ext.sModNat` (kernel-редуцируемая версия из mathlib),
а замыкающие равенства `s₀ = 4`, …, `s₅₈ = 2³¹`, `s₅₉ = 0` проверяются
**редукцией ядра** (`decide +kernel`). Последний шаг дополнительно пояснён
точной арифметикой: `(2³¹)² − 2 = 2·M₆₁`, т.е. `s₅₈² ≡ 2 (mod M₆₁) ⟹ s₅₉ ≡ 0`.

## Нумерация

0-based (mathlib): `s₀ = 4`, тест: `s₅₉ ≡ 0 (mod M₆₁)`;
1-based (как в постановке §5): `s₁ = 4`, `s₆₀ ≡ 0 (mod M₆₁)`.

## Честные оговорки

Счёт — `decide +kernel` (редукция ядра, не нативный компилятор); никакого
`native_decide`. Сертификат осей — `#print axioms` в §5: зависимости только
`[propext, Classical.choice, Quot.sound]`.

БЕЗ `sorry`, `axiom`, `native_decide`.
-/

open LucasLehmer

namespace Mersenne61

-- =====================================================================
-- §0. Определение и числовое значение
-- =====================================================================

/-- Число Мерсенна `M₆₁ = 2⁶¹ − 1` (совпадает с `mersenne 61` из mathlib). -/
def M61 : ℕ := 2 ^ 61 - 1

theorem M61_eq_mersenne : M61 = mersenne 61 := rfl

/-- Десятичное значение: `M₆₁ = 2305843009213693951`. -/
theorem M61_val : M61 = 2305843009213693951 := by norm_num [M61]

/-- Показатель прост: `61` — простое. -/
theorem prime_61 : Nat.Prime 61 := by norm_num

-- =====================================================================
-- §1. Последовательность Люка–Лемера `s_i mod M₆₁` (ядровая редукция)
-- =====================================================================

/-- Остаток шага Люка–Лемера `s_i mod M₆₁`; равен `LucasLehmer.norm_num_ext.sModNat M61 i`,
kernel-редуцируемой рекурсии из mathlib. -/
abbrev ll (i : ℕ) : ℕ := LucasLehmer.norm_num_ext.sModNat M61 i

/-- Рекурсия Люка–Лемера: `s_{i+1} = (s_i² + (M₆₁ − 2)) % M₆₁`
(форма без вычитания: `s_i² − 2 ≡ s_i² + (M₆₁ − 2) (mod M₆₁)`). -/
theorem ll_rec (i : ℕ) : ll (i + 1) = (ll i ^ 2 + (M61 - 2)) % M61 := rfl

theorem ll_zero : ll 0 = 4 := by decide +kernel

theorem ll_one : ll 1 = 14 := by decide +kernel

theorem ll_two : ll 2 = 194 := by decide +kernel

theorem ll_three : ll 3 = 37634 := by decide +kernel

theorem ll_four : ll 4 = 1416317954 := by decide +kernel

theorem ll_five : ll 5 = 2005956546822746114 := by decide +kernel

/-- Предпоследний промежуточный остаток (шаг 57). -/
theorem ll_57 : ll 57 = 1080792493261747995 := by decide +kernel

/-- Предпоследний шаг: `s₅₈ ≡ 2³¹ (mod M₆₁)`. -/
theorem ll_58 : ll 58 = 2 ^ 31 := by decide +kernel

/-- **Остаток Люка–Лемера**: `s₅₉ ≡ 0 (mod M₆₁)` — тест пройден. -/
theorem ll_59 : ll 59 = 0 := by decide +kernel

/-- Точная арифметика последнего шага: `(2³¹)² − 2 = 2·M₆₁`,
т.е. `s₅₈² ≡ 2 (mod M₆₁)` — в точности условие зануления `s₅₉`. -/
theorem ll_last_step_exact : (2 ^ 31) ^ 2 - 2 = 2 * M61 := by norm_num [M61]

/-- Последний шаг рекурсии в чистом виде: если `s₅₈ = 2³¹`, то `s₅₉ = 0`
(объясняет, почему вычисление заканчивается нулём). -/
theorem ll_59_of_58 (h : ll 58 = 2 ^ 31) : ll 59 = 0 := by
  rw [ll_rec, h]
  norm_num [M61]

-- =====================================================================
-- §2. Тест Люка–Лемера и главная витрина
-- =====================================================================

/-- Мост к mathlib: `sModNat M61 k` — это `s_k mod M₆₁` в форме `sMod 61 k`. -/
theorem sModNat_M61_eq_sMod (k : ℕ) :
    (LucasLehmer.norm_num_ext.sModNat M61 k : ℤ) = LucasLehmer.sMod 61 k :=
  LucasLehmer.norm_num_ext.sModNat_eq_sMod 61 k (by norm_num)

/-- Тест Люка–Лемера пройден: `LucasLehmerTest 61`.
Собрано из ядровой редукции `ll_59` и лемм mathlib
(`residue_eq_zero_iff_sMod_eq_zero`, `sModNat_eq_sMod`) — без `norm_num`-расширения. -/
theorem ll_test_61 : LucasLehmerTest 61 := by
  rw [LucasLehmerTest]
  rw [LucasLehmer.residue_eq_zero_iff_sMod_eq_zero 61 (by norm_num)]
  rw [show (61 : ℕ) - 2 = 59 from rfl]
  rw [← sModNat_M61_eq_sMod 59]
  have h : LucasLehmer.norm_num_ext.sModNat M61 59 = 0 := ll_59
  exact_mod_cast h

/-- Тот же тест сертификатом `norm_num`-расширения mathlib (независимая сверка). -/
theorem ll_test_61_via_norm_num : LucasLehmerTest 61 := by norm_num

/-- **Главная витрина**: `M₆₁ = 2⁶¹ − 1` простое (достаточность Люка–Лемера). -/
theorem mersenne61_prime : (mersenne 61).Prime :=
  lucas_lehmer_sufficiency 61 (by norm_num) ll_test_61

/-- То же в терминах собственного определения `M61`. -/
theorem M61_prime : Nat.Prime M61 := mersenne61_prime

/-- То же для явного числового литерала: `2305843009213693951` простое. -/
theorem M61_prime_num : Nat.Prime 2305843009213693951 := by
  rw [← M61_val]
  exact M61_prime

/-- Полный критерий (обе стороны): `M₆₁` простое ⟺ тест Люка–Лемера проходит. -/
theorem mersenne61_prime_iff : (mersenne 61).Prime ↔ LucasLehmerTest 61 :=
  ⟨lucas_lehmer_necessity 61 (by norm_num), lucas_lehmer_sufficiency 61 (by norm_num)⟩

/-- Остаток Люка–Лемера в форме `ZMod`: `lucasLehmerResidue 61 = 0`. -/
theorem ll_residue_eq_zero : LucasLehmer.lucasLehmerResidue 61 = 0 := ll_test_61

-- =====================================================================
-- §3. Следствие для порядка: ord_{M₆₁}(2) = 61
-- =====================================================================

/-- `ord_{M₆₁}(2) = 61`: для простого Мерсенна `M_p` порядок двойки равен `p`
(продолжение таблицы `fermat_mersenne.lean` M₂…M₁₉ на M₆₁). -/
theorem orderOf_two_M61 : orderOf (2 : ZMod M61) = 61 := by
  have hfact : Fact (Nat.Prime 61) := ⟨prime_61⟩
  refine orderOf_eq_prime ?_ ?_
  · -- `(2 : ZMod M₆₁)⁶¹ = 1`, ибо `2⁶¹ = M₆₁ + 1` и `(M₆₁ : ZMod M₆₁) = 0`
    have hm : M61 = 2 ^ 61 - 1 := rfl
    rw [hm]
    have hcast : ((2 ^ 61 : ℕ) : ZMod (2 ^ 61 - 1)) = 1 := by
      have h : (2 ^ 61 : ℕ) = (2 ^ 61 - 1) + 1 := by omega
      rw [h, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    calc (2 : ZMod (2 ^ 61 - 1)) ^ 61
        = ((2 ^ 61 : ℕ) : ZMod (2 ^ 61 - 1)) := by push_cast; ring
      _ = 1 := hcast
  · -- `2 ≠ 1` в `ZMod M₆₁`
    decide

-- =====================================================================
-- §4. Арифметика модуля (mathlib-леммы о вычетах `mersenne`)
-- =====================================================================

theorem M61_mod_4 : M61 % 4 = 3 := mersenne_mod_four (n := 61) (by norm_num)

theorem M61_mod_8 : M61 % 8 = 7 := mersenne_mod_eight (n := 61) (by norm_num)

theorem M61_mod_3 : M61 % 3 = 1 := mersenne_mod_three (n := 61) (by norm_num) (by norm_num)

-- =====================================================================
-- §5. Ядровый сертификат: зависимости главных теорем
-- =====================================================================

#print axioms mersenne61_prime
#print axioms M61_prime
#print axioms orderOf_two_M61

end Mersenne61
