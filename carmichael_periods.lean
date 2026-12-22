/-
# carmichael_periods.lean — периоды чисел Кармайкла (LEANIFY §17–20, агент A9)

Машинно проверенные факты о мультипликативных периодах `ord_n(10)` чисел Кармайкла
(блок B плана LEANIFY, пункты 17–20):

* §17. `561 = 3·11·17` — число Кармайкла; `ord_561(10) = 16 = lcm(1, 2, 16)`.
* §18. `1729 = 7·13·19` — число Кармайкла (критерий Корсельта);
        `ord_1729(10) = 18 = lcm(6, 6, 18)`.
* §19. `2821 = 7·13·31` — число Кармайкла; `ord_2821(10) = 30 = lcm(6, 6, 15)`.
* §20. Факторизация такси-числа `1729 = 7·13·19` и таблица `k(p) = ord_p(10)`
        для p = 7, 13, 19 (значения 6, 6, 18).

Механика. Ядро — лемма о CRT-мультипликативности: изоморфизм колец
`ZMod.chineseRemainder` переводит `orderOf x` в `lcm` порядков компонент
(моноид `ZMod (m*n)` + `Prod.orderOf`). Конкретные порядки `ord_p(10)`
доказываются через `orderOf_eq_iff` (`interval_cases` + `decide`).

План §17–20 — `ath/docs/LEANIFY_PLAN.md`; записи — `ZMod.chineseRemainder`
(`Mathlib/Data/ZMod/Basic.lean`) и `Nat.IsCarmichael_iff_korselt`
(`Mathlib/NumberTheory/CarmichaelNumber.lean`, там же витрины 561 и 1105).

Без sorry/axiom/native_decide. Сборка (cwd = ath/lean):
  python3 m2_compile.py carmichael_periods.lean --olean
-/

import Mathlib

namespace CarmichaelPeriods

/-! ## §0. CRT-мультипликативность порядков -/

/-- **CRT-мультипликативность порядка (общий вид).**
Для взаимно простых `m`, `n` порядок элемента `x : ZMod (m * n)` в мультипликативном
моноиде равен `lcm` порядков его компонент при изоморфизме `ZMod.chineseRemainder`.
(Переупаковка `Prod.orderOf` вдоль изоморфизма колец:
порядок в произведении = `lcm` порядков сомножителей.) -/
theorem orderOf_chineseRemainder {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    orderOf x = Nat.lcm (orderOf (ZMod.chineseRemainder h x).1)
      (orderOf (ZMod.chineseRemainder h x).2) := by
  rw [← ((ZMod.chineseRemainder h : ZMod (m * n) ≃* ZMod m × ZMod n).orderOf_eq x)]
  exact Prod.orderOf _

/-- **CRT-мультипликативность порядка (форма natCast).**
Порядок `a` по модулю `m * n` (m, n взаимно просты) есть `lcm` порядков
по модулям `m` и `n`. Рабочая лемма всех витрин. -/
theorem orderOf_zmod_mul {m n : ℕ} (h : m.Coprime n) (a : ℕ) :
    orderOf (a : ZMod (m * n)) = Nat.lcm (orderOf (a : ZMod m)) (orderOf (a : ZMod n)) := by
  rw [orderOf_chineseRemainder h]
  have hcast : ZMod.chineseRemainder h (a : ZMod (m * n)) = ((a : ZMod m), (a : ZMod n)) := by
    set_option linter.unnecessarySimpa false in
    simpa [Prod.ext_iff] using map_natCast (ZMod.chineseRemainder h) a
  rw [hcast]

/-! ## §1. Таблица `k(p) = ord_p(10)` для простых модулей -/

/-- `ord_3(10) = 1` (10 ≡ 1 mod 3). -/
theorem orderOf_10_zmod_3 : orderOf (10 : ZMod 3) = 1 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 3)) (n := 1) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  omega

/-- `ord_7(10) = 6` (7 — полный рептенд: 1/7 = 0.(142857)). -/
theorem orderOf_10_zmod_7 : orderOf (10 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 7)) (n := 6) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_11(10) = 2` (10 ≡ −1 mod 11). -/
theorem orderOf_10_zmod_11 : orderOf (10 : ZMod 11) = 2 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 11)) (n := 2) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_13(10) = 6` (13 — полурептенд: 10³ ≡ −1 mod 13). -/
theorem orderOf_10_zmod_13 : orderOf (10 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 13)) (n := 6) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_17(10) = 16` (10⁸ ≡ −1 mod 17; 17 — полный рептенд). -/
theorem orderOf_10_zmod_17 : orderOf (10 : ZMod 17) = 16 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 17)) (n := 16) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_19(10) = 18` (10⁹ ≡ −1 mod 19; 19 — полный рептенд). -/
theorem orderOf_10_zmod_19 : orderOf (10 : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 19)) (n := 18) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-- `ord_31(10) = 15` (31 — полурептенд: 10⁵ ≡ 25 mod 31). -/
theorem orderOf_10_zmod_31 : orderOf (10 : ZMod 31) = 15 := by
  rw [orderOf_eq_iff (x := (10 : ZMod 31)) (n := 15) (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hpos
  interval_cases m
  all_goals decide

/-! ## §2. 561 = 3·11·17: период 16 = lcm(1, 2, 16) -/

/-- Факторизация первого числа Кармайкла: `561 = 3·11·17`. -/
theorem factorization_561 : (561 : ℕ) = 3 * 11 * 17 := by norm_num

/-- Период 561 по CRT: `ord_561(10) = lcm(ord_3, ord_11, ord_17)`. -/
theorem orderOf_10_zmod_561_crt : orderOf ((10 : ℕ) : ZMod 561) =
    Nat.lcm (Nat.lcm (orderOf (10 : ZMod 3)) (orderOf (10 : ZMod 11)))
      (orderOf (10 : ZMod 17)) := by
  rw [show (561 : ℕ) = 3 * 11 * 17 by norm_num]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime (3 * 11) 17)]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime 3 11)]
  rfl

/-- **§17: `ord_561(10) = 16`.** -/
theorem orderOf_10_zmod_561 : orderOf (10 : ZMod 561) = 16 := by
  change orderOf ((10 : ℕ) : ZMod 561) = 16
  rw [orderOf_10_zmod_561_crt, orderOf_10_zmod_3, orderOf_10_zmod_11, orderOf_10_zmod_17]
  decide

/-- 561 — число Кармайкла (витрина mathlib, закрепляется здесь как якорь A9). -/
theorem isCarmichael_561 : Nat.IsCarmichael 561 := Nat.isCarmichael_561

/-! ## §3. 1729 = 7·13·19: число Кармайкла и период 18 = lcm(6, 6, 18) -/

/-- Факторизация такси-числа Рамануджана: `1729 = 7·13·19`. -/
theorem factorization_1729 : (1729 : ℕ) = 7 * 13 * 19 := by norm_num

/-- **§18: 1729 — число Кармайкла** (по критерию Корсельта в вычислимой
форме `Nat.isCarmichael_iff_korselt_primeFactorsList`). -/
theorem isCarmichael_1729 : Nat.IsCarmichael 1729 := by
  simp [Nat.isCarmichael_iff_korselt_primeFactorsList]
  norm_num

/-- Таблица `k(p) = ord_p(10)` для такси-числа: 7 → 6, 13 → 6, 19 → 18
(7 и 19 — полные рептенды, 13 — полурептенд). -/
theorem k_table_7_13_19 :
    orderOf (10 : ZMod 7) = 6 ∧ orderOf (10 : ZMod 13) = 6 ∧
      orderOf (10 : ZMod 19) = 18 :=
  ⟨orderOf_10_zmod_7, orderOf_10_zmod_13, orderOf_10_zmod_19⟩

/-- Период 1729 по CRT: `ord_1729(10) = lcm(ord_7, ord_13, ord_19)`. -/
theorem orderOf_10_zmod_1729_crt : orderOf ((10 : ℕ) : ZMod 1729) =
    Nat.lcm (Nat.lcm (orderOf (10 : ZMod 7)) (orderOf (10 : ZMod 13)))
      (orderOf (10 : ZMod 19)) := by
  rw [show (1729 : ℕ) = 7 * 13 * 19 by norm_num]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime (7 * 13) 19)]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime 7 13)]
  rfl

/-- **§18: `ord_1729(10) = 18`.** -/
theorem orderOf_10_zmod_1729 : orderOf (10 : ZMod 1729) = 18 := by
  change orderOf ((10 : ℕ) : ZMod 1729) = 18
  rw [orderOf_10_zmod_1729_crt, orderOf_10_zmod_7, orderOf_10_zmod_13, orderOf_10_zmod_19]
  decide

/-! ## §4. 2821 = 7·13·31: период 30 = lcm(6, 6, 15) -/

/-- Факторизация третьего числа Кармайкла серии: `2821 = 7·13·31`. -/
theorem factorization_2821 : (2821 : ℕ) = 7 * 13 * 31 := by norm_num

/-- Период 2821 по CRT: `ord_2821(10) = lcm(ord_7, ord_13, ord_31)`. -/
theorem orderOf_10_zmod_2821_crt : orderOf ((10 : ℕ) : ZMod 2821) =
    Nat.lcm (Nat.lcm (orderOf (10 : ZMod 7)) (orderOf (10 : ZMod 13)))
      (orderOf (10 : ZMod 31)) := by
  rw [show (2821 : ℕ) = 7 * 13 * 31 by norm_num]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime (7 * 13) 31)]
  rw [orderOf_zmod_mul (by decide : Nat.Coprime 7 13)]
  rfl

/-- **§19: `ord_2821(10) = 30`.** -/
theorem orderOf_10_zmod_2821 : orderOf (10 : ZMod 2821) = 30 := by
  change orderOf ((10 : ℕ) : ZMod 2821) = 30
  rw [orderOf_10_zmod_2821_crt, orderOf_10_zmod_7, orderOf_10_zmod_13, orderOf_10_zmod_31]
  decide

/-- 2821 — число Кармайкла (бонусная витрина §19). -/
theorem isCarmichael_2821 : Nat.IsCarmichael 2821 := by
  simp [Nat.isCarmichael_iff_korselt_primeFactorsList]
  norm_num

end CarmichaelPeriods
