import Mathlib
import rotate_shift
import rota_music
import dlog_table
import padic_recip

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# gp_dlog.lean — МОСТ «ОБЫЧНАЯ (ВПРАВО) ПРОГРЕССИЯ ↔ ДИСКРЕТНЫЙ ЛОГАРИФМ» (LEANIFY §98, P2)

План: `ath/docs/LEANIFY_PLAN.md` §98 — «Мост GP ↔ dlog: t = dlog₁₀(r) mod T;
„удвоения“ r = 2 ⟺ 10^t ≡ 2 (mod p)» (L2, P2, агент A11).

Численный источник (точная формулировка из отчётов) — `ath/research/gp_beautiful_report.md`
(GP2), §4.3–4.4:

> «**t — дискретный логарифм:** `r_t = 10^t mod p`, и `t = min{t : 10^t ≡ r (mod p)} = dlog₁₀ r`.
>  В частности, „удвоения“ (`r = 2`) существуют ⟺ `2 ∈ ⟨10⟩ mod p`, и тогда `t = dlog₁₀ 2`»
>  (в окне `t ≤ 6` — только `p = 7` (A = 14, t = 2) и `p = 31` (A = 32258, t = 6)).

Класс разложений GP (GP1/GP2): `1/p = Σ_{k≥0} A·r^k / 10^{t(k+1)}` ⟺ `10^t − r = A·p`.

ЧТО ФОРМАЛИЗОВАНО ЗДЕСЬ (БЕЗ sorry / axiom / native_decide):

* §1 — `dlog10 r` = минимальное `k` с `(10 : ZMod p)^k = r` (для `r ∉ ⟨10⟩` — значение
  по умолчанию `0`; все содержательные теоремы требуют свидетельства существования);
* §2 — порядок базы: `10^(p−1) = 1`, `T = orderOf (10 : ZMod p) ∣ p − 1`, `T > 0`
  при `p ∤ 10`, и граница `dlog10 r < T`;
* §3 — **ГЛАВНАЯ ЛЕММА (мост)**: если `10^t ≡ r (mod p)`, то
  `dlog10 r = t % T`, т. е. `t ≡ dlog₁₀(r) (mod T)`; эквивалентно
  `(10)^(t % T) = r`. Плюс характеризация `dlog10 r = k ↔ k < T ∧ 10^k = r`
  (минимальность окна), периодичность остатков `r_{t+T} = r_t` и аддитивность dlog;
* §4 — рациональное тождество GP: `10^t = p·A + r ⟹ A/(10^t − r) = 1/p` и
  совмещённая форма «разложение GP + мост к dlog»;
* §5 — витрина `p = 7`: `T = 6`, таблицы `10^t mod 7` и `dlog₁₀`, «удвоение» `r = 2`
  (GP1: `10² = 7·14 + 2`, `dlog₁₀ 2 = 2`), зеркало `A = r·p` (`10² = 2·(7²+1)`),
  связь с `padic_recip` (`7·142857 = 10^T − 1`) и `rota_music`/`rotate_shift`
  (`×k` циклического числа = сдвиг на `dlog₁₀(k)`), согласование с `DlogTable.dlog`;
* §6 — витрина `p = 31`: `T = 15 < p − 1 = 30` (база 10 НЕ первообразный корень —
  dlog берётся по ПОДГРУППЕ ⟨10⟩), «удвоение» `10^6 = 31·32258 + 2`, `dlog₁₀ 2 = 6`;
* §7 — отсутствие «удвоений»: `p = 11`, `p = 13` (`2 ∉ ⟨10⟩`; у dlog10 — значение
  по умолчанию 0, что честно зафиксировано отдельной леммой).

Источники: `gp_beautiful_report.md` (GP2), `gp_142857_research.md` (GP1),
`padic_recip_report.md` §5 (TODO «мост GP ↔ dlog — вне этого файла» закрывается здесь),
`dlog_table.lean` (определение dlog по первообразному корню), `rota_music.lean` §1
(умножение = поворот), `rotational_arithmetic.md`.

Ключевая формулировка §98 в Lean:
`GpDlog.dlog10_eq_mod_orderOf : (10 : ZMod p)^t = r → dlog10 r = t % orderOf (10 : ZMod p)`.
-/

namespace GpDlog

variable {p : ℕ} [Fact p.Prime]

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЕ dlog₁₀ И БАЗОВОЕ API
-- ============================================================

/-- `dlog10 r` — минимальный `k` с `(10 : ZMod p)^k = r` (по ПОДГРУППЕ ⟨10⟩ ⊆ (Z/p)^×,
без предположения, что 10 — первообразный корень). Для `r ∉ ⟨10⟩` значение
доопределено нулём (см. `thirteen_dlog10_two_def`); все содержательные теоремы
принимают свидетельство `∃ k, 10^k = r`. -/
noncomputable def dlog10 (r : ZMod p) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, (10 : ZMod p) ^ k = r then Nat.find h else 0

/-- СПЕЦИФИКАЦИЯ: `10^(dlog10 r) = r` (при наличии окна). -/
theorem dlog10_spec {r : ZMod p} (h : ∃ k : ℕ, (10 : ZMod p) ^ k = r) :
    (10 : ZMod p) ^ dlog10 r = r := by
  classical
  rw [dlog10, dite_eq_left h]
  exact Nat.find_spec h

/-- МИНИМАЛЬНОСТЬ: `dlog10 r ≤ s` для любого окна `s` с `10^s = r`. -/
theorem dlog10_min {r : ZMod p} (h : ∃ k : ℕ, (10 : ZMod p) ^ k = r) {s : ℕ}
    (hs : (10 : ZMod p) ^ s = r) : dlog10 r ≤ s := by
  classical
  rw [dlog10, dite_eq_left h]
  exact Nat.find_min' h hs

/-- `dlog10 1 = 0` (окно `k = 0`). -/
theorem dlog10_one : dlog10 (1 : ZMod p) = 0 := by
  have h : dlog10 (1 : ZMod p) ≤ 0 :=
    dlog10_min ⟨0, by rw [pow_zero]⟩ (by rw [pow_zero])
  omega

/-- `dlog10 r = 0 ⟺ r = 1` — на элементах подгруппы ⟨10⟩. -/
theorem dlog10_eq_zero_iff {r : ZMod p} (h : ∃ k : ℕ, (10 : ZMod p) ^ k = r) :
    dlog10 r = 0 ↔ r = 1 := by
  constructor
  · intro h0
    have h1 := dlog10_spec h
    rw [h0, pow_zero] at h1
    exact h1.symm
  · rintro rfl
    exact dlog10_one

-- ============================================================
-- §2. ПОРЯДОК БАЗЫ 10: T = ord_p(10)
-- ============================================================

/-- Малая теорема Ферма для базы 10: `10^(p−1) = 1` при `10 ≠ 0` в `ZMod p`
(т. е. при `p ∤ 10`). -/
theorem ten_pow_card_sub_one (h10 : (10 : ZMod p) ≠ 0) :
    (10 : ZMod p) ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one h10

/-- `T = ord_p(10)` делит `p − 1` (теорема Лагранжа для (Z/p)^×). -/
theorem orderOf_ten_dvd_card_sub_one (h10 : (10 : ZMod p) ≠ 0) :
    orderOf (10 : ZMod p) ∣ p - 1 :=
  ZMod.orderOf_dvd_card_sub_one h10

/-- `T = ord_p(10) > 0` при `10 ≠ 0` (`T = 0` означало бы бесконечный порядок,
что противоречит `T ∣ p−1 > 0`). -/
theorem orderOf_ten_pos (h10 : (10 : ZMod p) ≠ 0) : 0 < orderOf (10 : ZMod p) := by
  have hdvd := ZMod.orderOf_dvd_card_sub_one h10
  have hp1 : 0 < p - 1 := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  exact Nat.pos_of_dvd_of_pos hdvd hp1

/-- `10^T = 1`, где `T = orderOf (10 : ZMod p)`. -/
theorem ten_pow_orderOf_eq_one : (10 : ZMod p) ^ orderOf (10 : ZMod p) = 1 :=
  pow_orderOf_eq_one _

/-- ГРАНИЦА ОКНА: `dlog10 r ∈ [0, T)` — представитель остаётся в пределах
периода (редукция показателя по `T`). -/
theorem dlog10_lt_orderOf (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p}
    (h : ∃ k : ℕ, (10 : ZMod p) ^ k = r) : dlog10 r < orderOf (10 : ZMod p) := by
  obtain ⟨k, hk⟩ := h
  have hT : 0 < orderOf (10 : ZMod p) := orderOf_ten_pos h10
  have hmod : (10 : ZMod p) ^ k = (10 : ZMod p) ^ (k % orderOf (10 : ZMod p)) :=
    pow_eq_pow_mod k (ten_pow_orderOf_eq_one (p := p))
  exact lt_of_le_of_lt (dlog10_min ⟨k, hk⟩ (hmod.symm.trans hk)) (Nat.mod_lt k hT)

-- ============================================================
-- §3. ГЛАВНАЯ ЛЕММА (МОСТ): t ≡ dlog₁₀(r) (mod T)
-- ============================================================
-- Формулировка из GP2 §4.3: r_t = 10^t mod p, и t = min{t : 10^t ≡ r} = dlog₁₀ r.
-- Точная Lean-версия: dlog10 r — единственный представитель t в [0, T);
-- «t = dlog₁₀(r) mod T».

/-- **МОСТ GP ↔ dlog** (основная форма): если окно `t` даёт остаток `r`
(`10^t = r` в `ZMod p`), то `dlog10 r = t mod T`, где `T = orderOf (10 : ZMod p)`.
Иначе: «позиция t окна прогрессии согласуется с dlog по модулю периода T». -/
theorem dlog10_eq_mod_orderOf (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p} {t : ℕ}
    (ht : (10 : ZMod p) ^ t = r) :
    dlog10 r = t % orderOf (10 : ZMod p) := by
  have hT : 0 < orderOf (10 : ZMod p) := orderOf_ten_pos h10
  have hfin : IsOfFinOrder (10 : ZMod p) := orderOf_pos_iff.mp hT
  have hex : ∃ k : ℕ, (10 : ZMod p) ^ k = r := ⟨t, ht⟩
  have hcong : dlog10 r ≡ t [MOD orderOf (10 : ZMod p)] :=
    hfin.pow_eq_pow_iff_modEq.mp ((dlog10_spec hex).trans ht.symm)
  have hd : dlog10 r % orderOf (10 : ZMod p) = dlog10 r :=
    Nat.mod_eq_of_lt (dlog10_lt_orderOf h10 hex)
  rw [← hd]
  exact hcong

/-- Эквивалентная форма моста: окно `t`, приведённое по модулю `T`, даёт тот же
остаток: `10^(t mod T) = r`. -/
theorem bridge_pow (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p} {t : ℕ}
    (ht : (10 : ZMod p) ^ t = r) :
    (10 : ZMod p) ^ (t % orderOf (10 : ZMod p)) = r := by
  rw [← dlog10_eq_mod_orderOf h10 ht]
  exact dlog10_spec ⟨t, ht⟩

/-- Мост в форме сравнения: `t ≡ dlog₁₀(r) [MOD T]`. -/
theorem bridge_modEq (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p} {t : ℕ}
    (ht : (10 : ZMod p) ^ t = r) :
    t ≡ dlog10 r [MOD orderOf (10 : ZMod p)] := by
  have hlt : dlog10 r < orderOf (10 : ZMod p) := dlog10_lt_orderOf h10 ⟨t, ht⟩
  show t % orderOf (10 : ZMod p) = dlog10 r % orderOf (10 : ZMod p)
  rw [Nat.mod_eq_of_lt hlt, dlog10_eq_mod_orderOf h10 ht]

/-- `dlog₁₀(10^t) = t mod T` — dlog обратен возведению 10 в степень по модулю `T`. -/
theorem dlog10_ten_pow (h10 : (10 : ZMod p) ≠ 0) (t : ℕ) :
    dlog10 ((10 : ZMod p) ^ t) = t % orderOf (10 : ZMod p) :=
  dlog10_eq_mod_orderOf h10 rfl

/-- ПЕРИОДИЧНОСТЬ ОСТАТКОВ (`r_{t+T} = r_t`; GP2 §4.2): `10^(s+T) = 10^s` —
показатели степеней 10 периодичны с периодом `T = ord_p(10)`, поэтому и окна GP
периодичны по `t` с периодом `T`. -/
theorem ten_pow_eq_iff_modEq (h10 : (10 : ZMod p) ≠ 0) {s t : ℕ} :
    (10 : ZMod p) ^ s = (10 : ZMod p) ^ t ↔ s ≡ t [MOD orderOf (10 : ZMod p)] :=
  (orderOf_pos_iff.mp (orderOf_ten_pos h10)).pow_eq_pow_iff_modEq

/-- Остаток прогрессии не меняется при сдвиге окна на `T·s`. -/
theorem residue_period (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p} {t : ℕ}
    (ht : (10 : ZMod p) ^ t = r) (s : ℕ) :
    (10 : ZMod p) ^ (t + orderOf (10 : ZMod p) * s) = r := by
  rw [pow_add, pow_mul, ten_pow_orderOf_eq_one, one_pow, mul_one, ht]

/-- `dlog10` не меняется при сдвиге окна на `T`. -/
theorem dlog10_period (h10 : (10 : ZMod p) ≠ 0) (t : ℕ) :
    dlog10 ((10 : ZMod p) ^ (t + orderOf (10 : ZMod p))) =
      dlog10 ((10 : ZMod p) ^ t) := by
  rw [dlog10_ten_pow h10 (t + orderOf (10 : ZMod p)), dlog10_ten_pow h10 t]
  rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

/-- **ХАРАКТЕРИЗАЦИЯ** (точная форма «t = min{...} = dlog₁₀ r» из GP2 §4.3):
`dlog10 r = k` ⟺ `k` — окно, лежащее в `[0, T)`. В частности, dlog10 — в точности
МИНИМАЛЬНОЕ окно. -/
theorem dlog10_eq_iff (h10 : (10 : ZMod p) ≠ 0) {r : ZMod p}
    (h : ∃ k : ℕ, (10 : ZMod p) ^ k = r) (k : ℕ) :
    dlog10 r = k ↔ k < orderOf (10 : ZMod p) ∧ (10 : ZMod p) ^ k = r := by
  constructor
  · rintro rfl
    exact ⟨dlog10_lt_orderOf h10 h, dlog10_spec h⟩
  · rintro ⟨hk, hkpow⟩
    rw [dlog10_eq_mod_orderOf h10 hkpow, Nat.mod_eq_of_lt hk]

/-- АДДИТИВНОСТЬ (mod T): `dlog10 (r·r') = dlog10 r + dlog10 r' (mod T)` —
dlog есть гомоморфизм ⟨10⟩ → Z/T. -/
theorem dlog10_mul (h10 : (10 : ZMod p) ≠ 0) {r r' : ZMod p}
    (hr : ∃ k : ℕ, (10 : ZMod p) ^ k = r)
    (hr' : ∃ k : ℕ, (10 : ZMod p) ^ k = r') :
    dlog10 (r * r') = (dlog10 r + dlog10 r') % orderOf (10 : ZMod p) := by
  have h : (10 : ZMod p) ^ (dlog10 r + dlog10 r') = r * r' := by
    rw [pow_add, dlog10_spec hr, dlog10_spec hr']
  exact dlog10_eq_mod_orderOf h10 h

/-- Форма сравнения по модулю `p` (натуральные числа): `10^T ≡ 1 (mod p)`,
где `T = ord_p(10)`. Для `p = 7`: `10^6 ≡ 1 (mod 7)`, т. е. `p ∣ 10^T − 1` —
двигатель C-ряда обратной прогрессии (`padic_recip.lean`). -/
theorem ten_pow_orderOf_mod :
    (10 ^ orderOf (10 : ZMod p)) % p = 1 := by
  have h : (((10 ^ orderOf (10 : ZMod p)) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact pow_orderOf_eq_one (x := (10 : ZMod p))
  have h' := (ZMod.natCast_eq_natCast_iff' (10 ^ orderOf (10 : ZMod p)) 1 p).mp h
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rwa [Nat.mod_eq_of_lt hp] at h'

-- ============================================================
-- §4. GP-РАЗЛОЖЕНИЕ: 1/p = Σ A·r^k / 10^{t(k+1)} ⟺ 10^t = p·A + r
-- ============================================================

omit [Fact (Nat.Prime p)] in
/-- РАЦИОНАЛЬНОЕ ЯДРО GP: при `10^t = p·A + r` (`r < 10^t`, `A ≥ 1`) знаменатель
геометрической суммы равен `10^t − r = p·A`, поэтому вся сумма
`Σ_{k≥0} A·r^k/10^{t(k+1)} = (A/10^t)/(1 − r/10^t) = A/(10^t − r) = 1/p`. -/
theorem gp_identity {A r t : ℕ} (hA : A ≠ 0) (h : 10 ^ t = p * A + r) :
    (A : ℚ) / ((10 : ℚ) ^ t - (r : ℚ)) = 1 / (p : ℚ) := by
  have hA0 : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hcast : (10 : ℚ) ^ t = (p : ℚ) * (A : ℚ) + (r : ℚ) := by
    have h2 : ((10 ^ t : ℕ) : ℚ) = (10 : ℚ) ^ t := by simp
    rw [← h2, h]
    simp only [Nat.cast_add, Nat.cast_mul]
  have hden : (10 : ℚ) ^ t - (r : ℚ) = (p : ℚ) * (A : ℚ) := by linarith
  calc (A : ℚ) / ((10 : ℚ) ^ t - (r : ℚ))
      = (A : ℚ) / ((p : ℚ) * (A : ℚ)) := by rw [hden]
    _ = (A : ℚ) / (A : ℚ) / (p : ℚ) := by
        rw [mul_comm (p : ℚ) (A : ℚ), div_mul_eq_div_div]
    _ = 1 / (p : ℚ) := by rw [div_self hA0]

/-- СОВМЕЩЁННАЯ ФОРМА (мост §98 в полном виде): разложение GP с окном `t`
(`10^t = p·A + r`) даёт И рациональное тождество `A/(10^t − r) = 1/p`,
И согласование окна с dlog: `dlog₁₀(r) = t mod T`. -/
theorem gp_identity_bridge (h10 : (10 : ZMod p) ≠ 0) {A r t : ℕ} (hA : A ≠ 0)
    (h : 10 ^ t = p * A + r) :
    (A : ℚ) / ((10 : ℚ) ^ t - (r : ℚ)) = 1 / (p : ℚ) ∧
      dlog10 (r : ZMod p) = t % orderOf (10 : ZMod p) := by
  refine ⟨gp_identity hA h, ?_⟩
  have hz : (10 : ZMod p) ^ t = (r : ZMod p) := by
    have h1 : ((10 ^ t : ℕ) : ZMod p) = ((p * A + r : ℕ) : ZMod p) := by
      rw [h]
    rw [Nat.cast_pow] at h1
    push_cast at h1
    simpa [ZMod.natCast_self] using h1
  exact dlog10_eq_mod_orderOf h10 hz

-- ============================================================
-- §5. ВИТРИНА p = 7: «удвоение» r = 2 (GP1: A = 14, t = 2)
-- ============================================================

/-- `10 ≠ 0` в `ZMod 7`. -/
theorem seven_ten_ne_zero : (10 : ZMod 7) ≠ 0 := by decide

/-- `T = ord_7(10) = 6` — тот же `T`, что длина периода 1/7 и шаг блока C-ряда
(`padic_recip.lean`: `7·142857 = 10^6 − 1`). -/
theorem seven_orderOf : orderOf (10 : ZMod 7) = 6 := by
  have h : orderOf (10 : ZMod 7) = 7 - 1 :=
    (IsPrimitiveRoot.iff_orderOf).mp DlogTable.isPrimitiveRoot_ten_seven
  norm_num at h
  exact h

/-- `10^6 = 1` в `ZMod 7`. -/
theorem seven_ten_pow_six : (10 : ZMod 7) ^ 6 = 1 := by
  rw [← seven_orderOf]
  exact ten_pow_orderOf_eq_one

/-- dlog₁₀(1) = 0. -/
theorem seven_dlog10_one : dlog10 (p := 7) (1 : ZMod 7) = 0 := dlog10_one

/-- **dlog₁₀(2) = 2** — окно GP1 `t = 2` (пара (A, r) = (14, 2)): `10² = 100 ≡ 2`. -/
theorem seven_dlog10_two : dlog10 (p := 7) (2 : ZMod 7) = 2 := by
  have h := dlog10_eq_mod_orderOf (p := 7) seven_ten_ne_zero (t := 2)
    (by decide : (10 : ZMod 7) ^ 2 = 2)
  rw [seven_orderOf] at h
  norm_num at h
  exact h

/-- dlog₁₀(3) = 1 (`10 ≡ 3`). -/
theorem seven_dlog10_three : dlog10 (p := 7) (3 : ZMod 7) = 1 := by
  have h := dlog10_eq_mod_orderOf (p := 7) seven_ten_ne_zero (t := 1)
    (by decide : (10 : ZMod 7) ^ 1 = 3)
  rw [seven_orderOf] at h
  norm_num at h
  exact h

/-- dlog₁₀(6) = 3 (`10³ = 1000 ≡ 6 = −1`; ср. `DlogTable.dlog_neg_one`). -/
theorem seven_dlog10_six : dlog10 (p := 7) (6 : ZMod 7) = 3 := by
  have h := dlog10_eq_mod_orderOf (p := 7) seven_ten_ne_zero (t := 3)
    (by decide : (10 : ZMod 7) ^ 3 = 6)
  rw [seven_orderOf] at h
  norm_num at h
  exact h

/-- dlog₁₀(4) = 4. -/
theorem seven_dlog10_four : dlog10 (p := 7) (4 : ZMod 7) = 4 := by
  have h := dlog10_eq_mod_orderOf (p := 7) seven_ten_ne_zero (t := 4)
    (by decide : (10 : ZMod 7) ^ 4 = 4)
  rw [seven_orderOf] at h
  norm_num at h
  exact h

/-- dlog₁₀(5) = 5. -/
theorem seven_dlog10_five : dlog10 (p := 7) (5 : ZMod 7) = 5 := by
  have h := dlog10_eq_mod_orderOf (p := 7) seven_ten_ne_zero (t := 5)
    (by decide : (10 : ZMod 7) ^ 5 = 5)
  rw [seven_orderOf] at h
  norm_num at h
  exact h

/-- ТАБЛИЦА ОСТАТКОВ `10^t mod 7`, t = 1..6: `[3, 2, 6, 4, 5, 1]`
(«бегущая единица» циклического числа 142857). -/
theorem seven_r_table :
    [10 ^ 1 % 7, 10 ^ 2 % 7, 10 ^ 3 % 7, 10 ^ 4 % 7, 10 ^ 5 % 7, 10 ^ 6 % 7]
      = [3, 2, 6, 4, 5, 1] := by decide

/-- ТАБЛИЦА DLOG для p = 7 (обратная к `seven_r_table` по модулю 6):
`[dlog(3), dlog(2), dlog(6), dlog(4), dlog(5), dlog(1)] = [1, 2, 3, 4, 5, 0]`. -/
theorem seven_dlog_table :
    [dlog10 (p := 7) (3 : ZMod 7), dlog10 (p := 7) (2 : ZMod 7),
     dlog10 (p := 7) (6 : ZMod 7), dlog10 (p := 7) (4 : ZMod 7),
     dlog10 (p := 7) (5 : ZMod 7), dlog10 (p := 7) (1 : ZMod 7)]
      = [1, 2, 3, 4, 5, 0] := by
  rw [seven_dlog10_three, seven_dlog10_two, seven_dlog10_six,
    seven_dlog10_four, seven_dlog10_five, seven_dlog10_one]

/-- МОСТ В ВИТРИНЕ (p = 7, окна t = 1..6): `dlog₁₀(10^t mod 7) = t mod 6` —
ровно «t = dlog₁₀(r) mod T» из §98. -/
theorem seven_bridge (t : ℕ) (ht1 : 1 ≤ t) (ht6 : t ≤ 6) :
    dlog10 (p := 7) ((10 : ZMod 7) ^ t) = t % 6 := by
  rw [dlog10_ten_pow seven_ten_ne_zero t, seven_orderOf]

/-- ПЕРИОДИЧНОСТЬ (p = 7): сдвиг окна на 6 не меняет остаток. -/
theorem seven_residue_period (r : ZMod 7) (t : ℕ) (ht : (10 : ZMod 7) ^ t = r)
    (s : ℕ) : (10 : ZMod 7) ^ (t + 6 * s) = r := by
  have h := residue_period (p := 7) seven_ten_ne_zero ht s
  rwa [seven_orderOf] at h

/-- «УДВОЕНИЕ» (числовая форма): `10² = 7·14 + 2` — разложение GP1
`1/7 = Σ 14·2^k/10^{2(k+1)}`. -/
theorem seven_doubling : 10 ^ 2 = 7 * 14 + 2 := by norm_num

/-- «Удвоение» по модулю: `10² ≡ 2 (mod 7)`. -/
theorem seven_doubling_zmod : (10 : ZMod 7) ^ 2 = 2 := by decide

/-- ЗЕРКАЛО `A = r·p` (GP2 §5.6): `10² = 2·(7² + 1)` — точное условие
10-адического «минус»-зеркала `−1/7 = …14`; здесь A = 14 = 2·7, r = 2. -/
theorem seven_mirror : 10 ^ 2 = 2 * (7 ^ 2 + 1) := by norm_num

/-- ВИТРИНА «УДВОЕНИЕ + МОСТ» (p = 7): `10² ≡ 2 (mod 7)`,
`10² = 7·14 + 2`, `dlog₁₀(2) = 2`. -/
theorem seven_doubling_showcase :
    (10 : ZMod 7) ^ 2 = 2 ∧ 10 ^ 2 = 7 * 14 + 2 ∧
      dlog10 (p := 7) (2 : ZMod 7) = 2 :=
  ⟨seven_doubling_zmod, seven_doubling, seven_dlog10_two⟩

/-- СВЯЗЬ С padic_recip: `7·142857 = 10^T − 1`, где `T = ord_7(10) = 6` —
шаг блока C-ряда обратной прогрессии `−1/7 = Σ 142857·10^{6n}`. -/
theorem seven_C_orderOf : 7 * 142857 = 10 ^ orderOf (10 : ZMod 7) - 1 := by
  rw [seven_orderOf]
  exact PadicRecip.seven_C

/-- СОГЛАСОВАНИЕ с `DlogTable.dlog` (первообразный корень 10 mod 7): на p = 7
`T = p − 1`, и наш dlog по подгруппе ⟨10⟩ совпадает с dlog из `dlog_table.lean`. -/
theorem seven_dlog10_eq_dlog (r : ZMod 7) (hr : r ≠ 0) :
    dlog10 (p := 7) r =
      DlogTable.dlog (10 : ZMod 7) DlogTable.isPrimitiveRoot_ten_seven r := by
  have hd : (10 : ZMod 7) ^
      DlogTable.dlog (10 : ZMod 7) DlogTable.isPrimitiveRoot_ten_seven r = r :=
    DlogTable.dlog_spec DlogTable.isPrimitiveRoot_ten_seven hr
  have hlt_d : DlogTable.dlog (10 : ZMod 7) DlogTable.isPrimitiveRoot_ten_seven r
      < 7 - 1 :=
    DlogTable.dlog_lt DlogTable.isPrimitiveRoot_ten_seven hr
  have hlt10 : dlog10 (p := 7) r < 7 - 1 := by
    have h := dlog10_lt_orderOf seven_ten_ne_zero
      (r := r) ⟨DlogTable.dlog (10 : ZMod 7) DlogTable.isPrimitiveRoot_ten_seven r, hd⟩
    rw [seven_orderOf] at h
    omega
  exact DlogTable.isPrimitiveRoot_ten_seven.pow_inj hlt10 hlt_d
    ((dlog10_spec (p := 7) ⟨_, hd⟩).trans hd.symm)

/-- СВЯЗЬ С rotate_shift/rota_music: умножение циклического числа `C = 142857`
на `k` (1 ≤ k ≤ 6) — циклический сдвиг цифр на `dlog₁₀(k)` позиций,
т. е. `C·k = rot^{dlog₁₀(k)}(C)` (переиспользован `RotaMusic.seven_rot_mul`). -/
theorem seven_rot_dlog (k : ℕ) (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (RotaMusic.rot 10 6)^[dlog10 (p := 7) (k : ZMod 7)] 142857 = 142857 * k := by
  have hkpos : (k : ZMod 7) ≠ 0 := by
    intro h
    have hdvd : 7 ∣ k := (ZMod.natCast_eq_zero_iff k 7).mp h
    omega
  have hbridge := seven_dlog10_eq_dlog (k : ZMod 7) hkpos
  rw [hbridge, RotaMusic.seven_rot_mul]
  have hdl := DlogTable.dlog_spec DlogTable.isPrimitiveRoot_ten_seven hkpos
  have hcast : (((10 ^ DlogTable.dlog (10 : ZMod 7)
        DlogTable.isPrimitiveRoot_ten_seven (k : ZMod 7)) : ℕ) : ZMod 7)
      = (k : ZMod 7) := by
    rw [Nat.cast_pow]
    exact hdl
  have hmod : 10 ^ (DlogTable.dlog (10 : ZMod 7)
        DlogTable.isPrimitiveRoot_ten_seven (k : ZMod 7)) % 7 = k % 7 :=
    (ZMod.natCast_eq_natCast_iff' _ _ 7).mp hcast
  rw [hmod, Nat.mod_eq_of_lt (by omega : k < 7)]
  ring

-- ============================================================
-- §6. ВИТРИНА p = 31: T = 15 < p − 1 (dlog по ПОДГРУППЕ ⟨10⟩)
-- ============================================================

instance instFactPrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by norm_num⟩

/-- `10` — первообразный корень порядка 15 в `ZMod 31` (10^15 = 1, меньшие
показатели 1..14 не дают 1). -/
theorem isPrimitiveRoot_ten_thirty_one : IsPrimitiveRoot (10 : ZMod 31) 15 := by
  refine (IsPrimitiveRoot.iff (by norm_num)).mpr ⟨by decide, fun l _ hl => ?_⟩
  interval_cases l <;> decide

/-- `T = ord_31(10) = 15`. -/
theorem thirty_one_orderOf : orderOf (10 : ZMod 31) = 15 :=
  (IsPrimitiveRoot.iff_orderOf).mp isPrimitiveRoot_ten_thirty_one

/-- `T = 15 < 30 = p − 1`: база 10 не порождает всю группу (Z/31)^× —
dlog определён лишь на подгруппе ⟨10⟩ (индекс 2). -/
theorem thirty_one_orderOf_lt : orderOf (10 : ZMod 31) < 31 - 1 := by
  rw [thirty_one_orderOf]
  norm_num

/-- ВТОРОЕ «УДВОЕНИЕ» ОКНА t ≤ 6 (GP2 §5.2): `10⁶ = 31·32258 + 2`,
`dlog₁₀(2) = 6` — пара (A, r) = (32258, 2). -/
theorem thirty_one_dlog10_two : dlog10 (p := 31) (2 : ZMod 31) = 6 := by
  have h := dlog10_eq_mod_orderOf (p := 31) (by decide : (10 : ZMod 31) ≠ 0) (t := 6)
    (by decide : (10 : ZMod 31) ^ 6 = 2)
  rw [thirty_one_orderOf] at h
  norm_num at h
  exact h

/-- «Удвоение» p = 31 (числовая форма): `10⁶ = 31·32258 + 2`. -/
theorem thirty_one_doubling : 10 ^ 6 = 31 * 32258 + 2 := by norm_num

/-- ВИТРИНА p = 31: `10⁶ ≡ 2 (mod 31)`, `10⁶ = 31·32258 + 2`, `dlog₁₀(2) = 6`. -/
theorem thirty_one_showcase :
    (10 : ZMod 31) ^ 6 = 2 ∧ 10 ^ 6 = 31 * 32258 + 2 ∧
      dlog10 (p := 31) (2 : ZMod 31) = 6 :=
  ⟨by decide, thirty_one_doubling, thirty_one_dlog10_two⟩

-- ============================================================
-- §7. ОТСУТСТВИЕ «УДВОЕНИЙ»: p = 11, p = 13 (2 ∉ ⟨10⟩)
-- ============================================================

instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- p = 11: «удвоение» невозможно (10 ≡ −1, ⟨10⟩ = {1, 10}; 2 ∉ ⟨10⟩). Если бы
`10^t = 2`, то `2² = 10^{2t} = (10²)^t = 1`, но `2² = 4 ≠ 1` в `ZMod 11`. -/
theorem eleven_no_doubling : ¬ ∃ t : ℕ, (10 : ZMod 11) ^ t = 2 := by
  rintro ⟨t, ht⟩
  have h2 : (10 : ZMod 11) ^ (2 * t) = 1 := by
    have h1 : (10 : ZMod 11) ^ 2 = 1 := by decide
    rw [pow_mul, h1, one_pow]
  have hpow : (2 : ZMod 11) ^ 2 = 1 := by
    have h := congrArg (fun x : ZMod 11 => x ^ 2) ht
    rw [← pow_mul] at h
    rw [mul_comm t 2] at h
    rw [← h]
    exact h2
  exact absurd hpow (by decide)

/-- p = 13: «удвоение» невозможно (T = 6, 2 ∉ ⟨10⟩; см. GP2 §5.2). Если бы
`10^t = 2`, то `2^6 = 10^{6t} = (10⁶)^t = 1`, но `2^6 = 64 ≡ 12 ≠ 1` в `ZMod 13`. -/
theorem thirteen_no_doubling : ¬ ∃ t : ℕ, (10 : ZMod 13) ^ t = 2 := by
  rintro ⟨t, ht⟩
  have h2 : (10 : ZMod 13) ^ (6 * t) = 1 := by
    have h1 : (10 : ZMod 13) ^ 6 = 1 := by decide
    rw [pow_mul, h1, one_pow]
  have hpow : (2 : ZMod 13) ^ 6 = 1 := by
    have h := congrArg (fun x : ZMod 13 => x ^ 6) ht
    rw [← pow_mul] at h
    rw [mul_comm t 6] at h
    rw [← h]
    exact h2
  exact absurd hpow (by decide)

/-- ЧЕСТНАЯ ФИКСАЦИЯ: при `r ∉ ⟨10⟩` (например, r = 2, p = 13) `dlog10` возвращает
значение по умолчанию 0 — все содержательные теоремы используют свидетельство
`∃ k, 10^k = r`. -/
theorem thirteen_dlog10_two_def : dlog10 (p := 13) (2 : ZMod 13) = 0 := by
  rw [dlog10, dite_eq_right thirteen_no_doubling]

-- ============================================================
-- §8. ГРАНИЦЫ ЗАКРЫТОГО / TODO
-- ============================================================
-- Machine-checked здесь:
--   * dlog по базе 10 на подгруппе ⟨10⟩ ⊆ (Z/p)^× (определение, минимальность,
--     граница < T, нулевой случай, аддитивность) — §1–§2;
--   * ГЛАВНЫЙ МОСТ §98: 10^t = r ⟹ dlog10 r = t mod T, эквивалентные формы,
--     характеризация «dlog = min окно», периодичность, Nat-форма 10^T ≡ 1 (mod p) — §3;
--   * рациональное ядро GP `A/(10^t − r) = 1/p` и совмещённая форма — §4;
--   * витрины p = 7 (таблицы, удвоение, зеркало A = r·p, связь с padic_recip,
--     rota_music, dlog_table), p = 31 (T = 15 < p−1), отсутствие удвоений p = 11, 13 — §5–§7.
--
-- Честный TODO (вне этого файла):
--   1) КОНЕЧНЫЕ ЧАСТИЧНЫЕ СУММЫ прямого ряда Σ A·r^k/10^{t(k+1)}: тождество
--      S_N = (1/p)(1 − q^N), q = r/10^t (геометрическая сумма над ℚ) —
--      не формализовано; здесь дано только предельное ядро `gp_identity`.
--      Обратное направление (C-ряд, −1/p) — в padic_recip.lean (§96).
--   2) ЦИФРОВОЙ СЛОЙ (ofDigits / List.rotate ↔ rot) — см. TODO rotate_shift.lean §7.
--   3) Алгоритмический DLP (вычисление dlog) — вне Lean; dlog10 невычислим
--      (Nat.find), витрины доказаны проверками.
--   4) Полная классификация «красивых» GP-пар (score, ТОП-15, 1 886 014 решений) —
--      данные GP1/GP2 (§97, класс L4), в Lean не переносятся.
-- ============================================================

end GpDlog
