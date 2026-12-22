import giri_freq

/-!
# freq_pilot.lean — FREQ-PILOT: пилотный слой частот цифр (7)–(10)

Пилотная формализация частот цифр периода `1/p` в базе `b` по статье
K. Girstmair, «Digit frequencies and class numbers», arXiv:2606.04512
(разбор плана — `ath/research/freq_7_10_recon.md`, §2: рамка `p > 3`, `b ≥ 2`,
`p ∤ b`, случай полупериода `m = ord_p(b) = (p−1)/2`, `⟨b⟩ = Q`).

## Взятый фрагмент (самый посильный из плана F0)

Формализовано «определение частоты в интервале» и обслуживающий его слой
длинного деления — то, на что опирается вся цепочка §2 статьи (2)–(5):

* §1. Длинное деление: `digitOf p b r = ⌊b·r/p⌋` (цифра по остатку),
  `nextRem p b r = b·r mod p` (следующий остаток); леммы
  `digitOf_lt` (цифра < b), `nextRem_lt`/`nextRem_pos` (остаток снова в [1,p−1]),
  `inI_unique` (единственность цифры) и центральная
  **`inI_iff_digitOf`** — формула (2) статьи в «остаточной» форме:
  `r ∈ I_k ⟺ ⌊b·r/p⌋ = k` для `1 ≤ r < p`, `p ∤ b`.
* §2. Частоты:
  - `winFreq p b S k` — частота цифры `k` в окне `S` (число точек `S ∩ I_k`);
  - `posFreq p b N k` — частота цифры `k` среди первых `N` позиций периода
    (`r_j = b^j mod p`, j = 0..N−1; интервальная форма (2));
  - `winQFreq` — то же по квадратичным вычетам окна (для полупериода это
    и есть `n_{b,k}` статьи: `winQFreq_Icc_eq_ncount`);
  - `posQuarterFreq`/`quarterSize` — квартальные окна (первая четверть
    интервала, `4r ≤ p`);
  - `share`/`quarterShare` — «доли» (в ℚ);
  - **СОХРАНЕНИЕ ЧАСТОТЫ**: `sum_winFreq` (Σ_k winFreq = |S|) и
    `sum_posFreq` (Σ_k posFreq = N) — каждая позиция даёт ровно одну цифру;
  - мосты к `GiriFreq`: `winFreq_Icc_eq_zcount`, `winQFreq_Icc_eq_ncount`
    (частота по всему интервалу = z/q-счётчики проекта).
* §3. Витрины (числа посчитаны `ath/research/freq_pilot_compute.py`, сверены
  и закодированы; проверяются ядром через `decide`):
  - слова цифр 1/p: 1/7 = 0.[142857], 1/11 = 0.[09], 1/13 = 0.[076923];
  - частоты (p=7,11,13, b=10 — десятичные витрины; (7,2),(11,3),(13,4),(17,2) —
    полупериодные пары `ord_p(b) = (p−1)/2`, где `posFreq = ncount`);
  - порядки `orderOf (b : ZMod p)` = длина периода m;
  - квартальные частоты и доли.

## Что НЕ формализовано (осознанно; см. план в отчёте)

Глубокие (7)–(10) требуют: (а) входа SUZ95Eq6(b) — внешней теоремы
Szmidt–Urbanowicz–Zagier 1995; (б) библиотеки характеров `X_b` и ортогональности;
(в) приведения (10) через проводник. Кроме того, общий мост
«`posFreq` = `ncount`» (не только в витринах) требует групповой леммы `⟨b⟩ = Q`
при `ord_p(b) = (p−1)/2` (b — квадрат; единственность подгруппы порядка
`(p−1)/2` в циклической `(Z/p)ˣ`) — она вынесена в план, а в витринах
соответствие `posFreq = ncount` проверено ядром для конкретных пар.

0 sorry / axiom / admit.

Сборка (cwd = ath/lean):
  python3 m2_compile.py freq_pilot.lean --olean --timeout 1800
-/

set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section

open scoped BigOperators

namespace FreqPilot

open GiriFreq

-- ============================================================
-- §1. ДЛИННОЕ ДЕЛЕНИЕ: цифра и остаток (формула (2))
-- ============================================================

/-- Цифра длинного деления: `c = ⌊b·r/p⌋` — цифра, которую даёт остаток `r`
(`c_j = ⌊b·r_{j−1}/p⌋`, `r_{j−1}` — текущий остаток `b^{j−1} mod p`). -/
def digitOf (p b r : ℕ) : ℕ := b * r / p

/-- Следующий остаток: `r ↦ b·r mod p`. -/
def nextRem (p b r : ℕ) : ℕ := b * r % p

/-- Цифра лежит в диапазоне цифр: `digitOf p b r < b` при `r < p`, `b > 0`. -/
lemma digitOf_lt (p b r : ℕ) (hp : 0 < p) (hb : 0 < b) (hrp : r < p) :
    digitOf p b r < b := by
  rw [digitOf, Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left hrp hb

/-- Следующий остаток меньше `p`. -/
lemma nextRem_lt (p b r : ℕ) [Fact p.Prime] : nextRem p b r < p :=
  Nat.mod_lt _ (Fact.out : p.Prime).pos

/-- Следующий остаток положителен: при `p ∤ b` и `1 ≤ r < p` он снова в `[1, p−1]`. -/
lemma nextRem_pos (p b r : ℕ) [Fact p.Prime] (hpb : ¬ p ∣ b) (hr1 : 1 ≤ r)
    (hrp : r < p) : 1 ≤ nextRem p b r := by
  rw [nextRem]
  by_contra h
  have hz : b * r % p = 0 := by omega
  have hd : p ∣ b * r := (Nat.dvd_iff_mod_eq_zero).mpr hz
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with h | h
  · exact hpb h
  · have hle := Nat.le_of_dvd hr1 h
    omega

/-- **Единственность цифры**: два разных `k` не могут содержать одно и то же `r`. -/
lemma inI_unique (p b k₁ k₂ r : ℕ) (h1 : inI p b k₁ r) (h2 : inI p b k₂ r) :
    k₁ = k₂ := by
  obtain ⟨h1l, h1r⟩ := h1
  obtain ⟨h2l, h2r⟩ := h2
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · have hle : (k₁ + 1) * p ≤ k₂ * p := Nat.mul_le_mul_right p (by omega)
    exact absurd (lt_trans (lt_of_le_of_lt hle h2l) h1r) (lt_irrefl _)
  · exact h
  · have hle : (k₂ + 1) * p ≤ k₁ * p := Nat.mul_le_mul_right p (by omega)
    exact absurd (lt_trans (lt_of_le_of_lt hle h1l) h2r) (lt_irrefl _)

/-- **Формула (2) статьи в остаточной форме**: для `1 ≤ r < p`, `p ∤ b`
попадание остатка `r` в интервал `I_k` равносильно тому, что цифра равна `k`:
`r ∈ I_k ⟺ ⌊b·r/p⌋ = k`. -/
lemma inI_iff_digitOf (p b k r : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hr1 : 1 ≤ r) (hrp : r < p) :
    inI p b k r ↔ digitOf p b r = k := by
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := h
    exact Nat.div_eq_of_lt_le (le_of_lt hl) hr
  · intro hk
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    rw [digitOf] at hk
    have hle : k * p ≤ b * r := by
      rw [← hk]
      exact Nat.div_mul_le_self (b * r) p
    have hne : k * p ≠ b * r := by
      intro heq
      have hd : p ∣ b * r := ⟨k, by rw [← heq, mul_comm]⟩
      rcases (Fact.out : p.Prime).dvd_mul.mp hd with h | h
      · exact hpb h
      · have hle' := Nat.le_of_dvd hr1 h
        omega
    have hlt : k * p < b * r := lt_of_le_of_ne hle hne
    have hright : b * r < (k + 1) * p := by
      have hmod := (Nat.div_add_mod (b * r) p).symm
      have hlt2 : (b * r) % p < p := Nat.mod_lt _ hp0
      calc b * r = p * ((b * r) / p) + (b * r) % p := hmod
        _ = p * k + (b * r) % p := by rw [hk]
        _ < p * k + p := Nat.add_lt_add_left hlt2 (p * k)
        _ = (k + 1) * p := by ring
    exact ⟨hlt, hright⟩

-- ============================================================
-- §2. ЧАСТОТЫ: окно, позиции, сохранение, мосты
-- ============================================================

/-- Частота цифры `k` в окне `S` (интервальная форма): число целых точек `S ∩ I_k`. -/
def winFreq (p b : ℕ) (S : Finset ℕ) (k : ℕ) : ℕ :=
  (S.filter (fun r => inI p b k r)).card

/-- Частота цифры `k` среди первых `N` позиций периода: `j ∈ [0,N)`,
`r_j = b^j mod p` (по формуле (2) цифра позиции `j+1` равна `k` ⟺ `r_j ∈ I_k`). -/
def posFreq (p b N k : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => inI p b k (b ^ j % p))).card

/-- Q-версия оконной частоты: число квадратичных вычетов окна `S`, дающих цифру `k`
(при полупериоде `⟨b⟩ = Q` и `S = Icc 1 (p−1)` это `n_{b,k}` статьи, см.
`winQFreq_Icc_eq_ncount`). -/
def winQFreq (p b : ℕ) [Fact p.Prime] (S : Finset ℕ) (k : ℕ) : ℕ :=
  ((S.filter (fun r => inI p b k r)).filter (fun r => chi p r = 1)).card

/-- Частота цифры `k` среди позиций, остаток которых лежит в первой четверти
интервала (`4·r ≤ p`). -/
def posQuarterFreq (p b N k : ℕ) : ℕ :=
  ((Finset.range N).filter
    (fun j => inI p b k (b ^ j % p) ∧ 4 * (b ^ j % p) ≤ p)).card

/-- Размер квартального окна: число позиций с остатком в первой четверти. -/
def quarterSize (p b N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun j => 4 * (b ^ j % p) ≤ p)).card

/-- Доля цифры `k` среди первых `N` позиций периода (в ℚ). -/
def share (p b N k : ℕ) : ℚ := (posFreq p b N k : ℚ) / (N : ℚ)

/-- Доля цифры `k` в первой четверти (среди позиций с остатком ≤ p/4). -/
def quarterShare (p b N k : ℕ) : ℚ :=
  (posQuarterFreq p b N k : ℚ) / (quarterSize p b N : ℚ)

/-- Слово цифр длинного деления `c_1 … c_N` (`c_{j+1} = digitOf (b^j mod p)`). -/
def digitList (p b N : ℕ) : List ℕ :=
  (List.range N).map (fun j => digitOf p b (b ^ j % p))

-- ---- мосты к GiriFreq -----------------------------------------------------

/-- Частота по всему интервалу — это `zcount` проекта: `winFreq (Icc 1 (p−1)) = z`. -/
lemma winFreq_Icc_eq_zcount (p b k : ℕ) [Fact p.Prime] :
    winFreq p b (Finset.Icc 1 (p - 1)) k = zcount p b k := by
  simp only [winFreq, zcount, IC]

/-- Q-частота по всему интервалу — это `ncount` проекта (`= qcount`):
в полупериодном случае `posFreq` совпадает с ней (см. витрины §3). -/
lemma winQFreq_Icc_eq_ncount (p b k : ℕ) [Fact p.Prime] :
    winQFreq p b (Finset.Icc 1 (p - 1)) k = ncount p b k := by
  simp only [winQFreq, ncount, qcount, IC]

-- ---- общие леммы о частоте ------------------------------------------------

/-- Вспомогательное: для `r ∈ [1,p−1]` сумма индикаторов `[r ∈ I_k]` по `k < b` равна 1. -/
lemma sum_range_ite_inI (p b r : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (hr1 : 1 ≤ r) (hrp : r < p) :
    ∑ k ∈ Finset.range b, (if inI p b k r then (1 : ℕ) else 0) = 1 := by
  have hk0 : digitOf p b r ∈ Finset.range b :=
    Finset.mem_range.mpr (digitOf_lt p b r (Fact.out : p.Prime).pos hb hrp)
  have hstep : ∀ k ∈ Finset.range b,
      (if inI p b k r then (1 : ℕ) else 0)
        = (if k = digitOf p b r then (1 : ℕ) else 0) := by
    intro k _
    by_cases h : k = digitOf p b r
    · subst h
      rw [ite_eq_left ((inI_iff_digitOf p b (digitOf p b r) r hb hpb hr1 hrp).mpr rfl),
        ite_eq_left rfl]
    · have hno : ¬ inI p b k r := by
        rw [inI_iff_digitOf p b k r hb hpb hr1 hrp]
        exact fun hd => h hd.symm
      rw [ite_eq_right hno, ite_eq_right h]
  rw [Finset.sum_congr rfl hstep,
    Finset.sum_ite_eq_of_mem' (Finset.range b) (digitOf p b r) (fun _ => (1 : ℕ)) hk0]

/-- Частота как сумма индикаторов (окно). -/
lemma winFreq_eq_sum (p b : ℕ) (S : Finset ℕ) (k : ℕ) :
    winFreq p b S k = ∑ r ∈ S, (if inI p b k r then (1 : ℕ) else 0) := by
  unfold winFreq
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Частота как сумма индикаторов (первые N позиций). -/
lemma posFreq_eq_sum (p b N k : ℕ) :
    posFreq p b N k
      = ∑ j ∈ Finset.range N, (if inI p b k (b ^ j % p) then (1 : ℕ) else 0) := by
  unfold posFreq
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- **Сохранение частоты (окно)**: `Σ_k winFreq = |S|` — каждая точка окна
даёт ровно одну цифру `k ∈ [0,b)`. -/
theorem sum_winFreq (p b : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b)
    (S : Finset ℕ) (hS : ∀ r ∈ S, 1 ≤ r ∧ r < p) :
    ∑ k ∈ Finset.range b, winFreq p b S k = S.card := by
  calc ∑ k ∈ Finset.range b, winFreq p b S k
      = ∑ k ∈ Finset.range b, ∑ r ∈ S, (if inI p b k r then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun k _ => winFreq_eq_sum p b S k)
    _ = ∑ r ∈ S, ∑ k ∈ Finset.range b, (if inI p b k r then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ _ ∈ S, 1 :=
        Finset.sum_congr rfl (fun r hr =>
          sum_range_ite_inI p b r hb hpb (hS r hr).1 (hS r hr).2)
    _ = S.card := by rw [Finset.card_eq_sum_ones]

/-- **Сохранение частоты (период)**: `Σ_k posFreq = N` для любых `N`
(позиции `j ∈ [0,N)`, остатки `b^j mod p ∈ [1,p−1]` при `p ∤ b`). -/
theorem sum_posFreq (p b N : ℕ) [Fact p.Prime] (hb : 0 < b) (hpb : ¬ p ∣ b) :
    ∑ k ∈ Finset.range b, posFreq p b N k = N := by
  have hpow1 : ∀ j, 1 ≤ b ^ j % p := by
    intro j
    by_contra h
    have hz : b ^ j % p = 0 := by omega
    have hd : p ∣ b ^ j := (Nat.dvd_iff_mod_eq_zero).mpr hz
    exact hpb ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  calc ∑ k ∈ Finset.range b, posFreq p b N k
      = ∑ k ∈ Finset.range b, ∑ j ∈ Finset.range N,
          (if inI p b k (b ^ j % p) then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl (fun k _ => posFreq_eq_sum p b N k)
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range b,
          (if inI p b k (b ^ j % p) then (1 : ℕ) else 0) :=
        Finset.sum_comm
    _ = ∑ _ ∈ Finset.range N, 1 :=
        Finset.sum_congr rfl (fun j _ =>
          sum_range_ite_inI p b (b ^ j % p) hb hpb (hpow1 j)
            (Nat.mod_lt _ (Fact.out : p.Prime).pos))
    _ = N := by
        rw [Finset.sum_const_nat (s := Finset.range N) (m := 1) (f := fun _ => (1 : ℕ))
              (fun _ _ => rfl), Finset.card_range, mul_one]

/-- Частота не больше числа позиций. -/
lemma posFreq_le (p b N k : ℕ) : posFreq p b N k ≤ N := by
  calc posFreq p b N k ≤ (Finset.range N).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = N := Finset.card_range N

/-- Частота в окне не больше размера окна. -/
lemma winFreq_le (p b : ℕ) (S : Finset ℕ) (k : ℕ) : winFreq p b S k ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

-- ============================================================
-- §3. ВИТРИНЫ p = 7, 11, 13 (+ 17): числа посчитаны питоном
-- (`ath/research/freq_pilot_compute.py`), закодированы, ядро — `decide`.
-- ============================================================

section Showcases

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

-- (a) слова цифр (длинное деление): 1/p в базе b -----------------------------

/-- 1/7 = 0.[142857]: слово цифр по основанию 10. -/
theorem digits_seven_ten : digitList 7 10 6 = [1, 4, 2, 8, 5, 7] := by decide

/-- 1/11 = 0.[09]: слово цифр по основанию 10. -/
theorem digits_eleven_ten : digitList 11 10 2 = [0, 9] := by decide

/-- 1/13 = 0.[076923]: слово цифр по основанию 10 (полупериод: ord_13(10) = 6). -/
theorem digits_thirteen_ten : digitList 13 10 6 = [0, 7, 6, 9, 2, 3] := by decide

/-- 1/7 в базе 2: 0.[001], период m = 3 = (7−1)/2 (полупериод). -/
theorem digits_seven_two : digitList 7 2 3 = [0, 0, 1] := by decide

/-- 1/11 в базе 3: 0.[00211], период m = 5 = (11−1)/2 (полупериод). -/
theorem digits_eleven_three : digitList 11 3 5 = [0, 0, 2, 1, 1] := by decide

/-- 1/13 в базе 4: 0.[010323], период m = 6 = (13−1)/2 (полупериод). -/
theorem digits_thirteen_four : digitList 13 4 6 = [0, 1, 0, 3, 2, 3] := by decide

/-- 1/17 в базе 2: 0.[00001111], период m = 8 = (17−1)/2 (полупериод). -/
theorem digits_seventeen_two : digitList 17 2 8 = [0, 0, 0, 0, 1, 1, 1, 1] := by decide

-- (b) длины периодов (порядки b mod p) ---------------------------------------

/-- ord_7(2) = 3 = (7−1)/2 — полупериодный случай статьи. -/
theorem order_seven_two : orderOf (2 : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 3)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_11(3) = 5 = (11−1)/2 — полупериод. -/
theorem order_eleven_three : orderOf (3 : ZMod 11) = 5 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 5)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_13(4) = 6 = (13−1)/2 — полупериод. -/
theorem order_thirteen_four : orderOf (4 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_17(2) = 8 = (17−1)/2 — полупериод (ср. `VarianceTh2.orderOf_2_17`). -/
theorem order_seventeen_two : orderOf (2 : ZMod 17) = 8 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 8)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_7(10) = 6 = 7−1 — НЕ полупериод (полный период; рамка статьи не применима). -/
theorem order_seven_ten : orderOf (10 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_11(10) = 2 — НЕ полупериод (короткий период). -/
theorem order_eleven_ten : orderOf (10 : ZMod 11) = 2 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 2)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- ord_13(10) = 6 = (13−1)/2 — полупериод (десятичная витрина статьи). -/
theorem order_thirteen_ten : orderOf (10 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  constructor
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

-- (c) частоты: десятичные витрины -------------------------------------------

/-- 1/7 = 0.[142857]: частоты цифр по основанию 10 (каждая из 1,2,4,5,7,8 — раз). -/
theorem freq_seven_ten :
    posFreq 7 10 6 1 = 1 ∧ posFreq 7 10 6 2 = 1 ∧ posFreq 7 10 6 4 = 1 ∧
    posFreq 7 10 6 5 = 1 ∧ posFreq 7 10 6 7 = 1 ∧ posFreq 7 10 6 8 = 1 ∧
    posFreq 7 10 6 0 = 0 ∧ posFreq 7 10 6 3 = 0 ∧ posFreq 7 10 6 6 = 0 ∧
    posFreq 7 10 6 9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 1/11 = 0.[09]: частоты цифр по основанию 10 (0 и 9 — по разу). -/
theorem freq_eleven_ten :
    posFreq 11 10 2 0 = 1 ∧ posFreq 11 10 2 9 = 1 ∧
    posFreq 11 10 2 1 = 0 ∧ posFreq 11 10 2 5 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- 1/13 = 0.[076923]: частоты цифр по основанию 10 (каждая из 0,2,3,6,7,9 — раз). -/
theorem freq_thirteen_ten :
    posFreq 13 10 6 0 = 1 ∧ posFreq 13 10 6 2 = 1 ∧ posFreq 13 10 6 3 = 1 ∧
    posFreq 13 10 6 6 = 1 ∧ posFreq 13 10 6 7 = 1 ∧ posFreq 13 10 6 9 = 1 ∧
    posFreq 13 10 6 1 = 0 ∧ posFreq 13 10 6 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- (d) полупериод: posFreq = ncount (= число Q∩I_k статьи) -------------------

/-- p = 7, b = 2: `posFreq = ncount`: (2, 1) — частоты цифр 0, 1 за полупериод. -/
theorem freq_half_seven_two :
    posFreq 7 2 3 0 = ncount 7 2 0 ∧ posFreq 7 2 3 1 = ncount 7 2 1 ∧
    ncount 7 2 0 = 2 ∧ ncount 7 2 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- p = 11, b = 3: `posFreq = ncount`: (2, 2, 1). -/
theorem freq_half_eleven_three :
    posFreq 11 3 5 0 = ncount 11 3 0 ∧ posFreq 11 3 5 1 = ncount 11 3 1 ∧
    posFreq 11 3 5 2 = ncount 11 3 2 ∧
    ncount 11 3 0 = 2 ∧ ncount 11 3 1 = 2 ∧ ncount 11 3 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- p = 13, b = 4: `posFreq = ncount`: (2, 1, 1, 2). -/
theorem freq_half_thirteen_four :
    posFreq 13 4 6 0 = ncount 13 4 0 ∧ posFreq 13 4 6 1 = ncount 13 4 1 ∧
    posFreq 13 4 6 2 = ncount 13 4 2 ∧ posFreq 13 4 6 3 = ncount 13 4 3 ∧
    ncount 13 4 0 = 2 ∧ ncount 13 4 1 = 1 ∧ ncount 13 4 2 = 1 ∧
    ncount 13 4 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- p = 13, b = 10 — десятичная витрина статьи: `posFreq = ncount` (полупериод). -/
theorem freq_half_thirteen_ten :
    posFreq 13 10 6 0 = ncount 13 10 0 ∧ posFreq 13 10 6 2 = ncount 13 10 2 ∧
    posFreq 13 10 6 9 = ncount 13 10 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- p = 17, b = 2: `posFreq = ncount`: (4, 4). -/
theorem freq_half_seventeen_two :
    posFreq 17 2 8 0 = ncount 17 2 0 ∧ posFreq 17 2 8 1 = ncount 17 2 1 ∧
    ncount 17 2 0 = 4 ∧ ncount 17 2 1 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- (e) сохранение частоты — общая теорема на конкретных данных --------------

/-- p = 7, b = 2: Σ_k posFreq = 3 (через `sum_posFreq`). -/
theorem sum_seven_two :
    ∑ k ∈ Finset.range 2, posFreq 7 2 3 k = 3 :=
  sum_posFreq 7 2 3 (by norm_num) (by decide)

/-- p = 13, b = 4: Σ_k posFreq = 6. -/
theorem sum_thirteen_four :
    ∑ k ∈ Finset.range 4, posFreq 13 4 6 k = 6 :=
  sum_posFreq 13 4 6 (by norm_num) (by decide)

/-- p = 7, b = 10: Σ_k posFreq = 6 (полный период). -/
theorem sum_seven_ten :
    ∑ k ∈ Finset.range 10, posFreq 7 10 6 k = 6 :=
  sum_posFreq 7 10 6 (by norm_num) (by decide)

/-- p = 13, b = 10: Σ_k posFreq = 6 (полупериод, десятичная витрина). -/
theorem sum_thirteen_ten :
    ∑ k ∈ Finset.range 10, posFreq 13 10 6 k = 6 :=
  sum_posFreq 13 10 6 (by norm_num) (by decide)

/-- Оконная версия: Σ_k winFreq по окну `[1,6]` для p = 7, b = 2. -/
theorem sum_win_seven :
    ∑ k ∈ Finset.range 2, winFreq 7 2 (Finset.Icc 1 (7 - 1)) k = 6 := by
  have hS : ∀ r ∈ Finset.Icc 1 (7 - 1), 1 ≤ r ∧ r < 7 := by
    intro r hr
    have h := Finset.mem_Icc.mp hr
    omega
  have hcard : (Finset.Icc 1 (7 - 1)).card = 6 := by
    rw [Nat.card_Icc]
  rw [sum_winFreq 7 2 (by norm_num) (by decide) (Finset.Icc 1 (7 - 1)) hS, hcard]

-- (f) мосты к zcount/ncount (весь интервал) ---------------------------------

/-- Мост: `winFreq (Icc 1 (p−1)) = zcount` (p = 7, b = 10, k = 1). -/
theorem bridge_zcount_seven : winFreq 7 10 (Finset.Icc 1 (7 - 1)) 1 = zcount 7 10 1 :=
  winFreq_Icc_eq_zcount 7 10 1

/-- Мост: `winQFreq (Icc 1 (p−1)) = ncount` (p = 7, b = 2, k = 0). -/
theorem bridge_ncount_seven :
    winQFreq 7 2 (Finset.Icc 1 (7 - 1)) 0 = ncount 7 2 0 :=
  winQFreq_Icc_eq_ncount 7 2 0

/-- Ядро: `zcount 7 10 1 = 1`, `ncount 7 2 0 = 2` (числа-витрины мостов). -/
theorem bridge_values_seven : zcount 7 10 1 = 1 ∧ ncount 7 2 0 = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

-- (g) квартальные окна (остаток в первой четверти: 4r ≤ p) -----------------

/-- p = 7, b = 2: в первой четверти (r = 1) — одна позиция, цифра 0. -/
theorem quarter_seven_two :
    posQuarterFreq 7 2 3 0 = 1 ∧ quarterSize 7 2 3 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- p = 11, b = 3: квартал — одна позиция (r = 1), цифра 0. -/
theorem quarter_eleven_three :
    posQuarterFreq 11 3 5 0 = 1 ∧ quarterSize 11 3 5 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- p = 13, b = 4: квартал — две позиции (r = 1, 3), обе — цифра 0. -/
theorem quarter_thirteen_four :
    posQuarterFreq 13 4 6 0 = 2 ∧ quarterSize 13 4 6 = 2 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- p = 13, b = 10: квартал — позиции с r = 1, 3 — цифры 0 и 2. -/
theorem quarter_thirteen_ten :
    posQuarterFreq 13 10 6 0 = 1 ∧ posQuarterFreq 13 10 6 2 = 1 ∧
    quarterSize 13 10 6 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- p = 17, b = 2: квартал — три позиции (r = 1, 2, 4), все — цифра 0. -/
theorem quarter_seventeen_two :
    posQuarterFreq 17 2 8 0 = 3 ∧ quarterSize 17 2 8 = 3 := by
  refine ⟨?_, ?_⟩ <;> decide

-- (h) доли (в ℚ) ------------------------------------------------------------

/-- Доля цифры 0 у 1/7 в базе 2: 2/3. -/
theorem share_seven_two : share 7 2 3 0 = 2 / 3 := by
  have h : posFreq 7 2 3 0 = 2 := by decide
  norm_num [share, h]

/-- Доля цифры 1 у 1/7 в базе 2: 1/3. -/
theorem share_seven_two_one : share 7 2 3 1 = 1 / 3 := by
  have h : posFreq 7 2 3 1 = 1 := by decide
  norm_num [share, h]

/-- Доля цифры 0 у 1/11 в базе 3: 2/5. -/
theorem share_eleven_three : share 11 3 5 0 = 2 / 5 := by
  have h : posFreq 11 3 5 0 = 2 := by decide
  norm_num [share, h]

/-- Доля цифры 0 у 1/13 в базе 4: 1/3. -/
theorem share_thirteen_four : share 13 4 6 0 = 1 / 3 := by
  have h : posFreq 13 4 6 0 = 2 := by decide
  norm_num [share, h]

/-- Доля цифры 0 у 1/17 в базе 2: 1/2. -/
theorem share_seventeen_two : share 17 2 8 0 = 1 / 2 := by
  have h : posFreq 17 2 8 0 = 4 := by decide
  norm_num [share, h]

/-- Квартальная доля цифры 0 у 1/13 в базе 4: 1 (обе квартальные позиции — 0). -/
theorem quarterShare_thirteen_four : quarterShare 13 4 6 0 = 1 := by
  have h1 : posQuarterFreq 13 4 6 0 = 2 := by decide
  have h2 : quarterSize 13 4 6 = 2 := by decide
  norm_num [quarterShare, h1, h2]

/-- Квартальная доля цифры 0 у 1/13 в базе 10: 1/2 (вторая позиция — цифра 2). -/
theorem quarterShare_thirteen_ten : quarterShare 13 10 6 0 = 1 / 2 := by
  have h1 : posQuarterFreq 13 10 6 0 = 1 := by decide
  have h2 : quarterSize 13 10 6 = 2 := by decide
  norm_num [quarterShare, h1, h2]

end Showcases

/-!
## План следующих шагов (что нужно для (7)–(10); детали — в отчёте)

* F0-остаток: списки `X_b` (все характеры mod b) как `Finset (MulChar (ZMod b) ℂ)`
  для b ∈ {2,4,5,8,10,12,24}; мост `GiriFreq.BchiSum = p·VarianceTh2.Bchi`.
* F0': **групповой мост `⟨b⟩ = Q`**: при `ord_p(b) = (p−1)/2` элемент b — квадрат
  (`b^((p−1)/2) = 1` в циклической `(Z/p)ˣ`), подгруппа ⟨b⟩ имеет порядок
  `(p−1)/2` и совпадает с подгруппой квадратов (единственность подгруппы данного
  порядка в циклической группе); следствие — общая теорема `posFreq = ncount`
  для полупериода (в витринах §3 она уже проверена ядром).
* F1: параметр-гипотеза `SUZ95Eq6(b)` (внешний вход [SUZ95, Eq. (6)]) и
  формальный вывод (8)/(9) (лемма `B_{χψ} = 0` при чётном χψ, `ψ̄(−x) = ψ(−1)ψ̄(x)`).
* F2: приведение (10) таблично для `b | 24` (проводники, множители `1 − χψ_f(q)`).
* F3: b = 5, 10 через числа классов (`ParamFullClose` + `K5pFinal`).
* FL: конвейеры K3p/K6p — блокируют заземление (13)/(14) для b = 24.
* F4: §5 — унитарность Ψ и обращение «частоты ⇔ B-координаты».
-/

end FreqPilot
