import Mathlib

/-!
# wieferich_balance.lean — V23: витрина «Виферих-баланса» k-грамм (LEANIFY §15, P2)

ОТЧЁТЫ-ИСТОЧНИКИ (формулировки взяты оттуда дословно):
  * `ath/research/V23_WIEFERICH_BALANCE.md` — V23: «Виферих-баланс» в ОБЩЕМ случае;
  * `ath/docs/WEIFERICH_TABLES.md` §8.2 — каноническая сводка T42/T22;
  * `ath/docs/LEANIFY_PLAN.md` §15 (P2): «T42 vs T22, 641 проверка, 0 нарушений
    нормы; M = 487² — исключение»;
  * скрипт независимых проверок: `ath/research/v23_wieferich_balance.py`.

## Точная формулировка баланса (из отчёта V23)

**T42 (общая теорема — тождество для ЛЮБОГО модуля).** Пусть M ≥ 2, gcd(M,b) = 1,
T = ord_M(b), H = ⟨b⟩ = {r_i = b^i mod M : i = 0..T−1} (|H| = T). Период 1/M
состоит из T цифр d_i = ⌊b·r_i/M⌋, и k-грамма на позиции i (циклическое окно)
равна g_i = d_i·b^{k−1} + … + d_{i+k−1} = ⌊b^k·r_i/M⌋. Тогда

    mult(j) = #{i < T : g_i = j} = #{r ∈ H : ⌊b^k·r/M⌋ = j}.

Одна строка доказательства: b^k·r_i = M·g_i + r_{i+k} ⟹ g_i = ⌊b^k·r_i/M⌋
(лемма `kgram_identity` ниже). Следствие: кратности зависят ТОЛЬКО от МНОЖЕСТВА
остатков H — ни от порядка обхода, ни от простоты M, ни от Виферих-свойства.

**T22 (частный случай: P простое, полная орбита T = P−1, H = {1,…,P−1}).**

    mult(j) = ⌈(j+1)P/b^k⌉ − ⌈jP/b^k⌉ − [j = 0]

(поправка −[j=0] убирает остаток 0, которого нет в H; член [j = b^k−1, b^k | P]
для простого P, b^k ∤ P не возникает).

## Открытие V23: что ломается и где

  * **M = 487² = 237169 — исключение для наивного floor/ceil-баланса.**
    487 — Виферих base 10 (10^486 ≡ 1 (mod 487²), период 486), орбита H —
    «тонкое» подмножество: |H| = 486 из M−1 = 237168 остатков. Фактический
    k=1-спектр периода 1/487² = {0×49, 1×39, 2×50, 3×57, 4×48, 5×48, 6×57,
    7×50, 8×39, 9×49}: кратности 39..57 вместо floor/ceil(M/10) = 23716/23717
    и НЕ в {48, 49} = {⌊T/10⌋, ⌈T/10⌉}. Потолочная формула T22 с модулем M
    даёт Σ = M−1 = 237168 ≠ T = 486.
  * **Контроли — норма выполняется.** P = 487 (full reptend, орбита H = все
    ненулевые остатки {1,…,486}): k=1-спектр {0×48, 1×49, …, 9×48} — в точности
    T22, кратности 48/49 = {⌊486/10⌋, ⌈486/10⌉}; норма k=2 — {4, 5}. P = 3
    (Виферих, T=1, орбита H={1} не полная): T42 точен, а T22 приписывает
    ЛОЖНЫЕ граммы (6 при k=1, 66 при k=2). Составные M = 9, 49, 343 — норма
    в порядке (T42 не требует простоты).
  * **Массовый скан** (вне Lean, `v23_wieferich_balance.py`): все простые
    P ≤ 1000, gcd(P,10) = 1, k ≤ 5 — 166 простых, 641 проверка (P,k),
    0 нарушений T42 (включая Виферих {3, 487}); T22 на full reptend — 0
    нарушений; на non-full — 0 случайных совпадений (Σ = P−1 ≠ T).

ВЫВОД: 487² — не исключение из T42 (T42 — тождество, оно выполняется и для
487²); исключение — НАИВНЫЙ floor/ceil-баланс: на P² орбита тонка, и кратности
правильно считает только формула по множеству H. Виферих-свойство иррелевантно.

## Витрины этого файла (machine-checked; 0 sorry/axiom/native_decide)

  (A) M = 487²: полный k=1-спектр (контрпример нормы); Σ = 486; k=2: кратности
      0, 8, 10 вне {4,5}; k=3: 4 вне {0,1}; T22 с M даёт 23716/23717 и Σ = M−1;
      T42-мост «период → множество H» (k=1, j=1; остатки r_i при i < 486
      различны — Nodup, т.е. |H| = 486).
  (B) P = 487: полные k=1,2-спектры (прямой счёт по периоду); нормы k=1,2
      (0/1 при k=3 — выборочно); T22 = факт (k=1,2); Σ спектра k=1 = 486.
  (C) P = 3: спектр k=1; нормы k=1,2; ложные граммы T22 (6 при k=1, 66 при k=2).
  (D) M = 9, 49, 343: спектры k=1 и норма (составные модули — без простоты).

Общие леммы: `kgram_identity` (тождество T42), `kgram_lt` (g_i < b^k),
`lmult_eq_lmultH_of_nodup` (счёт по периоду = счёт по множеству H),
`lmult_eq_lmulR_of_perm` (H = {1..T} ⟹ счёт по отрезку).

Компиляция (cwd = ath/lean):
  python3 m2_compile.py wieferich_balance.lean --olean
-/

namespace WieferichBalance

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

-- ============================================================
-- §0. ОСТАТКИ ОРБИТЫ r_i = b^i mod M
-- ============================================================

/-- Вычислимая форма остатка орбиты: r_0 = 1 % M, r_{i+1} = r_i·b % M
(равенство `b^i % M` — лемма `residue_eq`). -/
def residue (M b : ℕ) : ℕ → ℕ
  | 0 => 1 % M
  | i + 1 => (residue M b i * b) % M

/-- `residue M b i` — это в точности `b^i % M`. -/
theorem residue_eq (M b i : ℕ) : residue M b i = b ^ i % M := by
  induction i with
  | zero => simp [residue]
  | succ i ih =>
      simp only [residue, ih, Nat.pow_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

-- ============================================================
-- §1. k-ГРАММЫ: ОПРЕДЕЛЕНИЕ И ТОЖДЕСТВО T42
-- ============================================================

/-- k-грамма позиции i (T42): g_i = ⌊b^k·r_i/M⌋, r_i = b^i mod M. -/
def kgram (M b k i : ℕ) : ℕ := b ^ k * residue M b i / M

/-- **Тождество T42** (одна строка): b^k·r_i = M·g_i + r_{i+k}. -/
theorem kgram_identity (M b k i : ℕ) :
    b ^ k * residue M b i = M * kgram M b k i + residue M b (i + k) := by
  unfold kgram
  have hmod : b ^ k * residue M b i % M = residue M b (i + k) := by
    rw [residue_eq, residue_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← Nat.pow_add, Nat.add_comm]
  calc b ^ k * residue M b i
      = M * (b ^ k * residue M b i / M) + b ^ k * residue M b i % M :=
        (Nat.div_add_mod (b ^ k * residue M b i) M).symm
    _ = M * (b ^ k * residue M b i / M) + residue M b (i + k) := by rw [hmod]

/-- k-грамма лежит в [0, b^k): g_i < b^k (для M > 0, b > 0). -/
theorem kgram_lt (M b k i : ℕ) (hM : 0 < M) (hb : 0 < b) : kgram M b k i < b ^ k := by
  unfold kgram
  rw [Nat.div_lt_iff_lt_mul hM]
  have hr : residue M b i < M := by
    rw [residue_eq]
    exact Nat.mod_lt _ hM
  exact Nat.mul_lt_mul_of_pos_left hr (pow_pos hb k)

-- ============================================================
-- §2. КРАТНОСТИ k-ГРАММ: ФАКТ (период) И ФОРМА T42 (множество H)
-- ============================================================

/-- Фактическая кратность k-граммы j в периоде 1/M длины T. -/
def lmult (M b T k j : ℕ) : ℕ := ((List.range T).filter (fun i => kgram M b k i = j)).length

/-- T42-форма: кратность как счёт по МНОЖЕСТВУ остатков H = {r_i : i < T}. -/
def lmultH (M b T k j : ℕ) : ℕ :=
  ((((List.range T).map (fun i => residue M b i)).dedup).filter
    (fun r => b ^ k * r / M = j)).length

/-- Счёт по отрезку [1, T] (для модулей с полной орбитой H = {1,…,T}). -/
def lmulR (M b T k j : ℕ) : ℕ :=
  (((List.range T).map (fun r => r + 1)).filter (fun r => b ^ k * r / M = j)).length

/-- **Мост T42 = факт.** Если остатки r_i (i < T) различны, счёт по периоду
равен счёту по множеству H: кратности зависят только от множества остатков. -/
theorem lmult_eq_lmultH_of_nodup (M b T k j : ℕ)
    (h : ((List.range T).map (fun i => residue M b i)).Nodup) :
    lmult M b T k j = lmultH M b T k j := by
  unfold lmult lmultH
  rw [List.dedup_eq_self.mpr h]
  rw [List.filter_map, List.length_map]
  rfl

/-- **Мост H = {1,…,T}.** Если множество остатков (без дублей) — в точности
[1,…,T], кратности считаются по отрезку [1, T]. -/
theorem lmult_eq_lmulR_of_perm {M b T : ℕ}
    (h1 : ((List.range T).map (fun i => residue M b i)).Nodup)
    (h2 : List.Perm (((List.range T).map (fun i => residue M b i)).dedup)
      ((List.range T).map (fun r => r + 1)))
    (k j : ℕ) : lmult M b T k j = lmulR M b T k j := by
  have hl : List.Perm ((List.range T).map (fun i => residue M b i))
      ((List.range T).map (fun r => r + 1)) := by
    rwa [List.dedup_eq_self.mpr h1] at h2
  have hlen : (((List.range T).map (fun i => residue M b i)).filter
      (fun r => b ^ k * r / M = j)).length
      = (((List.range T).map (fun r => r + 1)).filter
      (fun r => b ^ k * r / M = j)).length :=
    (hl.filter (fun r => b ^ k * r / M = j)).length_eq
  rw [lmult_eq_lmultH_of_nodup M b T k j h1]
  unfold lmultH lmulR
  rw [List.dedup_eq_self.mpr h1]
  exact hlen

/-- Спектр кратностей k-грамм: список mult(j) для j = 0..b^k−1. -/
def spectrum (M b T k : ℕ) : List ℕ := (List.range (b ^ k)).map (fun j => lmult M b T k j)

-- ============================================================
-- §3. ПОТОЛОЧНАЯ ФОРМУЛА T22 (частный случай полной орбиты)
-- ============================================================

/-- Разность потолков ⌈(j+1)P/D⌉ − ⌈jP/D⌉ (D = b^k). -/
def ceilDiff (P b k j : ℕ) : ℕ :=
  ((j + 1) * P + b ^ k - 1) / b ^ k - (j * P + b ^ k - 1) / b ^ k

/-- **T22**: мультиформула полной орбиты: ceilDiff с поправкой −[j=0]. -/
def ceilT22 (P b k j : ℕ) : ℕ := ceilDiff P b k j - (if j = 0 then 1 else 0)

-- ============================================================
-- §4. НОРМА floor/ceil И ПРЕДИКАТ БАЛАНСА
-- ============================================================

/-- **Норма floor/ceil**: все кратности списка лежат в {⌊T/D⌋, ⌈T/D⌉},
D = b^k: «идеально сбалансированный» спектр. -/
abbrev IsBalanced (l : List ℕ) (T D : ℕ) : Prop :=
  l.all (fun m => decide (m = T / D ∨ m = (T + D - 1) / D)) = true

/-- Характеризация нормы поэлементно. -/
theorem isBalanced_iff {l : List ℕ} {T D : ℕ} :
    IsBalanced l T D ↔ ∀ m ∈ l, m = T / D ∨ m = (T + D - 1) / D := by
  unfold IsBalanced
  rw [List.all_eq_true]
  constructor
  · intro h m hm
    exact of_decide_eq_true (h m hm)
  · intro h m hm
    exact decide_eq_true (h m hm)

-- ============================================================
-- §5. ВИТРИНЫ
-- ============================================================

-- ------------------------------------------------------------
-- (A) КОНТРПРИМЕР: M = 487² = 237169 — баланс ломается
--     10^486 ≡ 1 (mod 487²) — Виферих base 10 (weiferich_witnesses.lean);
--     период T = ord_{487²}(10) = 486; |H| = 486 из M−1 = 237168 остатков.
-- ------------------------------------------------------------

/-- **Полный k=1-спектр периода 1/487²** (контрпример нормы):
кратности 39..57, а не 23716/23717 и не {48, 49}. -/
theorem wb_spec_487sq_k1 :
    spectrum 237169 10 486 1 = [49, 39, 50, 57, 48, 48, 57, 50, 39, 49] := by decide

/-- Σ кратностей k=1 равна T = 486 (спектр — разбиение 486 позиций). -/
theorem wb_sum_487sq_k1 : (spectrum 237169 10 486 1).sum = 486 := by
  rw [wb_spec_487sq_k1]
  norm_num

/-- **КОНТРПРИМЕР (k=1): floor/ceil-баланс ломается.** -/
theorem wb_not_balanced_487sq_k1 : ¬ IsBalanced (spectrum 237169 10 486 1) 486 10 := by
  rw [wb_spec_487sq_k1]
  unfold IsBalanced
  decide

/-- **КОНТРПРИМЕР (k=2):** норма k=2 — {4, 5}, а факт даёт 0, 8 и 10. -/
theorem wb_counts_487sq_k2 :
    lmult 237169 10 486 2 0 = 8 ∧ lmult 237169 10 486 2 19 = 0 ∧
      lmult 237169 10 486 2 33 = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **КОНТРПРИМЕР (k=3):** норма k=3 — {0, 1}, а факт даёт 4. -/
theorem wb_count_487sq_k3 : lmult 237169 10 486 3 0 = 4 := by decide

/-- Остатки r_i = 10^i mod 487², i < 486, различны (|H| = T = 486). -/
theorem wb_nodup_487sq :
    ((List.range 486).map (fun i => residue 237169 10 i)).Nodup := by decide

/-- **T42 для M = 487²** (k=1, j=1): счёт по периоду = счёт по множеству H
(тождество выполняется и на «толстом» модуле). -/
theorem wb_t42_487sq :
    lmult 237169 10 486 1 1 = lmultH 237169 10 486 1 1 :=
  lmult_eq_lmultH_of_nodup 237169 10 486 1 1 wb_nodup_487sq

/-- Числовое значение T42-формы для 487² (j=1): 39. -/
theorem wb_lmultH_487sq : lmultH 237169 10 486 1 1 = 39 := by
  rw [← wb_t42_487sq]
  decide

/-- Потолочная T22 с модулем M: факт 49 ≠ 23716 и 39 ≠ 23717 — «не работает». -/
theorem wb_t22_487sq_fails :
    lmult 237169 10 486 1 0 = 49 ∧ ceilT22 237169 10 1 0 = 23716 ∧
      lmult 237169 10 486 1 1 = 39 ∧ ceilT22 237169 10 1 1 = 23717 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Σ потолочной T22 с M равна M−1 = 237168 ≠ T = 486. -/
theorem wb_t22_487sq_sum :
    ((List.range 10).map (fun j => ceilT22 237169 10 1 j)).sum = 237168 := by decide

-- ------------------------------------------------------------
-- (B) КОНТРОЛЬ: P = 487 (Виферих, full reptend; H = {1,…,486}) — норма
-- ------------------------------------------------------------

/-- **Спектр k=1 для P = 487** — в точности потолочная норма {48, 49}. -/
theorem wb_spec_487_k1 :
    spectrum 487 10 486 1 = [48, 49, 49, 48, 49, 49, 48, 49, 49, 48] := by decide

/-- Σ спектра k=1 для 487 равна T = 486. -/
theorem wb_sum_487_k1 : (spectrum 487 10 486 1).sum = 486 := by
  rw [wb_spec_487_k1]
  norm_num

/-- **НОРМА (k=1): баланс 48/49 выполняется.** -/
theorem wb_norm_487_k1 : IsBalanced (spectrum 487 10 486 1) 486 10 := by
  rw [wb_spec_487_k1]
  unfold IsBalanced
  decide

/-- **Спектр k=2 для P = 487** — кратности 4/5 (норма k=2). -/
theorem wb_spec_487_k2 :
    spectrum 487 10 486 2 =
      [4, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4,
       5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5,
       5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5,
       5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5,
       5, 5, 5, 4] := by decide

/-- **НОРМА (k=2): баланс 4/5 выполняется.** -/
theorem wb_norm_487_k2 : IsBalanced (spectrum 487 10 486 2) 486 100 := by
  rw [wb_spec_487_k2]
  unfold IsBalanced
  decide

/-- **T22 = факт (P = 487, k=1).** -/
theorem wb_t22_487_k1 :
    spectrum 487 10 486 1 = (List.range 10).map (fun j => ceilT22 487 10 1 j) := by
  rw [wb_spec_487_k1]
  decide

/-- **T22 = факт (P = 487, k=2).** -/
theorem wb_t22_487_k2 :
    spectrum 487 10 486 2 = (List.range 100).map (fun j => ceilT22 487 10 2 j) := by
  rw [wb_spec_487_k2]
  decide

/-- Выборочная проверка нормы k=3 (полный спектр k=3 — 1000 значений;
кратности 0/1: граммы 2 и 3). -/
theorem wb_counts_487_k3 :
    lmult 487 10 486 3 2 = 1 ∧ lmult 487 10 486 3 3 = 0 := by
  refine ⟨?_, ?_⟩ <;> decide

-- ------------------------------------------------------------
-- (C) КОНТРОЛЬ: P = 3 (Виферих, НЕ full reptend, T = 1, H = {1}) —
--     T42 точен, T22 даёт ложные граммы
-- ------------------------------------------------------------

theorem wb_nodup_3 : ((List.range 1).map (fun i => residue 3 10 i)).Nodup := by decide

theorem wb_perm_3 :
    List.Perm (((List.range 1).map (fun i => residue 3 10 i)).dedup)
      ((List.range 1).map (fun r => r + 1)) := by decide

/-- Мост: для P=3 (H = {1}) кратности периода считаются по отрезку [1,1]. -/
theorem wb_lmult_3_eq (k j : ℕ) : lmult 3 10 1 k j = lmulR 3 10 1 k j :=
  lmult_eq_lmulR_of_perm wb_nodup_3 wb_perm_3 k j

/-- T42-форма для P=3: граммы 6 в периоде нет (счёт по H = {1}). -/
theorem wb_t42_3 : lmultH 3 10 1 1 6 = 0 := by decide

/-- Спектр 1/3 = 0.(3): единственная грамма — «3» (кратность 1). -/
theorem wb_spec_3_k1 : spectrum 3 10 1 1 = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0] := by decide

/-- Норма k=1 для P=3: кратности {0, 1} = {⌊1/10⌋, ⌈1/10⌉}. -/
theorem wb_norm_3_k1 : IsBalanced (spectrum 3 10 1 1) 1 10 := by
  rw [wb_spec_3_k1]
  unfold IsBalanced
  decide

/-- Норма k=2 для P=3: факт — {33×1}. -/
theorem wb_norm_3_k2 : IsBalanced (spectrum 3 10 1 2) 1 100 := by
  unfold IsBalanced
  decide

/-- **T22 ложна при неполной орбите (P=3, k=1):** формула приписывает
грамме 6 кратность 1, но в периоде 1/3 граммы 6 нет. -/
theorem wb_t22_3_k1_false :
    lmulR 3 10 1 1 6 = 0 ∧ ceilT22 3 10 1 6 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **T22 ложна при неполной орбите (P=3, k=2):** грамма 66 — фиктивная. -/
theorem wb_t22_3_k2_false :
    lmulR 3 10 1 2 66 = 0 ∧ ceilT22 3 10 2 66 = 1 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- Потолочный спектр T22 для P=3 (с ложной граммой 6). -/
theorem wb_t22_3_k1 :
    (List.range 10).map (fun j => ceilT22 3 10 1 j)
      = [0, 0, 0, 1, 0, 0, 1, 0, 0, 0] := by decide

/-- T22 ≠ факт (P=3, k=1): ложная грамма 6. -/
theorem wb_t22_3_k1_differs :
    spectrum 3 10 1 1 ≠ (List.range 10).map (fun j => ceilT22 3 10 1 j) := by
  rw [wb_spec_3_k1]
  decide

-- ------------------------------------------------------------
-- (D) СОСТАВНЫЕ МОДУЛИ: T42/норма не требуют простоты
-- ------------------------------------------------------------

/-- M = 9: орбита H = {1}, период 0.(1); спектр k=1. -/
theorem wb_spec_9_k1 : spectrum 9 10 1 1 = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

/-- T42-форма для M=9: грамма 1 — единственная (H = {1}). -/
theorem wb_t42_9 : lmultH 9 10 1 1 1 = 1 := by decide

theorem wb_norm_9_k1 : IsBalanced (spectrum 9 10 1 1) 1 10 := by
  rw [wb_spec_9_k1]
  unfold IsBalanced
  decide

/-- M = 49: T = 42, спектр k=1 {4, 5} — норма. -/
theorem wb_spec_49_k1 : spectrum 49 10 42 1 = [4, 4, 4, 5, 4, 4, 5, 4, 4, 4] := by
  decide

theorem wb_norm_49_k1 : IsBalanced (spectrum 49 10 42 1) 42 10 := by
  rw [wb_spec_49_k1]
  unfold IsBalanced
  decide

/-- M = 343: T = 294, спектр k=1 {29, 30} — норма. -/
theorem wb_spec_343_k1 :
    spectrum 343 10 294 1 = [30, 29, 29, 30, 29, 29, 30, 29, 29, 30] := by decide

theorem wb_norm_343_k1 : IsBalanced (spectrum 343 10 294 1) 294 10 := by
  rw [wb_spec_343_k1]
  unfold IsBalanced
  decide

-- ============================================================
-- §6. СВОДКА V23
-- ============================================================

/-- **Итог V23**: для M = 487² наивная норма ломается (контрпример), для
контролей (P = 487 full reptend, P = 3 вырожденный Виферих) — выполняется. -/
theorem v23_summary :
    (¬ IsBalanced (spectrum 237169 10 486 1) 486 10) ∧
      IsBalanced (spectrum 487 10 486 1) 486 10 ∧
      IsBalanced (spectrum 487 10 486 2) 486 100 ∧
      IsBalanced (spectrum 3 10 1 1) 1 10 :=
  ⟨wb_not_balanced_487sq_k1, wb_norm_487_k1, wb_norm_487_k2, wb_norm_3_k1⟩

end WieferichBalance
