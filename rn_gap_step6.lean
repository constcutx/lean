import rn_gap_step5

/-!
# rn_gap_step6.lean — RN-GAP-6: решёточная форма 2-адического логарифма κ
# (существование и единственность mod 2^n), изометрия L3 в решётке и
# числовой сертификат κ ≡ 17 (mod 32)

Шестой файл серии кирпичей к 2-адической «анатомии» гэпа Рамануджана–Нагеля:
`rnagell_lean.lean` → `rn_gap_step.lean` → `rn_gap_step2.lean` → `rn_gap_step3.lean`
→ `rn_gap_step4.lean` → `rn_gap_step5.lean` → этот.  Заметка-источник:
`ath/docs/final/rn_note/` (леммы L1–L10); отчёт RN-GAP-5 —
`ath/research/rn_gap5_report.md`, §3 (план шага 6: «Z₂ exp/log-слой», опция 2:
«кирпич — exp/log… существование κ = log Z / log A»).

RN-GAP-4 закрыл решёточную форму **корня** (`a`, f = X² − X + 2); RN-GAP-5 —
целочисленную LTE-платформу (`v₂(A^d − 1) = 13 + v₂(d)` для целых d) и слоёную
формулу L5.  Здесь закрывается следующий кирпич той же природы — решёточная форма
**логарифма** `κ` («exp/log-часть» L2–L3 заметки) — полностью в ℤ-терминах, без
Z₂-библиотеки:

## 0. Инфраструктура

* `rn_gap_two_pow_hasV2` — `2^n ‖ 2^n` (точная оценка степени двойки);
* `rn_gap_hasV2_neg` — знак не меняет оценку;
* `rn_gap_odd_of_hasV2_sub_one` — из `2^s ‖ A−1`, `s ≥ 1`, следует нечётность `A`.

## 1. Дискретный логарифм: существование и единственность κ mod 2^n

Пусть `2^s ‖ A−1` (`s ≥ 2`) и `Z ≡ 1 (mod 2^s)` — в приложении `A = a^{2¹¹}`,
`Z = 1 − δa^{−13}`, `s = 13`.  Тогда для каждого `n` существует **ровно один**
`κ < 2^n` с `A^κ ≡ Z (mod 2^{s+n})` — «κ с точностью n битов»:

* `rn_gap_two_pow_sub_one_hasV2` — `2^{s+n} ‖ A^(2^n) − 1` (LTE для показателя
  2^n: это `A^(2^n) = 1 + 2^{s+n}·u`, `u` нечётно);
* `rn_gap_log_lift_step` — **шаг подъёма логарифма**: если `2^{s+n} ∣ A^κ − Z`,
  то `κ' = κ` (если цифра 0) или `κ' = κ + 2^n` (если цифра 1) даёт
  `2^{s+n+1} ∣ A^{κ'} − Z`.  Аналог `rn_gap_lift_step` (RN-GAP-4) для корня;
  переключение цифры — умножением на `A^{2^n} = 1 + 2^{s+n}·u` (`u` нечётно):
  `(A^κZ⁻¹)(A^{2^n}) = 1 + 2^{s+n}(A^κu + c)`, скобка чётна ровно при c = 1;
* `rn_gap_log_exists` — существование (`κ < 2^n`, индукция шага подъёма от базы
  `A^0 = 1 ≡ Z (mod 2^s)`);
* `rn_gap_log_rest` — остаток решения есть решение: `A^(κ mod 2^n) ≡ Z (mod 2^{s+n})`
  (так как `A^(2^n) ≡ 1`);
* `rn_gap_log_unique` — **единственность**: два решения `κ, κ' < 2^n` совпадают
  (остатки по 2^{n-1} равны по индукции; «перескок» `κ' = κ ± 2^{n-1}» невозможен:
  `A^κ(A^{2^{n-1}} − 1)` имеет точную оценку `s+n−1`);
* `rn_gap_log_mod_two_pow` — обе формы одной теоремой (∃! для каждого n);
* `rn_gap_log_compat` — согласованность: остаток решения уровня `n+1` по модулю
  `2^n` есть решение уровня `n`.

Это машинная форма утверждения «`κ = log Z / log A ∈ ℤ₂` существует; κ mod 2^n
однозначно определён» **без Z₂-библиотеки** — отсутствовавший фундамент L2
(ср. RN-GAP-4 §1 для корня `a`).

## 2. Изометрия L3 в решётке

* `rn_gap_log_iso_gt` / `rn_gap_log_iso_lt` — для решения `κ` точности `n` и
  `U` с `2^j ‖ |U − κ|` (`j < n`):  `2^{s+j} ‖ A^U − Z` (разложение
  `A^U − Z = A^min(A^{|U−κ|} − 1) ± (A^κ − Z)`, оценки `s+j` и `≥ s+n` различны);
* `rn_gap_log_iso` — единая форма:  `v₂(A^U − Z) = s + v₂(U − κ)` для всех
  `U ≠ κ` (любой знак разности) — целочисленная форма L3
  (`v₂(A^U − Z) = 13 + v₂(U − κ)` при s = 13).

## 3. Числовой сертификат κ ≡ 17 (mod 32)

Числовые вычеты настоящих `A = a^{2¹¹}` и `Z = 1 − δa^{−13}` по модулю `2¹⁸`
(корень `a ≡ 24667 (mod 2¹⁸)`, `rn_gap_root_24667` из RN-GAP-3):

    A ≡ 57345 = 2¹³·7 + 1,   Z ≡ 188417 = 2¹³·23 + 1   (mod 2¹⁸).

`rn_gap_cert_kappa_mod32`: любое `κ' < 32` с `2¹⁸ ∣ A^{κ'} − Z` равно 17 —
машинное подтверждение сертифицированного в RN-GAP-2 значения `κ ≡ 17 (mod 32)`
(`v₂(1 − κ) = 4`), теперь как следствие общих теорем §1 (не `decide`-перебором
степеней): 17 — решение (`decide`), единственность — теорема.

Политика файла: 0 sorry/axiom/admit/native_decide; числовые проверки — `decide`
(ядро), структурные леммы — обычные термы. -/

noncomputable section

set_option maxRecDepth 200000

namespace Rnagell

-- =====================================================================
-- 0. Инфраструктура: степень двойки, знак, нечётность из оценки
-- =====================================================================

/-- Точная оценка степени двойки: `2^n ‖ 2^n`. -/
lemma rn_gap_two_pow_hasV2 (n : ℕ) : HasV2 ((2 : ℤ) ^ n) n := by
  constructor
  · exact dvd_refl _
  · intro hd
    obtain ⟨c, hc⟩ := hd
    have h2 : (1 : ℤ) = 2 * c := by
      have h := hc
      rw [pow_succ] at h
      rw [mul_assoc] at h
      have h' : (2 : ℤ) ^ n * 1 = (2 : ℤ) ^ n * (2 * c) := by
        rw [mul_one]
        exact h
      exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) h'
    omega

/-- Знак не меняет точную оценку. -/
lemma rn_gap_hasV2_neg {a : ℤ} {s : ℕ} (h : HasV2 a s) : HasV2 (-a) s := by
  constructor
  · exact dvd_neg.mpr h.1
  · intro hd
    apply h.2
    exact dvd_neg.mp hd

/-- Из `2^s ‖ A−1`, `1 ≤ s`, следует нечётность `A`. -/
lemma rn_gap_odd_of_hasV2_sub_one (A : ℤ) {s : ℕ} (hs : 1 ≤ s)
    (hA : HasV2 (A - 1) s) : Odd A := by
  have h2 : (2 : ℤ) ^ 1 ∣ A - 1 := dvd_trans (pow_dvd_pow 2 hs) hA.1
  obtain ⟨c, hc⟩ := h2
  norm_num at hc
  exact ⟨c, by linarith⟩

-- =====================================================================
-- 1. Дискретный логарифм: существование/единственность κ mod 2^n
-- =====================================================================

/-- Точная оценка `2^{s+n} ‖ A^(2^n) − 1` при `2^s ‖ A−1` (`s ≥ 2`).
LTE для показателя-степени двойки: `v₂(A^(2^n) − 1) = s + n`
(множитель `A^(2^n) = 1 + 2^{s+n}·u`, `u` нечётно). -/
lemma rn_gap_two_pow_sub_one_hasV2 (A : ℤ) (s n : ℕ) (hs : 2 ≤ s)
    (hA : HasV2 (A - 1) s) : HasV2 (A ^ (2 ^ n) - 1) (s + n) :=
  rn_gap_lte_mod_four A s hs hA (2 ^ n)
    (Nat.succ_le_of_lt (pow_pos (by norm_num) n)) n
    (by simpa using rn_gap_two_pow_hasV2 n)

/-- ШАГ ПОДЪЁМА ЛОГАРИФМА (аналог `rn_gap_lift_step` для корня).
Если `2^{s+n} ∣ A^κ − Z`, то найдётся `κ' = κ` или `κ' = κ + 2^n` с
`2^{s+n+1} ∣ A^{κ'} − Z`: множитель `A^{2^n} = 1 + 2^{s+n}·u` (`u` нечётно)
переключает цифру частного. -/
lemma rn_gap_log_lift_step (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    (κ : ℕ) (h : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z) :
    ∃ κ' : ℕ, (κ' = κ ∨ κ' = κ + 2 ^ n) ∧
      (2 : ℤ) ^ (s + n + 1) ∣ A ^ κ' - Z := by
  obtain ⟨w, hw⟩ := h
  have hpow : HasV2 (A ^ (2 ^ n) - 1) (s + n) := rn_gap_two_pow_sub_one_hasV2 A s n hs hA
  obtain ⟨u, hu⟩ := hpow.1
  rcases Int.even_or_odd' w with ⟨q, hq | hq⟩
  · refine ⟨κ, Or.inl rfl, ⟨q, ?_⟩⟩
    rw [hw, hq, pow_succ]
    ring
  · have huodd : Odd u := by
      rcases Int.even_or_odd' u with ⟨u', hu' | hu'⟩
      · exfalso
        apply hpow.2
        refine ⟨u', ?_⟩
        rw [hu, hu', pow_succ]
        ring
      · exact ⟨u', hu'⟩
    have hAodd : Odd A := rn_gap_odd_of_hasV2_sub_one A (by omega) hA
    have hAκodd : Odd (A ^ κ) := hAodd.pow
    obtain ⟨a', ha'⟩ := hAκodd
    obtain ⟨u'', hu''⟩ := huodd
    refine ⟨κ + 2 ^ n, Or.inr rfl, ⟨2 * a' * u'' + a' + u'' + q + 1, ?_⟩⟩
    calc A ^ (κ + 2 ^ n) - Z
        = A ^ κ * (A ^ (2 ^ n) - 1) + (A ^ κ - Z) := by rw [pow_add]; ring
      _ = (2 : ℤ) ^ (s + n) * (A ^ κ * u + 2 * q + 1) := by rw [hu, hw, hq]; ring
      _ = (2 : ℤ) ^ (s + n + 1) * (2 * a' * u'' + a' + u'' + q + 1) := by
            rw [ha', hu'', pow_succ]; ring

/-- СУЩЕСТВОВАНИЕ ДИСКРЕТНОГО ЛОГАРИФМА: для каждого `n` найдётся `κ < 2^n`
с `2^{s+n} ∣ A^κ − Z` (`2^s ‖ A−1`, `s ≥ 2`, `2^s ∣ Z−1`). -/
lemma rn_gap_log_exists (A Z : ℤ) (s : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    (hZ : (2 : ℤ) ^ s ∣ Z - 1) :
    ∀ n : ℕ, ∃ κ : ℕ, κ < 2 ^ n ∧ (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    simpa using dvd_neg.mpr hZ
  | succ n ih =>
    obtain ⟨κ, hκ, hd⟩ := ih
    obtain ⟨κ', hcase, hd'⟩ := rn_gap_log_lift_step A Z s n hs hA κ hd
    refine ⟨κ', ?_, hd'⟩
    rcases hcase with rfl | rfl
    · exact lt_of_lt_of_le hκ (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.le_succ n))
    · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      rw [h2]
      omega

/-- ОСТАТОК РЕШЕНИЯ ЕСТЬ РЕШЕНИЕ: если `2^{s+n} ∣ A^κ − Z`, то и
`2^{s+n} ∣ A^(κ mod 2^n) − Z` (так как `A^(2^n) ≡ 1` по модулю `2^{s+n}`). -/
lemma rn_gap_log_rest (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    (κ : ℕ) (h : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z) :
    (2 : ℤ) ^ (s + n) ∣ A ^ (κ % 2 ^ n) - Z := by
  have hpow : (2 : ℤ) ^ (s + n) ∣ A ^ (2 ^ n) - 1 :=
    (rn_gap_two_pow_sub_one_hasV2 A s n hs hA).1
  have hmod : κ = κ % 2 ^ n + 2 ^ n * (κ / 2 ^ n) := (Nat.mod_add_div κ (2 ^ n)).symm
  have hAκ : A ^ κ = A ^ (κ % 2 ^ n) * (A ^ (2 ^ n)) ^ (κ / 2 ^ n) := by
    conv_lhs => rw [hmod]
    rw [pow_add, pow_mul]
  have hq : (2 : ℤ) ^ (s + n) ∣ (A ^ (2 ^ n)) ^ (κ / 2 ^ n) - 1 := by
    have h := sub_dvd_pow_sub_pow (A ^ (2 ^ n)) 1 (κ / 2 ^ n)
    have h' : (2 : ℤ) ^ (s + n) ∣
        (A ^ (2 ^ n)) ^ (κ / 2 ^ n) - (1 : ℤ) ^ (κ / 2 ^ n) := dvd_trans hpow h
    simpa using h'
  have hdiff : (2 : ℤ) ^ (s + n) ∣ A ^ κ - A ^ (κ % 2 ^ n) := by
    have hm : (2 : ℤ) ^ (s + n) ∣
        A ^ (κ % 2 ^ n) * ((A ^ (2 ^ n)) ^ (κ / 2 ^ n) - 1) :=
      dvd_mul_of_dvd_right hq (A ^ (κ % 2 ^ n))
    have heq : A ^ (κ % 2 ^ n) * ((A ^ (2 ^ n)) ^ (κ / 2 ^ n) - 1)
        = A ^ κ - A ^ (κ % 2 ^ n) := by
      rw [mul_sub, mul_one, hAκ]
    rw [heq] at hm
    exact hm
  have hres : (2 : ℤ) ^ (s + n) ∣ (A ^ κ - Z) - (A ^ κ - A ^ (κ % 2 ^ n)) :=
    dvd_sub h hdiff
  have heq2 : (A ^ κ - Z) - (A ^ κ - A ^ (κ % 2 ^ n)) = A ^ (κ % 2 ^ n) - Z := by
    ring
  rw [heq2] at hres
  exact hres

/-- ЕДИНСТВЕННОСТЬ: решение `κ < 2^n` уравнения `A^κ ≡ Z (mod 2^{s+n})`
единственно. -/
lemma rn_gap_log_unique (A Z : ℤ) (s : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s) :
    ∀ n : ℕ, ∀ κ κ' : ℕ, κ < 2 ^ n → κ' < 2 ^ n →
      (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z → (2 : ℤ) ^ (s + n) ∣ A ^ κ' - Z → κ = κ' := by
  intro n
  induction n with
  | zero =>
    intro κ κ' hκ hκ' _ _
    omega
  | succ n ih =>
    intro κ κ' hκ hκ' hd hd'
    have hds : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z :=
      dvd_trans (pow_dvd_pow 2 (by omega : s + n ≤ s + n + 1)) hd
    have hds' : (2 : ℤ) ^ (s + n) ∣ A ^ κ' - Z :=
      dvd_trans (pow_dvd_pow 2 (by omega : s + n ≤ s + n + 1)) hd'
    have hrest := rn_gap_log_rest A Z s n hs hA κ hds
    have hrest' := rn_gap_log_rest A Z s n hs hA κ' hds'
    have hrr : κ % 2 ^ n = κ' % 2 ^ n :=
      ih (κ % 2 ^ n) (κ' % 2 ^ n) (Nat.mod_lt _ (pow_pos (by norm_num) n))
        (Nat.mod_lt _ (pow_pos (by norm_num) n)) hrest hrest'
    -- «перескок» κ' = κ ± 2^n невозможен: A^κ(A^{2^n}−1) имеет оценку s+n
    have hcontra : ¬ (κ + 2 ^ n = κ' ∨ κ' + 2 ^ n = κ) := by
      intro hc
      have hAodd : Odd A := rn_gap_odd_of_hasV2_sub_one A (by omega) hA
      have hpow2 : HasV2 (A ^ (2 ^ n) - 1) (s + n) :=
        rn_gap_two_pow_sub_one_hasV2 A s n hs hA
      have heq : (2 : ℤ) ^ (s + n + 1) = (2 : ℤ) ^ (s + (n + 1)) := by
        rw [Nat.add_assoc]
      rcases hc with hc | hc
      · have hsub0 : (2 : ℤ) ^ (s + (n + 1)) ∣ (A ^ κ' - Z) - (A ^ κ - Z) :=
          dvd_sub hd' hd
        have heqsub : (A ^ κ' - Z) - (A ^ κ - Z) = A ^ κ' - A ^ κ := by ring
        rw [heqsub] at hsub0
        have hgoal : A ^ κ' - A ^ κ = A ^ κ * (A ^ (2 ^ n) - 1) := by
          rw [← hc, pow_add]
          ring
        rw [hgoal] at hsub0
        exact (rn_gap_hasV2_mul_odd (show Odd (A ^ κ) from hAodd.pow) hpow2).2
          (heq.symm ▸ hsub0)
      · have hsub0 : (2 : ℤ) ^ (s + (n + 1)) ∣ (A ^ κ - Z) - (A ^ κ' - Z) :=
          dvd_sub hd hd'
        have heqsub : (A ^ κ - Z) - (A ^ κ' - Z) = A ^ κ - A ^ κ' := by ring
        rw [heqsub] at hsub0
        have hgoal : A ^ κ - A ^ κ' = A ^ κ' * (A ^ (2 ^ n) - 1) := by
          rw [← hc, pow_add]
          ring
        rw [hgoal] at hsub0
        exact (rn_gap_hasV2_mul_odd (show Odd (A ^ κ') from hAodd.pow) hpow2).2
          (heq.symm ▸ hsub0)
    set q : ℕ := κ / 2 ^ n with hq
    set q' : ℕ := κ' / 2 ^ n with hq'
    have hκeq : κ = κ % 2 ^ n + 2 ^ n * q := by
      rw [hq]
      exact (Nat.mod_add_div κ (2 ^ n)).symm
    have hκ'eq : κ' = κ' % 2 ^ n + 2 ^ n * q' := by
      rw [hq']
      exact (Nat.mod_add_div κ' (2 ^ n)).symm
    have hq2 : q < 2 := by
      have hle : 2 ^ n * q ≤ κ := by
        rw [hκeq]
        exact Nat.le_add_left _ _
      have hκlt : κ < 2 ^ n * 2 := by
        calc κ < 2 ^ (n + 1) := hκ
          _ = 2 ^ n * 2 := pow_succ 2 n
      exact (Nat.mul_lt_mul_left (pow_pos (by norm_num) n)).mp (lt_of_le_of_lt hle hκlt)
    have hq2' : q' < 2 := by
      have hle : 2 ^ n * q' ≤ κ' := by
        rw [hκ'eq]
        exact Nat.le_add_left _ _
      have hκ'lt : κ' < 2 ^ n * 2 := by
        calc κ' < 2 ^ (n + 1) := hκ'
          _ = 2 ^ n * 2 := pow_succ 2 n
      exact (Nat.mul_lt_mul_left (pow_pos (by norm_num) n)).mp (lt_of_le_of_lt hle hκ'lt)
    have hqle : q ≤ 1 := Nat.le_of_lt_succ hq2
    have hqle' : q' ≤ 1 := Nat.le_of_lt_succ hq2'
    have hq01 : q = 0 ∨ q = 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (le_antisymm hqle hpos)
    have hq01' : q' = 0 ∨ q' = 1 := by
      rcases Nat.eq_zero_or_pos q' with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (le_antisymm hqle' hpos)
    rcases hq01 with hq0 | hq1
    · rcases hq01' with hq'0 | hq'1
      · simp only [hq0, hq'0, mul_zero, add_zero] at hκeq hκ'eq
        rw [hκeq, hκ'eq, hrr]
      · exfalso
        apply hcontra
        left
        simp only [hq0, hq'1, mul_zero, mul_one, add_zero] at hκeq hκ'eq
        rw [hκeq, hκ'eq, hrr]
    · rcases hq01' with hq'0 | hq'1
      · exfalso
        apply hcontra
        right
        simp only [hq1, hq'0, mul_zero, mul_one, add_zero] at hκeq hκ'eq
        rw [hκeq, hκ'eq, hrr]
      · simp only [hq1, hq'1, mul_one] at hκeq hκ'eq
        rw [hκeq, hκ'eq, hrr]

/-- РЕШЁТОЧНАЯ ФОРМА L2: для каждого `n` существует ровно один `κ < 2^n`
с `A^κ ≡ Z (mod 2^{s+n})` — дискретный 2-адический логарифм `log_A Z`
с точностью `n` битов. -/
theorem rn_gap_log_mod_two_pow (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    (hZ : (2 : ℤ) ^ s ∣ Z - 1) :
    ∃ κ : ℕ, κ < 2 ^ n ∧ (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z ∧
      ∀ κ' : ℕ, κ' < 2 ^ n → (2 : ℤ) ^ (s + n) ∣ A ^ κ' - Z → κ' = κ := by
  obtain ⟨κ, hκ, hd⟩ := rn_gap_log_exists A Z s hs hA hZ n
  exact ⟨κ, hκ, hd, fun κ' hκ' hd' => rn_gap_log_unique A Z s hs hA n κ' κ hκ' hκ hd' hd⟩

/-- СОГЛАСОВАННОСТЬ (проективная система): остаток решения уровня `n+1` по
модулю `2^n` есть решение уровня `n` — дискретные логарифмы согласованы. -/
theorem rn_gap_log_compat (A Z : ℤ) (s : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    (n : ℕ) {κ κ' : ℕ} (hκ : κ < 2 ^ n)
    (hd : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z)
    (hd' : (2 : ℤ) ^ (s + (n + 1)) ∣ A ^ κ' - Z) :
    κ' % 2 ^ n = κ := by
  have hds : (2 : ℤ) ^ (s + n) ∣ A ^ κ' - Z :=
    dvd_trans (pow_dvd_pow 2 (by omega : s + n ≤ s + (n + 1))) hd'
  exact rn_gap_log_unique A Z s hs hA n (κ' % 2 ^ n) κ
    (Nat.mod_lt _ (pow_pos (by norm_num) n)) hκ (rn_gap_log_rest A Z s n hs hA κ' hds) hd

-- =====================================================================
-- 2. Изометрия L3 в решётке: v₂(A^U − Z) = s + v₂(U − κ)
-- =====================================================================

/-- Изометрия, случай `κ < U`. -/
lemma rn_gap_log_iso_gt (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    {κ U j : ℕ} (hκU : κ < U) (hj : j < n)
    (hκ : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z)
    (hU : HasV2 ((U - κ : ℕ) : ℤ) j) :
    HasV2 (A ^ U - Z) (s + j) := by
  have hpos : 1 ≤ U - κ := by
    rcases Nat.eq_zero_or_pos (U - κ) with h0 | h
    · exfalso
      have hz : ((U - κ : ℕ) : ℤ) = 0 := by rw [h0]; rfl
      rw [hz] at hU
      exact hU.2 (dvd_zero _)
    · exact h
  have hxd : HasV2 (A ^ (U - κ) - 1) (s + j) :=
    rn_gap_lte_mod_four A s hs hA (U - κ) hpos j hU
  have hAodd : Odd A := rn_gap_odd_of_hasV2_sub_one A (by omega) hA
  have hmul : HasV2 (A ^ κ * (A ^ (U - κ) - 1)) (s + j) :=
    rn_gap_hasV2_mul_odd hAodd.pow hxd
  have hdvd : (2 : ℤ) ^ (s + j + 1) ∣ A ^ κ - Z :=
    dvd_trans (pow_dvd_pow 2 (by omega : s + j + 1 ≤ s + n)) hκ
  have hsum := rn_gap_hasV2_add_of_dvd hmul hdvd
  have hgoal : A ^ κ * (A ^ (U - κ) - 1) + (A ^ κ - Z) = A ^ U - Z := by
    have hpow : A ^ κ * A ^ (U - κ) = A ^ U := by
      rw [← pow_add, show κ + (U - κ) = U by omega]
    rw [← hpow]
    ring
  rw [hgoal] at hsum
  exact hsum

/-- Изометрия, случай `U < κ`. -/
lemma rn_gap_log_iso_lt (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    {κ U j : ℕ} (hUκ : U < κ) (hj : j < n)
    (hκ : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z)
    (hU : HasV2 ((κ - U : ℕ) : ℤ) j) :
    HasV2 (A ^ U - Z) (s + j) := by
  have hpos : 1 ≤ κ - U := by
    rcases Nat.eq_zero_or_pos (κ - U) with h0 | h
    · exfalso
      have hz : ((κ - U : ℕ) : ℤ) = 0 := by rw [h0]; rfl
      rw [hz] at hU
      exact hU.2 (dvd_zero _)
    · exact h
  have hxd : HasV2 (A ^ (κ - U) - 1) (s + j) :=
    rn_gap_lte_mod_four A s hs hA (κ - U) hpos j hU
  have hAodd : Odd A := rn_gap_odd_of_hasV2_sub_one A (by omega) hA
  have hmul : HasV2 (A ^ U * (A ^ (κ - U) - 1)) (s + j) :=
    rn_gap_hasV2_mul_odd hAodd.pow hxd
  have hmul' : HasV2 (-(A ^ U * (A ^ (κ - U) - 1))) (s + j) := rn_gap_hasV2_neg hmul
  have hdvd : (2 : ℤ) ^ (s + j + 1) ∣ A ^ κ - Z :=
    dvd_trans (pow_dvd_pow 2 (by omega : s + j + 1 ≤ s + n)) hκ
  have hsum := rn_gap_hasV2_add_of_dvd hmul' hdvd
  have hgoal : -(A ^ U * (A ^ (κ - U) - 1)) + (A ^ κ - Z) = A ^ U - Z := by
    have hpow : A ^ U * A ^ (κ - U) = A ^ κ := by
      rw [← pow_add, show U + (κ - U) = κ by omega]
    rw [← hpow]
    ring
  rw [hgoal] at hsum
  exact hsum

/-- **ИЗОМЕТРИЯ (решёточная форма L3).** Для `κ` — решения точности `n` и любого
`U ≠ κ` с `2^j ‖ U − κ` (`j < n`): `2^{s+j} ‖ A^U − Z`, т.е.
`v₂(A^U − Z) = s + v₂(U − κ)`. -/
theorem rn_gap_log_iso (A Z : ℤ) (s n : ℕ) (hs : 2 ≤ s) (hA : HasV2 (A - 1) s)
    {κ U j : ℕ} (hne : κ ≠ U) (hj : j < n)
    (hκ : (2 : ℤ) ^ (s + n) ∣ A ^ κ - Z)
    (hU : HasV2 ((U : ℤ) - (κ : ℤ)) j) :
    HasV2 (A ^ U - Z) (s + j) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- κ < U: переходим к U − κ
    have hU' : HasV2 (((U - κ : ℕ) : ℤ)) j := by
      have hcast : ((U : ℤ) - (κ : ℤ)) = ((U - κ : ℕ) : ℤ) := by omega
      rw [hcast] at hU
      exact hU
    exact rn_gap_log_iso_gt A Z s n hs hA hlt hj hκ hU'
  · -- U < κ: переходим к κ − U (со знаком)
    have hU' : HasV2 (((κ - U : ℕ) : ℤ)) j := by
      have hcast : ((U : ℤ) - (κ : ℤ)) = -(((κ - U : ℕ) : ℤ)) := by omega
      rw [hcast] at hU
      simpa using rn_gap_hasV2_neg hU
    exact rn_gap_log_iso_lt A Z s n hs hA hgt hj hκ hU'

-- =====================================================================
-- 3. Числовой сертификат: κ ≡ 17 (mod 32)
-- =====================================================================

/-- Вычет `A = a^{2048} mod 2¹⁸` для корня `a ≡ 24667 (mod 2¹⁸)`
(`rn_gap_root_24667` из RN-GAP-3; 57345 = 2¹³·7 + 1). -/
def rn_gap_cert_A : ℤ := 57345

/-- Вычет `Z = 1 − (a−91)·a^{−13} mod 2¹⁸` для того же корня
(188417 = 2¹³·23 + 1). -/
def rn_gap_cert_Z : ℤ := 188417

lemma rn_gap_cert_A_form : rn_gap_cert_A = 2 ^ 13 * 7 + 1 := by decide

lemma rn_gap_cert_Z_form : rn_gap_cert_Z = 2 ^ 13 * 23 + 1 := by decide

lemma rn_gap_cert_A_hasV2 : HasV2 (rn_gap_cert_A - 1) 13 := by decide

lemma rn_gap_cert_Z_one : (2 : ℤ) ^ 13 ∣ rn_gap_cert_Z - 1 := by decide

lemma rn_gap_cert17 : (2 : ℤ) ^ 18 ∣ rn_gap_cert_A ^ 17 - rn_gap_cert_Z := by decide

/-- **СЕРТИФИКАТ κ ≡ 17 (mod 32).** Любое `κ' < 32` с `2¹⁸ ∣ A^{κ'} − Z`
обязано равняться 17 — это машинная форма сертифицированного значения
`κ ≡ 17 (mod 32)` (`v₂(1 − κ) = 4`) из RN-GAP-2: 17 — решение (`decide`),
единственность — общая теорема `rn_gap_log_unique`. -/
theorem rn_gap_cert_kappa_mod32 :
    ∀ κ' : ℕ, κ' < 32 → (2 : ℤ) ^ 18 ∣ rn_gap_cert_A ^ κ' - rn_gap_cert_Z → κ' = 17 := by
  intro κ' hκ' hdiv
  have hκ'' : κ' < 2 ^ 5 := by norm_num at hκ' ⊢; exact hκ'
  exact rn_gap_log_unique rn_gap_cert_A rn_gap_cert_Z 13 (by norm_num) rn_gap_cert_A_hasV2
    5 κ' 17 hκ'' (by norm_num) hdiv rn_gap_cert17

end Rnagell

end
