import Mathlib

-- ============================================================
-- unfolded_reverse.lean — U1: UNFOLDED-РЕВЕРС РАНГОВ (theorems.md IXb, пул F3).
--
-- МАТЕМАТИКА (rus_reptend.md N7, «unfolded_reversal.md»). Для full-reptend
-- простого P и примитивного корня g рассмотрим UNFOLDED базу b = P + g
-- (b > P, b ≡ g mod P). Остатки периода 1/P в базе b:  r_i = b^i mod P
-- совпадают с (g^i) mod P, а цифра на позиции i:
--     d_i = ⌊b·r_i/P⌋ = ⌊(P+g)·r_i/P⌋ = r_i + ⌊g·r_i/P⌋ = f(r_i),
-- где f(x) = x + ⌊g·x/P⌋ — СТРОГО ВОЗРАСТАЮЩАЯ функция (приращение на
-- шаге ≥ 1). Следовательно порядок цифр по величине совпадает с порядком
-- остатков: rank(D(b))[i] = rank(D(b'))[i]...
--
-- ТЕОРЕМА U1 (реверс). Пусть b' = P + g' — unfolded база с g' ≡ g⁻¹ (mod P)
-- (т.е. g·g' ≡ 1 (mod P)). Тогда остатки обратной базы r'_i = (g'^i) mod P
-- равны r_{P−1−i} (g'^i ≡ g^{P−1−i}, т.к. g^{P−1} ≡ 1 и g·g' ≡ 1), откуда
--     rank(D(b'))[i] = rank(D(b))[P−1−i]   (ранги-цифр = ранги-остатков).
-- Проверено численно 862/862 (full), 1946/1946 (все орбиты n-th).
--
-- ФОРМАЛИЗАЦИЯ (самодостаточна: import Mathlib; namespace UnfoldedReverse,
-- префикс ur_). Всё на ℕ, ранги — кардиналы фильтров Finset.range (P−1)
-- (период T = P−1 цифр). Доказано (БЕЗ sorry):
--   * ur_f_step / ur_f_strict / ur_f_le / ur_f_lt_iff_lt — монотонность f;
--   * ur_d_lt_iff, ur_rank_eq_rrank — ранг цифры = ранг остатка (одна база);
--   * ur_rest_rev — обратные остатки r'_i = r_{P−1−i} (алгебра в ZMod P);
--   * ur_rrank_rev — реверс рангов на уровне остатков (переиндексации сумм);
--   * ur_main — ФИНАЛ: ur_rank p g' i = ur_rank p g (P−1−i).
-- Гипотезы (минимальные, на ℕ-уровне): hp1 : 1 < P; hT : g^(P−1) % P = 1
-- (Ферма для примитивного g); hgg : (g·g') % P = 1 (g' = g⁻¹ mod P).
-- Примитивность (различность остатков/цифр, «перестановочность») здесь НЕ
-- нужна — равенство рангов верно для любых g,g' с этими сравнениями.
-- ============================================================

namespace UnfoldedReverse

-- ============================================================
-- 1. ОПРЕДЕЛЕНИЯ: остаток, цифра (unfolded), ранги
-- ============================================================

/-- Остаток периода в unfolded базе b = P+g: r_i = (g^i) % P (b ≡ g mod P,
поэтому b^i ≡ g^i). Период T = P−1: индексы i = 0..P−2. -/
def ur_r (p g : ℕ) (i : ℕ) : ℕ := (g ^ i) % p

/-- Функция цифры: d(r) = r + ⌊g·r/p⌋ (для остатка r). -/
def ur_f (p g : ℕ) (r : ℕ) : ℕ := r + (g * r) / p

/-- Цифра периода в базе b = p+g на позиции i: d_i = f(r_i). -/
def ur_d (p g : ℕ) (i : ℕ) : ℕ := ur_f p g (ur_r p g i)

/-- РАНГ цифры: позиция цифры d_i среди отсортированных по величине цифр
периода (число цифр периода, меньших d_i; индексы j = 0..P−2). -/
def ur_rank (p g : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (p - 1)).filter (fun j => ur_d p g j < ur_d p g i)).card

/-- То же на уровне остатков (для доказательства U1): ранг остатка r_i. -/
def ur_rrank (p g : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (p - 1)).filter (fun j => ur_r p g j < ur_r p g i)).card

-- ============================================================
-- 2. МОНОТОННОСТЬ f(r) = r + ⌊g·r/p⌋
-- ============================================================

/-- Шаг: f(r) < f(r+1) (приращение ≥ 1: ⌊g(r+1)/p⌋ ≥ ⌊gr/p⌋). -/
theorem ur_f_step (p g r : ℕ) : ur_f p g r < ur_f p g (r + 1) := by
  unfold ur_f
  set q1 : ℕ := (g * r) / p with hq1
  set q2 : ℕ := (g * (r + 1)) / p with hq2
  have hq : q1 ≤ q2 := by
    rw [hq1, hq2]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left g (Nat.le_succ r))
  omega

/-- Строгая монотонность: r1 < r2 ⟹ f(r1) < f(r2). -/
theorem ur_f_strict (p g r1 r2 : ℕ) (h : r1 < r2) : ur_f p g r1 < ur_f p g r2 := by
  revert h
  induction r2 with
  | zero =>
      intro h
      omega
  | succ r2 ih =>
      intro h
      have hle : r1 ≤ r2 := Nat.le_of_lt_succ h
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact lt_trans (ih hlt) (ur_f_step p g r2)
      · simpa [heq] using ur_f_step p g r2

/-- Слабая монотонность: r1 ≤ r2 ⟹ f(r1) ≤ f(r2). -/
theorem ur_f_le (p g r1 r2 : ℕ) (h : r1 ≤ r2) : ur_f p g r1 ≤ ur_f p g r2 := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (ur_f_strict p g r1 r2 hlt)
  · simp [heq]

/-- Ключевая эквивалентность: f(r1) < f(r2) ⟺ r1 < r2
(f строго монотонна ⟹ порядок цифр = порядок остатков). -/
theorem ur_f_lt_iff_lt (p g r1 r2 : ℕ) : ur_f p g r1 < ur_f p g r2 ↔ r1 < r2 := by
  constructor
  · intro h
    by_contra hn
    have hle : r2 ≤ r1 := by omega
    have h2 : ur_f p g r2 ≤ ur_f p g r1 := ur_f_le p g r2 r1 hle
    exact (not_lt_of_ge h2) h
  · intro h
    exact ur_f_strict p g r1 r2 h

/-- Для цифр: d_j < d_i ⟺ r_j < r_i (цифра монотонна по остатку). -/
theorem ur_d_lt_iff (p g j i : ℕ) : ur_d p g j < ur_d p g i ↔ ur_r p g j < ur_r p g i := by
  unfold ur_d
  exact ur_f_lt_iff_lt p g (ur_r p g j) (ur_r p g i)

/-- Ранг цифры = ранг остатка (для одной базы; из ur_d_lt_iff). -/
theorem ur_rank_eq_rrank (p g i : ℕ) : ur_rank p g i = ur_rrank p g i := by
  unfold ur_rank ur_rrank
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  exact ur_d_lt_iff p g j i

-- ============================================================
-- 3. МЕХАНИКА ПЕРЕИНДЕКСАЦИИ СУММ (кардинал фильтра = сумма индикаторов;
--    биекции на Finset.range T: сдвиг-по-модулю и отражение)
-- ============================================================

/-- Кардинал фильтра как сумма индикаторов. -/
lemma ur_card_filter_sum (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (s.filter q).card = ∑ a ∈ s, (if q a then 1 else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Каст остатка в ZMod: ((a % n : ℕ) : ZMod n) = (a : ZMod n). -/
lemma ur_zmod_mod_natCast (n a : ℕ) : ((a % n : ℕ) : ZMod n) = (a : ZMod n) := by
  exact (ZMod.natCast_eq_natCast_iff (a % n) a n).mpr (Nat.mod_modEq a n)

/-- Инъективность сдвига с wrap-ом: (i+s) mod T = (j+s) mod T, i,j < T ⟹ i = j. -/
lemma ur_add_mod_inj (T s : ℕ) {i j : ℕ} (hi : i < T) (hj : j < T)
    (h : (i + s) % T = (j + s) % T) : i = j := by
  have hcast : ((i + s) % T : ZMod T) = ((j + s) % T : ZMod T) :=
    congrArg (fun x : ℕ => (x : ZMod T)) h
  have h1 : ((i + s) : ZMod T) = ((j + s) : ZMod T) := by
    simpa [ur_zmod_mod_natCast] using hcast
  have h1' : (i : ZMod T) + (s : ZMod T) = (j : ZMod T) + (s : ZMod T) := by
    simpa [Nat.cast_add] using h1
  have h2 : (i : ZMod T) = (j : ZMod T) := add_right_cancel h1'
  have hmod : i ≡ j [MOD T] := (ZMod.natCast_eq_natCast_iff i j T).mp h2
  exact Nat.ModEq.eq_of_lt_of_lt hmod hi hj

/-- Циклическая переиндексация: i ↦ (i+s) mod T — биекция range T.
[паттерн: x_alt_numerator.lean xn_cyclic_reindex, rc=0] -/
lemma ur_sum_cyclic (T s : ℕ) (G : ℕ → ℕ) (hTpos : 0 < T) :
    (∑ i ∈ Finset.range T, G ((i + s) % T)) = ∑ j ∈ Finset.range T, G j := by
  classical
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => G ((i + s) % T)) (g := G)
    (fun i hi => (i + s) % T)
    (by
      intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt (i + s) hTpos))
    (by
      intro i hi j hj h
      exact ur_add_mod_inj T s (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
    (by
      intro j hj
      let S : Finset ℕ := (Finset.range T).image (fun a : ℕ => (a + s) % T)
      have hSsub : S ⊆ Finset.range T := by
        intro y hy
        rw [Finset.mem_image] at hy
        rcases hy with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt (a + s) hTpos)
      have hInj : Set.InjOn (fun a : ℕ => (a + s) % T) (Finset.range T : Set ℕ) := by
        intro a ha b hb h
        exact ur_add_mod_inj T s (Finset.mem_range.mp (by simpa using ha))
          (Finset.mem_range.mp (by simpa using hb)) h
      have hcardS : S.card = T := by
        unfold S
        exact (Finset.card_image_of_injOn hInj).trans (Finset.card_range T)
      have hEq : S = Finset.range T := by
        exact Finset.eq_of_subset_of_card_le hSsub (by rw [Finset.card_range, hcardS])
      have hjS : j ∈ S := by simpa [hEq] using hj
      rw [Finset.mem_image] at hjS
      rcases hjS with ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩)
    (by
      intro i hi
      rfl)

/-- Отражение: i ↦ T−1−i — биекция range T (Σ G(T−i) = Σ G(m+1);
T−i = (T−1−i)+1, индексы T−i пробегают 1..T = (0..T−1)+1). -/
lemma ur_sum_T_sub (T : ℕ) (G : ℕ → ℕ) :
    (∑ i ∈ Finset.range T, G (T - i)) = ∑ m ∈ Finset.range T, G (m + 1) := by
  classical
  have hpred : ∀ {i : ℕ}, i < T → T - 1 - i < T := by
    intro i hi
    have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le i) hi
    have hadd : T - 1 + 1 = T := Nat.sub_add_cancel hTpos
    have hB : T - 1 < T := by
      apply lt_of_le_of_ne
      · exact Nat.sub_le T 1
      · intro heq
        have hh := congrArg (fun z : ℕ => z + 1) heq
        rw [hadd] at hh
        omega
    exact lt_of_le_of_lt (Nat.sub_le (T - 1) i) hB
  have hf : ∀ {i : ℕ}, i < T → (T - 1 - i) + 1 = T - i := by
    intro i hi
    have hi1 : i ≤ T - 1 := Nat.le_sub_one_of_lt hi
    have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le i) hi
    have hadd : T - 1 + 1 = T := Nat.sub_add_cancel hTpos
    have h1 : (T - 1 + 1) - i = (T - 1 - i) + 1 := Nat.sub_add_comm hi1
    calc
      (T - 1 - i) + 1 = (T - 1 + 1) - i := h1.symm
      _ = T - i := by rw [hadd]
  exact Finset.sum_bij (s := Finset.range T) (t := Finset.range T)
    (f := fun i : ℕ => G (T - i)) (g := fun m : ℕ => G (m + 1))
    (fun i hi => T - 1 - i)
    (by
      intro i hi
      rw [Finset.mem_range]
      exact hpred (Finset.mem_range.mp hi))
    (by
      intro i hi j hj h
      have hi1 : i ≤ T - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      have hj1 : j ≤ T - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
      have hc := congrArg (fun z : ℕ => T - 1 - z) h
      rw [Nat.sub_sub_self hi1, Nat.sub_sub_self hj1] at hc
      exact hc)
    (by
      intro m hm
      refine ⟨T - 1 - m, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact hpred (Finset.mem_range.mp hm)
      · exact Nat.sub_sub_self (Nat.le_sub_one_of_lt (Finset.mem_range.mp hm)))
    (by
      intro i hi
      congr 1
      exact (hf (Finset.mem_range.mp hi)).symm)

-- ============================================================
-- 4. ПЕРИОДИЧНОСТЬ ОСТАТКА: r_{P−1} = r_0 (=1), сдвиг индексов на 1
-- ============================================================

/-- r_{P−1} = r_0 = 1 (из g^(P−1) ≡ 1 mod P). -/
theorem ur_r_T_eq_r_0 (p g : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1) :
    ur_r p g (p - 1) = ur_r p g 0 := by
  unfold ur_r
  rw [hT]
  simp [Nat.mod_eq_of_lt hp1]

/-- Сдвиг-лемма: Σ [r_{k+1} < x] = Σ [r_k < x] (k < P−1): значения
{r_{k+1}} и {r_k} — одно мультимножество, т.к. r_{P−1} = r_0. -/
lemma ur_ind_shift (p g x : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1) :
    (∑ k ∈ Finset.range (p - 1), (if ur_r p g (k + 1) < x then 1 else 0))
      = ∑ k ∈ Finset.range (p - 1), (if ur_r p g k < x then 1 else 0) := by
  classical
  let G : ℕ → ℕ := fun k => if ur_r p g k < x then 1 else 0
  have hval : ∀ k : ℕ, k < p - 1 → ur_r p g (k + 1) = ur_r p g ((k + 1) % (p - 1)) := by
    intro k hk
    by_cases hkT : k + 1 = p - 1
    · rw [hkT]
      have hm : (p - 1) % (p - 1) = 0 := Nat.mod_self (p - 1)
      rw [hm]
      exact ur_r_T_eq_r_0 p g hp1 hT
    · have hle2 : k + 1 ≤ p - 1 := Nat.succ_le_of_lt hk
      have hlt : k + 1 < p - 1 := lt_of_le_of_ne hle2 hkT
      rw [Nat.mod_eq_of_lt hlt]
  calc
    (∑ k ∈ Finset.range (p - 1), (if ur_r p g (k + 1) < x then 1 else 0))
        = ∑ k ∈ Finset.range (p - 1), G ((k + 1) % (p - 1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rw [hval k (Finset.mem_range.mp hk)]
    _ = ∑ j ∈ Finset.range (p - 1), G j := by
            exact ur_sum_cyclic (p - 1) 1 G (Nat.sub_pos_of_lt hp1)
    _ = ∑ k ∈ Finset.range (p - 1), (if ur_r p g k < x then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rfl

-- ============================================================
-- 5. ОБРАТНЫЕ ОСТАТКИ: r'_i = r_{P−1−i} для g' ≡ g⁻¹ (mod P)
-- ============================================================

/-- Алгебра реверса в ZMod P: из g·g' ≡ 1 и g^(P−1) ≡ 1 следует
(g' : ZMod P)^i = (g : ZMod P)^(P−1−i) при i ≤ P−1. Без обращения
элементов: из (b·a)^i = 1 = a^(T−i)·a^i получаем b^i = a^(T−i). -/
theorem ur_rest_rev (p g g' i : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hi : i ≤ p - 1) :
    ur_r p g' i = ur_r p g (p - 1 - i) := by
  have hggZ' : ((g * g' : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff' (g * g') 1 p).mpr (by
      rw [hgg]
      exact (Nat.mod_eq_of_lt hp1).symm)
  have hggZ : ((g * g' : ℕ) : ZMod p) = (1 : ZMod p) := by
    simpa using hggZ'
  have hprod : (g : ZMod p) * (g' : ZMod p) = 1 := by
    simpa [Nat.cast_mul] using hggZ
  have hba : (g' : ZMod p) * (g : ZMod p) = 1 := by
    rw [mul_comm]
    exact hprod
  have hTZ' : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff' (g ^ (p - 1)) 1 p).mpr (by
      rw [hT]
      exact (Nat.mod_eq_of_lt hp1).symm)
  have hTZ : ((g ^ (p - 1) : ℕ) : ZMod p) = (1 : ZMod p) := by
    simpa using hTZ'
  have hpowT : (g : ZMod p) ^ (p - 1) = 1 := by
    simpa [Nat.cast_pow] using hTZ
  have hci : (g' : ZMod p) ^ i = (g : ZMod p) ^ (p - 1 - i) := by
    let a : ZMod p := (g : ZMod p)
    let b : ZMod p := (g' : ZMod p)
    let T : ℕ := p - 1
    have hba' : b * a = 1 := by simpa [a, b] using hba
    have hpowT' : a ^ T = 1 := by simpa [a, T] using hpowT
    have hTi : i ≤ T := hi
    have hX : a ^ (T - i) * a ^ i = 1 := by
      calc
        a ^ (T - i) * a ^ i = a ^ ((T - i) + i) := by rw [← pow_add]
        _ = a ^ T := by rw [Nat.sub_add_cancel hTi]
        _ = 1 := hpowT'
    have hstep1 : b ^ i * (a ^ (T - i) * a ^ i) = b ^ i := by
      rw [hX, mul_one]
    have hstep2 : b ^ i * (a ^ (T - i) * a ^ i) = a ^ (T - i) := by
      calc
        b ^ i * (a ^ (T - i) * a ^ i) = (b ^ i * a ^ i) * a ^ (T - i) := by ac_rfl
        _ = (b * a) ^ i * a ^ (T - i) := by rw [← mul_pow]
        _ = 1 ^ i * a ^ (T - i) := by rw [hba']
        _ = a ^ (T - i) := by simp
    calc
      b ^ i = b ^ i * (a ^ (T - i) * a ^ i) := hstep1.symm
      _ = a ^ (T - i) := hstep2
  have hc : ((g' ^ i : ℕ) : ZMod p) = ((g ^ (p - 1 - i) : ℕ) : ZMod p) := by
    simpa [Nat.cast_pow] using hci
  have hval : (g' ^ i) % p = (g ^ (p - 1 - i)) % p := by
    exact (ZMod.natCast_eq_natCast_iff' (g' ^ i) (g ^ (p - 1 - i)) p).mp hc
  unfold ur_r
  exact hval

-- ============================================================
-- 6. РЕВЕРС РАНГОВ ОСТАТКОВ
-- ============================================================

/-- Ранг-реверс на уровне остатков: для k < P−1
#{j<P−1 : r'_j < r'_k} = #{j<P−1 : r_j < r_{P−1−k}}.
Цепочка: значения r'_j = r_{P−1−j} (ur_rest_rev); переиндексация
j ↦ (P−2)−j сводит к Σ[r_{m+1} < x]; ur_ind_shift возвращает Σ[r_m < x]. -/
theorem ur_rrank_rev (p g g' k : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hk : k < p - 1) :
    ur_rrank p g' k = ur_rrank p g (p - 1 - k) := by
  classical
  calc
    ur_rrank p g' k
        = ∑ j ∈ Finset.range (p - 1), (if ur_r p g' j < ur_r p g' k then 1 else 0) := by
            unfold ur_rrank
            exact ur_card_filter_sum (Finset.range (p - 1)) (fun j => ur_r p g' j < ur_r p g' k)
    _ = ∑ j ∈ Finset.range (p - 1),
            (if ur_r p g (p - 1 - j) < ur_r p g (p - 1 - k) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j ≤ p - 1 := le_of_lt (Finset.mem_range.mp hj)
            have hkk : k ≤ p - 1 := le_of_lt hk
            have h1 := ur_rest_rev p g g' j hp1 hT hgg hjk
            have h2 := ur_rest_rev p g g' k hp1 hT hgg hkk
            rw [h1, h2]
    _ = ∑ m ∈ Finset.range (p - 1),
            (if ur_r p g (m + 1) < ur_r p g (p - 1 - k) then 1 else 0) := by
            exact ur_sum_T_sub (p - 1)
              (fun u : ℕ => if ur_r p g u < ur_r p g (p - 1 - k) then 1 else 0)
    _ = ∑ m ∈ Finset.range (p - 1),
            (if ur_r p g m < ur_r p g (p - 1 - k) then 1 else 0) := by
            exact ur_ind_shift p g (ur_r p g (p - 1 - k)) hp1 hT
    _ = ur_rrank p g (p - 1 - k) := by
            unfold ur_rrank
            exact (ur_card_filter_sum (Finset.range (p - 1))
              (fun j => ur_r p g j < ur_r p g (p - 1 - k))).symm

-- ============================================================
-- 7. ФИНАЛ U1: rank(D(b'))[i] = rank(D(b))[P−1−i]
-- ============================================================

/-- ТЕОРЕМА U1 (unfolded-реверс рангов, theorems.md IXb): для unfolded баз
b = P+g и b' = P+g' с g' ≡ g⁻¹ (mod P) ранг цифры периода на позиции i в
базе b' равен рангу цифры на позиции P−1−i в базе b:
    ur_rank p g' i = ur_rank p g (p - 1 - i).
Гипотезы: 1 < P; g^(P−1) ≡ 1 (mod P) (примитивный g / Ферма);
(g·g') ≡ 1 (mod P). Для full-reptend P и примитивного g цифры периода
различны и ur_rank — перестановка 0..P−2. -/
theorem ur_main (p g g' i : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hi : i < p - 1) :
    ur_rank p g' i = ur_rank p g (p - 1 - i) := by
  calc
    ur_rank p g' i = ur_rrank p g' i := ur_rank_eq_rrank p g' i
    _ = ur_rrank p g (p - 1 - i) := ur_rrank_rev p g g' i hp1 hT hgg hi
    _ = ur_rank p g (p - 1 - i) := (ur_rank_eq_rrank p g (p - 1 - i)).symm

-- ============================================================
-- 8. МОСТЫ К ПЕРИОДУ В БАЗЕ b = P+g (длинное деление)
-- ============================================================

/-- Цифра длинного деления в базе p+g: ⌊(p+g)·r/p⌋ = r + ⌊g·r/p⌋ = f(r). -/
theorem ur_digit_floor (p g r : ℕ) (hp : 0 < p) : ((p + g) * r) / p = ur_f p g r := by
  unfold ur_f
  set q : ℕ := (g * r) / p with hqdef
  have hs : (g * r) % p < p := Nat.mod_lt (g * r) hp
  have hq : q * p + (g * r) % p = g * r := by
    rw [hqdef]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (g * r) p
  have hdec : (p + g) * r = (r + q) * p + (g * r) % p := by
    calc
      (p + g) * r = p * r + g * r := by rw [add_mul]
      _ = p * r + (q * p + (g * r) % p) := by rw [hq]
      _ = (r + q) * p + (g * r) % p := by
        rw [add_mul]
        nlinarith
  have hm : ((p + g) * r) / p = r + q := by
    let s : ℕ := (g * r) % p
    have hs2 : s < p := by simpa [s] using hs
    have hdec2 : (p + g) * r = (r + q) * p + s := by simpa [s] using hdec
    apply Nat.div_eq_of_lt_le
    · nlinarith [hdec2]
    · nlinarith [hdec2, hs2]
  exact hm

/-- Остатки базы b = p+g совпадают с остатками g: ((p+g)^i) % p = (g^i) % p
(так как p+g ≡ g mod p). -/
theorem ur_rest_base (p g i : ℕ) : ((p + g) ^ i) % p = ur_r p g i := by
  unfold ur_r
  have hbase : p + g ≡ g [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod]
    simp
  exact Nat.ModEq.pow i hbase

end UnfoldedReverse

namespace UnfoldedReverse

-- ============================================================
-- 9. U2 (theorems.md IXb, «n-th версия»): РЕВЕРС ДЛЯ ЧИСЛИТЕЛЯ n (ОРБИТЫ)
--
-- Период n/P в unfolded базе b = p+g: остатки s_i(n) = (n·g^i) % p (n·b^i ≡ n·g^i),
-- цифры d_i(n) = f(s_i(n)) (f — ur_f). Для обратной базы b' = p+g', g' ≡ g⁻¹:
--     s'_i(n) = (n·(g')^i) % p = s_{P−1−i}(n)   — для ЛЮБОГО n (лемма (а)),
-- т.к. (g')^i ≡ g^{P−1−i} (ur_rest_rev) и умножение на n согласовано mod p.
-- Тогда монотонность f (ur_f_lt_iff_lt) даёт реверс РАНГОВ для любого числителя
-- n — теорема ur_main_n (лемма (б); механика как U1/ur_main, фильтр ранга — по
-- позициям полного окна 0..P−2, для орбит периода L = (P−1)/кратность значения
-- повторяются, реверс не меняется). Множества остатков (орбиты) в b и b'
-- совпадают (лемма (в)): ⟨g'⟩ = ⟨g⟩ (g' = g^{P−2}), обход в b' обратный.
-- Проверено численно: (a)/(b)/(orb) для произвольных n (P=5..37, g,g',n).
-- ============================================================

/-- Остаток периода числителя n (дроби n/P) в unfolded базе b = p+g на позиции i:
s_i(n) = (n·g^i) % p. Для n = 1 совпадает с ur_r p g i. -/
def ur_rn (p g n : ℕ) (i : ℕ) : ℕ := (n * g ^ i) % p

/-- Цифра периода n/P в базе p+g на позиции i: d_i(n) = f(s_i(n)). -/
def ur_dn (p g n : ℕ) (i : ℕ) : ℕ := ur_f p g (ur_rn p g n i)

/-- Ранг цифры периода n/P: число цифр окна 0..P−2 (полный период базы), меньших
d_i(n). Для n-орбиты периода L значения повторяются (P−1)/L раз — ранг-реверс от
этого не зависит. -/
def ur_rankn (p g n : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (p - 1)).filter (fun j => ur_dn p g n j < ur_dn p g n i)).card

/-- То же на уровне остатков (для доказательства U2). -/
def ur_rrankn (p g n : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (p - 1)).filter (fun j => ur_rn p g n j < ur_rn p g n i)).card

/-- n-периодичность: s_{P−1}(n) = s_0(n) = n % p (из g^{P−1} ≡ 1). -/
theorem ur_rn_T_eq_rn_0 (p g n : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1) :
    ur_rn p g n (p - 1) = ur_rn p g n 0 := by
  unfold ur_rn
  have hTZ : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff' (g ^ (p - 1)) 1 p).mpr (by
      rw [hT]
      exact (Nat.mod_eq_of_lt hp1).symm)
  have hcast : ((n * g ^ (p - 1) : ℕ) : ZMod p) = (n : ZMod p) := by
    rw [Nat.cast_mul, hTZ]
    simp
  have hmod : (n * g ^ (p - 1)) % p = n % p := by
    exact (ZMod.natCast_eq_natCast_iff' (n * g ^ (p - 1)) n p).mp hcast
  rw [hmod]
  simp

-- ============================================================
-- 10. U2 (а): РЕВЕРС ОСТАТКОВ ДЛЯ ЧИСЛИТЕЛЯ n
-- ============================================================

/-- (а) Реверс остатков числителя n: s'_i(n) = s_{P−1−i}(n) для ЛЮБОГО n при
i ≤ P−1 (получается из ur_rest_rev умножением сравнения (g')^i ≡ g^{P−1−i} на n). -/
theorem ur_rn_rest_rev (p g g' n i : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hi : i ≤ p - 1) :
    ur_rn p g' n i = ur_rn p g n (p - 1 - i) := by
  have hbase : ur_r p g' i = ur_r p g (p - 1 - i) := ur_rest_rev p g g' i hp1 hT hgg hi
  unfold ur_r at hbase
  unfold ur_rn
  have hc : ((n * g' ^ i : ℕ) : ZMod p) = ((n * g ^ (p - 1 - i) : ℕ) : ZMod p) := by
    have h1 : ((g' ^ i : ℕ) : ZMod p) = ((g ^ (p - 1 - i) : ℕ) : ZMod p) := by
      exact (ZMod.natCast_eq_natCast_iff' (g' ^ i) (g ^ (p - 1 - i)) p).mpr hbase
    rw [Nat.cast_mul, Nat.cast_mul, h1]
  exact (ZMod.natCast_eq_natCast_iff' (n * g' ^ i) (n * g ^ (p - 1 - i)) p).mp hc

-- ============================================================
-- 11. РАНГ ЦИФРЫ = РАНГ ОСТАТКА ДЛЯ ЧИСЛИТЕЛЯ n
-- ============================================================

/-- Для цифр n-периода: d_j(n) < d_i(n) ⟺ s_j(n) < s_i(n) (та же ur_f). -/
theorem ur_dn_lt_iff (p g n j i : ℕ) :
    ur_dn p g n j < ur_dn p g n i ↔ ur_rn p g n j < ur_rn p g n i := by
  unfold ur_dn
  exact ur_f_lt_iff_lt p g (ur_rn p g n j) (ur_rn p g n i)

/-- Ранг цифры n-периода = ранг остатка (одна база). -/
theorem ur_rankn_eq_rrankn (p g n i : ℕ) : ur_rankn p g n i = ur_rrankn p g n i := by
  unfold ur_rankn ur_rrankn
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  exact ur_dn_lt_iff p g n j i

-- ============================================================
-- 12. СДВИГ ИНДЕКСОВ ДЛЯ ЧИСЛИТЕЛЯ n (n-версия ur_ind_shift)
-- ============================================================

/-- Сдвиг-лемма: Σ [s_{k+1}(n) < x] = Σ [s_k(n) < x] (k < P−1): значения
{s_{k+1}(n)} и {s_k(n)} — одно мультимножество, т.к. s_{P−1}(n) = s_0(n). -/
lemma ur_ind_shift_n (p g n x : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1) :
    (∑ k ∈ Finset.range (p - 1), (if ur_rn p g n (k + 1) < x then 1 else 0))
      = ∑ k ∈ Finset.range (p - 1), (if ur_rn p g n k < x then 1 else 0) := by
  classical
  let G : ℕ → ℕ := fun k => if ur_rn p g n k < x then 1 else 0
  have hval : ∀ k : ℕ, k < p - 1 → ur_rn p g n (k + 1) = ur_rn p g n ((k + 1) % (p - 1)) := by
    intro k hk
    by_cases hkT : k + 1 = p - 1
    · rw [hkT]
      have hm : (p - 1) % (p - 1) = 0 := Nat.mod_self (p - 1)
      rw [hm]
      exact ur_rn_T_eq_rn_0 p g n hp1 hT
    · have hle2 : k + 1 ≤ p - 1 := Nat.succ_le_of_lt hk
      have hlt : k + 1 < p - 1 := lt_of_le_of_ne hle2 hkT
      rw [Nat.mod_eq_of_lt hlt]
  calc
    (∑ k ∈ Finset.range (p - 1), (if ur_rn p g n (k + 1) < x then 1 else 0))
        = ∑ k ∈ Finset.range (p - 1), G ((k + 1) % (p - 1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rw [hval k (Finset.mem_range.mp hk)]
    _ = ∑ j ∈ Finset.range (p - 1), G j := by
            exact ur_sum_cyclic (p - 1) 1 G (Nat.sub_pos_of_lt hp1)
    _ = ∑ k ∈ Finset.range (p - 1), (if ur_rn p g n k < x then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rfl

-- ============================================================
-- 13. РЕВЕРС РАНГОВ ОСТАТКОВ ДЛЯ ЧИСЛИТЕЛЯ n (n-версия ur_rrank_rev)
-- ============================================================

/-- Ранг-реверс на уровне остатков для числителя n: для k < P−1
#{j<P−1 : s'_j(n) < s'_k(n)} = #{j<P−1 : s_j(n) < s_{P−1−k}(n)}. -/
theorem ur_rrankn_rev (p g g' n k : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hk : k < p - 1) :
    ur_rrankn p g' n k = ur_rrankn p g n (p - 1 - k) := by
  classical
  calc
    ur_rrankn p g' n k
        = ∑ j ∈ Finset.range (p - 1), (if ur_rn p g' n j < ur_rn p g' n k then 1 else 0) := by
            unfold ur_rrankn
            exact ur_card_filter_sum (Finset.range (p - 1)) (fun j => ur_rn p g' n j < ur_rn p g' n k)
    _ = ∑ j ∈ Finset.range (p - 1),
            (if ur_rn p g n (p - 1 - j) < ur_rn p g n (p - 1 - k) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j ≤ p - 1 := le_of_lt (Finset.mem_range.mp hj)
            have hkk : k ≤ p - 1 := le_of_lt hk
            have h1 := ur_rn_rest_rev p g g' n j hp1 hT hgg hjk
            have h2 := ur_rn_rest_rev p g g' n k hp1 hT hgg hkk
            rw [h1, h2]
    _ = ∑ m ∈ Finset.range (p - 1),
            (if ur_rn p g n (m + 1) < ur_rn p g n (p - 1 - k) then 1 else 0) := by
            exact ur_sum_T_sub (p - 1)
              (fun u : ℕ => if ur_rn p g n u < ur_rn p g n (p - 1 - k) then 1 else 0)
    _ = ∑ m ∈ Finset.range (p - 1),
            (if ur_rn p g n m < ur_rn p g n (p - 1 - k) then 1 else 0) := by
            exact ur_ind_shift_n p g n (ur_rn p g n (p - 1 - k)) hp1 hT
    _ = ur_rrankn p g n (p - 1 - k) := by
            unfold ur_rrankn
            exact (ur_card_filter_sum (Finset.range (p - 1))
              (fun j => ur_rn p g n j < ur_rn p g n (p - 1 - k))).symm

-- ============================================================
-- 14. ФИНАЛ U2 (б): РЕВЕРС РАНГОВ ДЛЯ ЧИСЛИТЕЛЯ n
-- ============================================================

/-- ТЕОРЕМА U2 (б) (n-th версия, theorems.md IXb): для числителя n (период n/P)
ранг цифры на позиции i в обратной базе b' = p+g' равен рангу цифры на позиции
P−1−i в базе b = p+g:  ur_rankn p g' n i = ur_rankn p g n (p - 1 - i).
Механика — та же, что U1 (ur_main): монотонность f + реверс остатков с n; верна
для ЛЮБОГО n (для n-орбиты s_i(n) пробегают орбиту числителя n и повторяются
(P−1)/L раз в окне ранжирования — реверс от повторов не зависит). -/
theorem ur_main_n (p g g' n i : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) (hi : i < p - 1) :
    ur_rankn p g' n i = ur_rankn p g n (p - 1 - i) := by
  calc
    ur_rankn p g' n i = ur_rrankn p g' n i := ur_rankn_eq_rrankn p g' n i
    _ = ur_rrankn p g n (p - 1 - i) := ur_rrankn_rev p g g' n i hp1 hT hgg hi
    _ = ur_rankn p g n (p - 1 - i) := (ur_rankn_eq_rrankn p g n (p - 1 - i)).symm

-- ============================================================
-- 15. МОСТ К ДЛИННОМУ ДЕЛЕНИЮ ДЛЯ ЧИСЛИТЕЛЯ n
-- ============================================================

/-- Цифра длинного деления n/P в базе p+g на позиции i: ⌊(p+g)·s_i(n)/p⌋ =
f(s_i(n)) = d_i(n) (совпадает с os_d p (p+g) n i из orbit_shift.lean). -/
theorem ur_digit_floor_n (p g n i : ℕ) (hp : 0 < p) :
    ((p + g) * ur_rn p g n i) / p = ur_dn p g n i := by
  unfold ur_dn
  exact ur_digit_floor p g (ur_rn p g n i) hp

-- ============================================================
-- 16. U2 (в): REM-ОРБИТЫ В b И b' СОВПАДАЮТ
-- ============================================================

/-- Множество остатков n-периода в базе p+g по позициям полного окна 0..P−2:
{s_i(n) | i < P−1} — орбита числителя n (каждый элемент повторён (P−1)/L раз,
поэтому множество = сама орбита). -/
def ur_orb (p g n : ℕ) : Finset ℕ :=
  (Finset.range (p - 1)).image (fun i : ℕ => ur_rn p g n i)

/-- U2 (в): rem-орбиты b' и b совпадают: ur_orb p g' n = ur_orb p g n для любого n.
⟨g'⟩ = ⟨g⟩ (g' ≡ g⁻¹ = g^{P−2} ∈ ⟨g⟩ и обратно), обход в b' обратный:
s'_i(n) = s_{P−1−i}(n) (ur_rn_rest_rev), s_{P−1}(n) = s_0(n) (ur_rn_T_eq_rn_0)
⟹ образ отражения покрывает все s_j(n). -/
theorem ur_orb_rev_eq (p g g' n : ℕ) (hp1 : 1 < p) (hT : (g ^ (p - 1)) % p = 1)
    (hgg : (g * g') % p = 1) : ur_orb p g' n = ur_orb p g n := by
  classical
  unfold ur_orb
  apply Finset.ext
  intro y
  constructor
  · intro hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · subst i
      have hrev0 : ur_rn p g' n 0 = ur_rn p g n (p - 1) := by
        simpa using ur_rn_rest_rev p g g' n 0 hp1 hT hgg (Nat.zero_le (p - 1))
      rw [hrev0]
      have hper : ur_rn p g n (p - 1) = ur_rn p g n 0 := ur_rn_T_eq_rn_0 p g n hp1 hT
      rw [hper]
      rw [Finset.mem_image]
      refine ⟨0, ?_, rfl⟩
      rw [Finset.mem_range]
      omega
    · have hiT : i < p - 1 := Finset.mem_range.mp hi
      have hrev : ur_rn p g' n i = ur_rn p g n (p - 1 - i) :=
        ur_rn_rest_rev p g g' n i hp1 hT hgg (le_of_lt hiT)
      rw [hrev]
      rw [Finset.mem_image]
      refine ⟨p - 1 - i, ?_, rfl⟩
      rw [Finset.mem_range]
      omega
  · intro hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst j
      have hrev0 : ur_rn p g' n 0 = ur_rn p g n (p - 1) := by
        simpa using ur_rn_rest_rev p g g' n 0 hp1 hT hgg (Nat.zero_le (p - 1))
      have hper : ur_rn p g n (p - 1) = ur_rn p g n 0 := ur_rn_T_eq_rn_0 p g n hp1 hT
      rw [Finset.mem_image]
      refine ⟨0, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · rw [← hper, hrev0]
    · have hjT : j < p - 1 := Finset.mem_range.mp hj
      rw [Finset.mem_image]
      refine ⟨p - 1 - j, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · have hrev : ur_rn p g' n (p - 1 - j) = ur_rn p g n (p - 1 - (p - 1 - j)) :=
          ur_rn_rest_rev p g g' n (p - 1 - j) hp1 hT hgg (Nat.sub_le (p - 1) j)
        have hundo : p - 1 - (p - 1 - j) = j := Nat.sub_sub_self (le_of_lt hjT)
        rw [hrev, hundo]



-- ============================================================
-- 17. U2-ЛОКАЛЬНАЯ (ОРБИТА-ПЕРИОДНАЯ) ВЕРСИЯ: ранг по одной копии периода
--
-- Остаток из резюме U2: в ur_rankn ранг считается по позициям полного окна
-- 0..P−2; если n-остатки s_i(n) = (n·g^i)%p имеют период T (n·g^T ≡ n mod p)
-- и T | P−1, каждое значение орбиты повторяется (P−1)/T раз, и ранг-по-окну
-- = ((P−1)/T)·ранг-по-периоду (теоремы ur_rrankn_mul_loc / ur_rankn_eq_mul_loc,
-- ЦЕЛЬ 2). ЛОКАЛЬНАЯ версия ur_rankn_loc считает ранг только по позициям
-- j < T одной копии периода; тогда обратные остатки s'_i = s_{P−1−i}
-- (ur_rn_rest_rev) дают реверс В ПРЕДЕЛАХ ПЕРИОДА (ЦЕЛЬ 3):
--   ur_rankn_loc p g' n T i = ur_rankn_loc p g n T ((T − i) % T)
-- (индекс ((T−i)%T) — «reflIdx»: отражение внутри периода с wrap-ом:
-- i = 0 ↦ 0, остальные i ↦ T−i). ЦЕЛЬ 1 — период-лемма ur_rn_periodic:
-- s_{i+L} = s_i из n·g^L ≡ n (mod p).
-- Гипотезы (ℕ-уровень, как в основной версии): hp1 : 1 < p; hT :
-- g^(P−1)%p = 1 (Ферма); hgg : (g·g')%p = 1 (g' = g⁻¹); hTpos : 0 < T;
-- hdiv : (P−1)%T = 0 (T | P−1); hper : (n·g^T)%p = n%p (T — период
-- n-остатков; для n = 1 это g^T ≡ 1 (mod p) — период орбиты ⟨g⟩).
-- ============================================================

/-- ЛОКАЛЬНЫЙ ранг цифры периода n/P: число позиций j < L (в пределах ОДНОЙ
копии периода длины L), в которых цифра меньше d_i(n). -/
def ur_rankn_loc (p g n L : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range L).filter (fun j => ur_dn p g n j < ur_dn p g n i)).card

/-- То же на уровне остатков: ранг s_i(n) среди s_j(n), j < L. -/
def ur_rrankn_loc (p g n L : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range L).filter (fun j => ur_rn p g n j < ur_rn p g n i)).card

/-- Локальный ранг цифры = локальный ранг остатка (одна база, та же ur_f). -/
theorem ur_rankn_loc_eq_rrankn_loc (p g n L i : ℕ) :
    ur_rankn_loc p g n L i = ur_rrankn_loc p g n L i := by
  unfold ur_rankn_loc ur_rrankn_loc
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  exact ur_dn_lt_iff p g n j i

/-- ПЕРИОД-ЛЕММА (ЦЕЛЬ 1): если n·g^L ≡ n (mod p), то n-остатки L-периодичны:
s_{i+L}(n) = s_i(n) для любого i. (r'_{i+L} = r'_i; доказательство — в ZMod p:
n·g^{i+L} = (n·g^L)·g^i ≡ n·g^i, равенство остатков по равенству классов.) -/
theorem ur_rn_periodic (p g n L i : ℕ) (hper : (n * g ^ L) % p = n % p) :
    ur_rn p g n (i + L) = ur_rn p g n i := by
  unfold ur_rn
  apply (ZMod.natCast_eq_natCast_iff' (n * g ^ (i + L)) (n * g ^ i) p).mp
  have hperZ : ((n * g ^ L : ℕ) : ZMod p) = (n : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff' (n * g ^ L) n p).mpr hper
  have hpow : (n * g ^ (i + L) : ℕ) = (n * g ^ L) * g ^ i := by
    rw [pow_add]
    ring
  calc
    ((n * g ^ (i + L) : ℕ) : ZMod p) = (((n * g ^ L) * g ^ i : ℕ) : ZMod p) := by
      rw [hpow]
    _ = ((n * g ^ L : ℕ) : ZMod p) * ((g ^ i : ℕ) : ZMod p) := by
      rw [Nat.cast_mul]
    _ = (n : ZMod p) * ((g ^ i : ℕ) : ZMod p) := by
      rw [hperZ]
    _ = ((n * g ^ i : ℕ) : ZMod p) := by
      rw [← Nat.cast_mul]

/-- Многократная периодичность: s_{q·T + b}(n) = s_b(n) (q шагов периода). -/
lemma ur_rn_T_mul_add (p g n T q b : ℕ) (hper : (n * g ^ T) % p = n % p) :
    ur_rn p g n (q * T + b) = ur_rn p g n b := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hEq : (q + 1) * T + b = (q * T + b) + T := by
        ring
      calc
        ur_rn p g n ((q + 1) * T + b) = ur_rn p g n ((q * T + b) + T) := by rw [hEq]
        _ = ur_rn p g n (q * T + b) := ur_rn_periodic p g n T (q * T + b) hper
        _ = ur_rn p g n b := ih

/-- Редукция индекса по модулю периода: s_a(n) = s_{a % T}(n)
(a = (a/T)·T + a%T по делению с остатком, затем ur_rn_T_mul_add). -/
lemma ur_rn_mod_T (p g n T a : ℕ) (hper : (n * g ^ T) % p = n % p) :
    ur_rn p g n a = ur_rn p g n (a % T) := by
  have hk : a = (a / T) * T + a % T := by
    calc
      a = T * (a / T) + a % T := (Nat.div_add_mod a T).symm
      _ = (a / T) * T + a % T := by rw [Nat.mul_comm]
  calc
    ur_rn p g n a = ur_rn p g n ((a / T) * T + a % T) :=
      congrArg (fun e : ℕ => ur_rn p g n e) hk
    _ = ur_rn p g n (a % T) := ur_rn_T_mul_add p g n T (a / T) (a % T) hper


-- ============================================================
-- 18. ЛОКАЛЬНЫЙ РЕВЕРС: механика отражения индекса внутри периода
-- ============================================================

/-- Идентичность отражённого индекса: c·T − j = (c−1)·T + (T−j) при 1 ≤ c
и j ≤ T (P−1 = c·T ⟹ P−1−j = (c−1)·T + (T−j): кратное периода + остаток). -/
lemma ur_mulT_sub_eq (c T j : ℕ) (hc : 1 ≤ c) (hj : j ≤ T) :
    c * T - j = (c - 1) * T + (T - j) := by
  have h1 : (c - 1) * T + (T - j) + j = c * T := by
    calc
      (c - 1) * T + (T - j) + j = (c - 1) * T + ((T - j) + j) := by rw [Nat.add_assoc]
      _ = (c - 1) * T + T := by rw [Nat.sub_add_cancel hj]
      _ = c * T := by
        have hcs : (c - 1) + 1 = c := Nat.sub_add_cancel hc
        calc
          (c - 1) * T + T = (c - 1) * T + 1 * T := by rw [Nat.one_mul]
          _ = ((c - 1) + 1) * T := by rw [← Nat.add_mul]
          _ = c * T := by rw [hcs]
  have hjl : j ≤ c * T := by
    calc
      j ≤ T := hj
      _ ≤ c * T := by simpa using (Nat.mul_le_mul_right T hc)
  have h2 : (c * T - j) + j = c * T := Nat.sub_add_cancel hjl
  exact Nat.add_right_cancel (by rw [h1, h2])

/-- Значение отражённого индекса: s_{P−1−j}(n) = s_{T−j}(n) при P−1 = c·T,
1 ≤ c, j ≤ T (индекс P−1−j = (c−1)·T + (T−j), редукция кратного периода). -/
lemma ur_rn_pm1_sub_T (p g n T c j : ℕ) (hper : (n * g ^ T) % p = n % p)
    (hpc : p - 1 = c * T) (hc : 1 ≤ c) (hj : j ≤ T) :
    ur_rn p g n (p - 1 - j) = ur_rn p g n (T - j) := by
  calc
    ur_rn p g n (p - 1 - j) = ur_rn p g n (c * T - j) := by rw [hpc]
    _ = ur_rn p g n ((c - 1) * T + (T - j)) := by rw [ur_mulT_sub_eq c T j hc hj]
    _ = ur_rn p g n (T - j) := ur_rn_T_mul_add p g n T (c - 1) (T - j) hper

/-- Локальный wrap-сдвиг: Σ_{k<T}[s_{k+1}(n) < x] = Σ_{k<T}[s_k(n) < x]
(окно размера T; k+1 = T сворачивается в 0 через s_T = s_0 — первый шаг
периодичности ur_rn_periodic). -/
lemma ur_ind_shift_T (p g n T x : ℕ) (hTpos : 0 < T)
    (hper : (n * g ^ T) % p = n % p) :
    (∑ k ∈ Finset.range T, (if ur_rn p g n (k + 1) < x then 1 else 0))
      = ∑ k ∈ Finset.range T, (if ur_rn p g n k < x then 1 else 0) := by
  classical
  let G : ℕ → ℕ := fun k => if ur_rn p g n k < x then 1 else 0
  have hval : ∀ k : ℕ, k < T → ur_rn p g n (k + 1) = ur_rn p g n ((k + 1) % T) := by
    intro k hk
    by_cases hkT : k + 1 = T
    · rw [hkT]
      have hm : T % T = 0 := Nat.mod_self T
      rw [hm]
      exact (by simpa using ur_rn_periodic p g n T 0 hper)
    · have hle2 : k + 1 ≤ T := Nat.succ_le_of_lt hk
      have hlt : k + 1 < T := lt_of_le_of_ne hle2 hkT
      rw [Nat.mod_eq_of_lt hlt]
  calc
    (∑ k ∈ Finset.range T, (if ur_rn p g n (k + 1) < x then 1 else 0))
        = ∑ k ∈ Finset.range T, G ((k + 1) % T) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rw [hval k (Finset.mem_range.mp hk)]
    _ = ∑ j ∈ Finset.range T, G j := by
            exact ur_sum_cyclic T 1 G hTpos
    _ = ∑ k ∈ Finset.range T, (if ur_rn p g n k < x then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro k hk
            unfold G
            rfl

-- ============================================================
-- 19. U2-ЛОКАЛЬНЫЙ РЕВЕРС РАНГОВ (ЦЕЛЬ 3)
-- ============================================================

/-- РЕВЕРС ЛОКАЛЬНЫХ РАНГОВ ОСТАТКОВ (в пределах периода T): для i < T
#{j<T : s'_j(n) < s'_i(n)} = #{j<T : s_j(n) < s_{k}(n)} при k = (T−i)%T.
Цепочка: s'_j = s_{P−1−j} (ur_rn_rest_rev); индекс P−1−j = (c−1)T + (T−j)
⟹ s_{P−1−j} = s_{T−j} (ur_rn_pm1_sub_T); Σ_j [s_{T−j} < x] = Σ_m [s_{m+1} < x]
(ur_sum_T_sub); локальный wrap s_T = s_0 (ur_ind_shift_T). -/
theorem ur_rrankn_loc_rev (p g g' n T i : ℕ) (hp1 : 1 < p)
    (hT : (g ^ (p - 1)) % p = 1) (hgg : (g * g') % p = 1)
    (hTpos : 0 < T) (hdiv : (p - 1) % T = 0)
    (hper : (n * g ^ T) % p = n % p) (hi : i < T) :
    ur_rrankn_loc p g' n T i = ur_rrankn_loc p g n T ((T - i) % T) := by
  classical
  let c : ℕ := (p - 1) / T
  have hpc : p - 1 = c * T := by
    have hd := (Nat.div_add_mod (p - 1) T).symm
    rw [hdiv] at hd
    rw [Nat.mul_comm] at hd
    simpa using hd
  have hpm1 : 1 ≤ p - 1 := by omega
  have hc : 1 ≤ c := by
    by_contra h
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos h
    rw [hc0] at hpc
    simp at hpc
    omega
  have hTle : T ≤ p - 1 := by
    by_contra h
    have hlt : p - 1 < T := by omega
    have hm : (p - 1) % T = p - 1 := Nat.mod_eq_of_lt hlt
    rw [hm] at hdiv
    omega
  have hle_pm1 : ∀ {j : ℕ}, j < T → j ≤ p - 1 := by
    intro j hj
    exact le_trans (le_of_lt hj) hTle
  have hval : ∀ j : ℕ, j < T → ur_rn p g' n j = ur_rn p g n (T - j) := by
    intro j hj
    calc
      ur_rn p g' n j = ur_rn p g n (p - 1 - j) :=
        ur_rn_rest_rev p g g' n j hp1 hT hgg (hle_pm1 hj)
      _ = ur_rn p g n (T - j) :=
        ur_rn_pm1_sub_T p g n T c j hper hpc hc (le_of_lt hj)
  have xval : ur_rn p g' n i = ur_rn p g n ((T - i) % T) := by
    calc
      ur_rn p g' n i = ur_rn p g n (T - i) := hval i hi
      _ = ur_rn p g n ((T - i) % T) := ur_rn_mod_T p g n T (T - i) hper
  calc
    ur_rrankn_loc p g' n T i
        = ∑ j ∈ Finset.range T, (if ur_rn p g' n j < ur_rn p g' n i then 1 else 0) := by
            unfold ur_rrankn_loc
            exact ur_card_filter_sum (Finset.range T) (fun j => ur_rn p g' n j < ur_rn p g' n i)
    _ = ∑ j ∈ Finset.range T, (if ur_rn p g' n j < ur_rn p g n ((T - i) % T) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [xval]
    _ = ∑ j ∈ Finset.range T, (if ur_rn p g n (T - j) < ur_rn p g n ((T - i) % T) then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hval j (Finset.mem_range.mp hj)]
    _ = ∑ m ∈ Finset.range T, (if ur_rn p g n (m + 1) < ur_rn p g n ((T - i) % T) then 1 else 0) := by
            exact ur_sum_T_sub T
              (fun u : ℕ => if ur_rn p g n u < ur_rn p g n ((T - i) % T) then 1 else 0)
    _ = ∑ m ∈ Finset.range T, (if ur_rn p g n m < ur_rn p g n ((T - i) % T) then 1 else 0) := by
            exact ur_ind_shift_T p g n T (ur_rn p g n ((T - i) % T)) hTpos hper
    _ = ur_rrankn_loc p g n T ((T - i) % T) := by
            unfold ur_rrankn_loc
            exact (ur_card_filter_sum (Finset.range T)
              (fun j => ur_rn p g n j < ur_rn p g n ((T - i) % T))).symm

/-- РЕВЕРС ЛОКАЛЬНЫХ РАНГОВ ЦИФР (U2-локальная, ЦЕЛЬ 3): ранг цифры d_i(n)
в пределах одной копии периода длины T для обратной базы p+g' равен рангу
цифры d_k(n) в базе p+g на позиции k = (T−i)%T (отражение внутри периода:
i ↦ (T−i)%T, i = 0 остаётся на месте). -/
theorem ur_rankn_loc_rev (p g g' n T i : ℕ) (hp1 : 1 < p)
    (hT : (g ^ (p - 1)) % p = 1) (hgg : (g * g') % p = 1)
    (hTpos : 0 < T) (hdiv : (p - 1) % T = 0)
    (hper : (n * g ^ T) % p = n % p) (hi : i < T) :
    ur_rankn_loc p g' n T i = ur_rankn_loc p g n T ((T - i) % T) := by
  calc
    ur_rankn_loc p g' n T i = ur_rrankn_loc p g' n T i :=
      ur_rankn_loc_eq_rrankn_loc p g' n T i
    _ = ur_rrankn_loc p g n T ((T - i) % T) :=
      ur_rrankn_loc_rev p g g' n T i hp1 hT hgg hTpos hdiv hper hi
    _ = ur_rankn_loc p g n T ((T - i) % T) :=
      (ur_rankn_loc_eq_rrankn_loc p g n T ((T - i) % T)).symm


-- ============================================================
-- 20. МОСТ К ПОЛНОМУ ОКНУ: ur_rankn = ((P−1)/T)·ur_rankn_loc (ЦЕЛЬ 2)
--
-- Если T — период n-остатков (hper: n·g^T ≡ n mod p), то в полном окне
-- 0..P−2 (длина P−1 = c·T, c = (P−1)/T при hdiv: (P−1)%T = 0) каждое
-- значение периода повторяется ровно c раз, поэтому ранг-по-окну равен
-- c·ранг-по-периоду. Доказательство — блочный счёт ur_block_sum
-- (индукция по c: окно c·T = c блоков длины T, в каждом блоке сумма
-- индикаторов одна и та же в силу s_{q·T+x} = s_x).
-- ============================================================

/-- Блочный счёт: для T-периодичных значений (s_{q·T+b} = s_b)
Σ_{j < c·T}[s_j < X] = c·(Σ_{j < T}[s_j < X]) — окно c·T разбито на c
копий периода, вклад каждой копии одинаков. -/
lemma ur_block_sum (p g n T c X : ℕ) (hper : (n * g ^ T) % p = n % p) :
    (∑ j ∈ Finset.range (c * T), (if ur_rn p g n j < X then 1 else 0))
      = c * (∑ j ∈ Finset.range T, (if ur_rn p g n j < X then 1 else 0)) := by
  let S : ℕ := ∑ j ∈ Finset.range T, (if ur_rn p g n j < X then 1 else 0)
  induction c with
  | zero => simp
  | succ c ih =>
      have hcT : (c + 1) * T = c * T + T := by rw [Nat.succ_mul]
      calc
        (∑ j ∈ Finset.range ((c + 1) * T), (if ur_rn p g n j < X then 1 else 0))
            = (∑ j ∈ Finset.range (c * T + T), (if ur_rn p g n j < X then 1 else 0)) := by
                rw [hcT]
        _ = (∑ j ∈ Finset.range (c * T), (if ur_rn p g n j < X then 1 else 0))
              + (∑ j ∈ Finset.range T, (if ur_rn p g n (c * T + j) < X then 1 else 0)) := by
                exact Finset.sum_range_add
                  (fun j : ℕ => if ur_rn p g n j < X then 1 else 0) (c * T) T
        _ = c * S + (∑ j ∈ Finset.range T, (if ur_rn p g n (c * T + j) < X then 1 else 0)) := by
                rw [ih]
        _ = c * S + S := by
                apply congrArg (fun x : ℕ => c * S + x)
                apply Finset.sum_congr rfl
                intro j hj
                rw [ur_rn_T_mul_add p g n T c j hper]
        _ = (c + 1) * S := by
                rw [Nat.succ_mul]

/-- Ранг-по-полному-окну = c·локальный-ранг (уровень остатков): при
T | P−1 и T-периодичности значения s_j(n) повторяются (P−1)/T раз. -/
theorem ur_rrankn_mul_loc (p g n T i : ℕ) (hdiv : (p - 1) % T = 0)
    (hper : (n * g ^ T) % p = n % p) :
    ur_rrankn p g n i = ((p - 1) / T) * ur_rrankn_loc p g n T i := by
  classical
  unfold ur_rrankn ur_rrankn_loc
  rw [ur_card_filter_sum (Finset.range (p - 1)) (fun j => ur_rn p g n j < ur_rn p g n i)]
  rw [ur_card_filter_sum (Finset.range T) (fun j => ur_rn p g n j < ur_rn p g n i)]
  have hd := (Nat.div_add_mod (p - 1) T).symm
  rw [hdiv] at hd
  have hd' : p - 1 = ((p - 1) / T) * T := by
    rw [Nat.mul_comm] at hd
    simpa using hd
  rw [show Finset.range (p - 1) = Finset.range (((p - 1) / T) * T)
    from congrArg Finset.range hd']
  exact ur_block_sum p g n T ((p - 1) / T) (ur_rn p g n i) hper

/-- Ранг цифры по полному окну = ((P−1)/T)·локальный ранг (ЦЕЛЬ 2):
ur_rankn p g n i = ((P−1)/T)·ur_rankn_loc p g n T i при T | P−1 и
T-периодичности n-остатков. Для n из орбиты ⟨g⟩ (n = 1) при T = порядку g
это «ранг по (P−1)/T повторяющимся копиям орбиты». -/
theorem ur_rankn_eq_mul_loc (p g n T i : ℕ) (hdiv : (p - 1) % T = 0)
    (hper : (n * g ^ T) % p = n % p) :
    ur_rankn p g n i = ((p - 1) / T) * ur_rankn_loc p g n T i := by
  calc
    ur_rankn p g n i = ur_rrankn p g n i := ur_rankn_eq_rrankn p g n i
    _ = ((p - 1) / T) * ur_rrankn_loc p g n T i := ur_rrankn_mul_loc p g n T i hdiv hper
    _ = ((p - 1) / T) * ur_rankn_loc p g n T i := by rw [ur_rankn_loc_eq_rrankn_loc]

-- ============================================================
-- 21. СВОДКА U2-ЛОКАЛЬНОЙ ВЕРСИИ
--
-- * ur_rn_periodic      : (n·g^L)%p = n%p ⟹ s_{i+L}(n) = s_i(n) (ЦЕЛЬ 1);
-- * ur_rn_T_mul_add     : s_{q·T+b} = s_b (многократный период);
-- * ur_rn_mod_T         : s_a = s_{a%T} (редукция индекса по модулю);
-- * ur_rankn_loc        : ранг цифры по позициям одной копии периода L;
-- * ur_rrankn_loc       : то же на уровне остатков; loc-цифра = loc-остаток;
-- * ur_mulT_sub_eq      : c·T−j = (c−1)·T + (T−j) (индекс-отражение);
-- * ur_rn_pm1_sub_T     : s_{P−1−j} = s_{T−j} (значение отражения);
-- * ur_ind_shift_T      : Σ[s_{k+1}<x] = Σ[s_k<x] (локальный wrap s_T = s_0);
-- * ur_rrankn_loc_rev   : ur_rrankn_loc p g' n T i = ur_rrankn_loc p g n T
--                         ((T−i)%T) (реверс остатков внутри периода);
-- * ur_rankn_loc_rev    : ur_rankn_loc p g' n T i = ur_rankn_loc p g n T
--                         ((T−i)%T) (ЦЕЛЬ 3 — РЕВЕРС ЦИФР-РАНГОВ в пределах
--                         периода; g' = g⁻¹ mod p);
-- * ur_block_sum        : Σ_{j<c·T}[s_j<X] = c·Σ_{j<T}[s_j<X];
-- * ur_rrankn_mul_loc   : ранг-по-окну = ((P−1)/T)·локальный ранг (остатки);
-- * ur_rankn_eq_mul_loc : ur_rankn p g n i = ((P−1)/T)·ur_rankn_loc p g n T i
--                         (ЦЕЛЬ 2 — мост к основной версии).
-- Гипотезы (все — ℕ-уровень): hp1 : 1 < p; hT : g^(P−1)%p = 1 (Ферма);
-- hgg : (g·g')%p = 1 (g' = g⁻¹ mod p); hTpos : 0 < T; hdiv : (P−1)%T = 0
-- (T | P−1); hper : (n·g^T)%p = n%p (T — период n-остатков; для n = 1 это
-- g^T ≡ 1 — T кратно порядку g; для взаимно простого n период орбиты равен
-- порядку g, и минимальный L = ord). При n = 1, T = P−1 окно совпадает с
-- полным, и локальная версия переходит в ur_main_n (U1/U2-основную).
-- ============================================================

end UnfoldedReverse
