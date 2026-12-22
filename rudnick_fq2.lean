/-
  rudnick_fq2.lean — FQ-2 (13.09.2026): продолжение формализации линии Ру́дника
  (arXiv:2108.10142) поверх `rudnick_fq.lean`.

  Что добавлено к FQ-1 (см. шапку `rudnick_fq.lean` и отчёт
  `ath/research/fq2_report.md`):

  §D6. Корректность `S_B`: единственность deg-ограниченного разложения
       (`digits_eq_zero_of_sum_eq_zero`, `expansion_unique`), независимость
       суммы цифр от длины блока и разложения (`digit_sum_well_defined`) и
       критерий `Σ c_i = 0 ↔ (B − 1) ∣ K` (`digit_sum_eq_zero_iff_dvd`).
  §D7. Граница теоремы: случай периода 1 `M ∣ B − 1` (`period_one_digits`)
       и контрпример к отбрасыванию `gcd(M, B−1) = 1` (`gcd_hypothesis_necessary`).
  §D8. Разложение `1/M` по базе `B`: `repetendDigit` (цифры `a_j = k_{T−j}`),
       `repetend_expansion` — первые `n` периодов суть блок `K`, прочитанный
       в обратном порядке и повторённый `n` раз; `sum_repetendDigit_mul` —
       сумма цифр `n` периодов равна `n • S_B(M)`; `geom_numerator` — числитель
       `M · K · (1 + B^T + … + B^{(n−1)T}) = B^{nT} − 1`.
  §D9. Среднее по всем периодам: `meanDigit_period_invariant` (средняя цифра
       не зависит от числа периодов), `meanDigit_periods_eq_zero` (все средние
       равны нулю при гипотезах теоремы 1) и `natCast_...` — `T ∣ q^n − 1`
       обратимо в `F_q` (законность деления на длину периода).
  §D10. Мультипликативная структура: `dvd_pow_sub_one_of_dvd_period` (кратные
       периоды) и `numer_divisor` (антимонотонность числителей `K(M)`).
  §D11. Контроль: строка 1 таблицы 1 Ру́дника (`𝔽₂`, `M = x²+x+1`, период 3,
       `1/M = 0.0,1,1`) — сумма цифр 0 и обратный порядок цифр проверены.
  §D12. TODO: точно сформулированные следующие шаги (порядок `T = ord_M(B)`,
       полное тождество `1/M = 0.a_1a_2…` в `F_q((1/B))`, `M = 1`,
       мультипликативность `S_B` и др.) — без `sorry`.

  Гипотезы/соглашения: `F` — поле, `B, M, K ∈ F[X]`, `T` — период базы `B`
  по модулю `M` (`M ∣ B^T − 1`), `K = (B^T − 1)/M`, `k_i` — цифры `K` по базе
  `B` (`deg k_i < deg B`), `S_B(M) = Σ k_i`. Все результаты безусловны и
  машинно-проверены (rc=0, 0 sorry).
-/
import rudnick_fq

open Polynomial Finset

namespace RudnickFq

variable {F : Type*} [Field F]

/-! ## §D6. Единственность цифр и корректность `S_B` -/

/-- Обращение порядка суммирования по `range T`: подстановка `j ↦ T−1−j`
переставляет `range T`. -/
theorem sum_range_reverse {M' : Type*} [AddCommMonoid M'] (f : ℕ → M') (T : ℕ) :
    ∑ j ∈ range T, f (T - 1 - j) = ∑ i ∈ range T, f i := by
  refine Finset.sum_bij (fun j _ => T - 1 - j) ?_ ?_ ?_ (fun j _ => rfl)
  · intro j hj
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro a1 h1 a2 h2 heq
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    omega
  · intro b hb
    refine ⟨T - 1 - b, Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega), ?_⟩
    have := Finset.mem_range.mp hb
    omega

/-- **Лемма о нулевом разложении.** Если `Σ_{i<T} c_i·B^i = 0`, все `deg c_i < deg B`
и `0 < deg B`, то все цифры равны нулю. Индукция по `T`: младшая цифра делится
на `B` (остальные слагаемые — тоже), а её степень меньше `deg B`. -/
theorem digits_eq_zero_of_sum_eq_zero {B : Polynomial F} (hB : 0 < B.degree) :
    ∀ (T : ℕ) (c : ℕ → Polynomial F),
      (∑ i ∈ range T, c i * B ^ i) = 0 →
      (∀ i ∈ range T, (c i).degree < B.degree) →
      ∀ i ∈ range T, c i = 0 := by
  intro T
  induction T with
  | zero =>
      intro c _ _ i hi
      exact absurd hi (by simp)
  | succ n ih =>
      intro c h hdeg
      have hsplit : ∑ i ∈ range (n + 1), c i * B ^ i =
          c 0 + B * ∑ i ∈ range n, c (i + 1) * B ^ i := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, mul_one]
        rw [add_comm (∑ i ∈ range n, c (i + 1) * B ^ (i + 1))]
        rw [show (∑ i ∈ range n, c (i + 1) * B ^ (i + 1)) =
            ∑ i ∈ range n, B * (c (i + 1) * B ^ i) from
          Finset.sum_congr rfl (fun i _ => by rw [pow_succ']; ring)]
      have hmain : c 0 + B * (∑ i ∈ range n, c (i + 1) * B ^ i) = 0 := by
        rw [← hsplit]
        exact h
      have hB0 : B ≠ 0 := fun h0 => by
        rw [h0] at hB
        simp at hB
      by_cases hc0 : c 0 = 0
      · have hQ : ∑ i ∈ range n, c (i + 1) * B ^ i = 0 := by
          have h' := hmain
          rw [hc0, zero_add] at h'
          exact (mul_eq_zero.mp h').resolve_left hB0
        have hdeg' : ∀ i ∈ range n, (c (i + 1)).degree < B.degree := fun i hi =>
          hdeg (i + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hi)))
        have ihc := ih (fun i => c (i + 1)) hQ hdeg'
        intro i hi
        rcases i with _ | k
        · exact hc0
        · exact ihc k (Finset.mem_range.mpr (Nat.succ_lt_succ_iff.mp (Finset.mem_range.mp hi)))
      · exfalso
        have hdvd : B ∣ c 0 := by
          have hBJ : B ∣ B * ∑ i ∈ range n, c (i + 1) * B ^ i := dvd_mul_right B _
          have hsum : B ∣ B * (∑ i ∈ range n, c (i + 1) * B ^ i) + c 0 := by
            rw [add_comm, hmain]
            exact dvd_zero B
          exact (dvd_add_right hBJ).mp hsum
        have hle : B.degree ≤ (c 0).degree := Polynomial.degree_le_of_dvd hdvd hc0
        exact absurd (lt_of_le_of_lt hle (hdeg 0 (Finset.mem_range.mpr (Nat.succ_pos n))))
          (lt_irrefl _)

/-- **Единственность цифр** при фиксированной длине блока. -/
theorem expansion_unique {B : Polynomial F} (hB : 0 < B.degree)
    {T : ℕ} {c d : ℕ → Polynomial F}
    (hsum : ∑ i ∈ range T, c i * B ^ i = ∑ i ∈ range T, d i * B ^ i)
    (hc : ∀ i ∈ range T, (c i).degree < B.degree)
    (hd : ∀ i ∈ range T, (d i).degree < B.degree) :
    ∀ i ∈ range T, c i = d i := by
  have hzero : ∑ i ∈ range T, (c i - d i) * B ^ i = 0 := by
    have h : ∀ i ∈ range T, (c i - d i) * B ^ i = c i * B ^ i - d i * B ^ i :=
      fun i _ => sub_mul (c i) (d i) (B ^ i)
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, hsum, sub_self]
  intro i hi
  exact sub_eq_zero.mp (digits_eq_zero_of_sum_eq_zero hB T (fun i => c i - d i) hzero
    (fun i hi => lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (hc i hi) (hd i hi)))
    i hi)

/-- **Корректность `S_B`**: сумма цифр зависит только от `K` (и базы `B`), но не от
выбора длины блока `T` или разложения. -/
theorem digit_sum_well_defined {B K : Polynomial F} (hB : 0 < B.degree)
    {T T' : ℕ} {c d : ℕ → Polynomial F}
    (hKc : K = ∑ i ∈ range T, c i * B ^ i)
    (hKd : K = ∑ i ∈ range T', d i * B ^ i)
    (hc : ∀ i ∈ range T, (c i).degree < B.degree)
    (hd : ∀ i ∈ range T', (d i).degree < B.degree) :
    ∑ i ∈ range T, c i = ∑ i ∈ range T', d i := by
  have h1 : B - 1 ∣ K - ∑ i ∈ range T, c i := dvd_sub_digit_sum hKc
  have h2 : B - 1 ∣ K - ∑ i ∈ range T', d i := dvd_sub_digit_sum hKd
  have hdvd : B - 1 ∣ ∑ i ∈ range T, c i - ∑ i ∈ range T', d i := by
    have heq : ∑ i ∈ range T, c i - ∑ i ∈ range T', d i =
        (K - ∑ i ∈ range T', d i) - (K - ∑ i ∈ range T, c i) := by ring
    rw [heq]
    exact dvd_sub h2 h1
  have hsub : (B - 1).degree = B.degree := by
    apply Polynomial.degree_sub_eq_left_of_degree_lt
    rw [Polynomial.degree_one]
    exact hB
  have hlt : (∑ i ∈ range T, c i - ∑ i ∈ range T', d i).degree < B.degree :=
    calc (∑ i ∈ range T, c i - ∑ i ∈ range T', d i).degree
        ≤ max (∑ i ∈ range T, c i).degree (∑ i ∈ range T', d i).degree :=
          Polynomial.degree_sub_le _ _
      _ < B.degree := max_lt (degree_sum_lt (lt_of_le_of_lt bot_le hB) hc)
                             (degree_sum_lt (lt_of_le_of_lt bot_le hB) hd)
  have hdeg : (∑ i ∈ range T, c i - ∑ i ∈ range T', d i).degree < (B - 1).degree := by
    rw [hsub]
    exact hlt
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd hdeg)

/-- **Критерий зануления**: сумма цифр deg-ограниченного разложения `K` равна нулю
тогда и только тогда, когда `B − 1 ∣ K`. Это «сердце» доказательства теоремы 1
(сравнение `K ≡ S (mod B−1)` плюс лемма Евклида). -/
theorem digit_sum_eq_zero_iff_dvd {B K : Polynomial F} (hB : 0 < B.degree)
    {T : ℕ} {c : ℕ → Polynomial F}
    (hK : K = ∑ i ∈ range T, c i * B ^ i)
    (hc : ∀ i ∈ range T, (c i).degree < B.degree) :
    ∑ i ∈ range T, c i = 0 ↔ B - 1 ∣ K := by
  constructor
  · intro hS
    have h := dvd_sub_digit_sum hK
    rw [hS, sub_zero] at h
    exact h
  · intro hBK
    have h1 : B - 1 ∣ K - ∑ i ∈ range T, c i := dvd_sub_digit_sum hK
    have h2 : B - 1 ∣ ∑ i ∈ range T, c i := by
      have heq : ∑ i ∈ range T, c i = K - (K - ∑ i ∈ range T, c i) := by ring
      rw [heq]
      exact dvd_sub hBK h1
    have hsub : (B - 1).degree = B.degree := by
      apply Polynomial.degree_sub_eq_left_of_degree_lt
      rw [Polynomial.degree_one]
      exact hB
    have hdeg : (∑ i ∈ range T, c i).degree < (B - 1).degree := by
      rw [hsub]
      exact degree_sum_lt (lt_of_le_of_lt bot_le hB) hc
    exact eq_zero_of_dvd_of_degree_lt h2 hdeg

/-! ## §D7. Граница теоремы: период 1 (`M ∣ B − 1`) и необходимость гипотезы `gcd(M, B−1) = 1` -/

/-- **Случай периода 1.** Если `0 < deg M` и `M ∣ B − 1`, то `K = (B−1)/M` —
корректная (единственная) цифра блока длины 1: `deg K < deg B`, `S_B(M) = K =
= (B−1)/M ≠ 0`. Это ровно тот случай, который исключён гипотезой `gcd(M, B−1) = 1`
в теореме 1. -/
theorem period_one_digits {B M : Polynomial F} (hB : 0 < B.degree)
    (hM : 0 < M.degree) (hdvd : M ∣ B - 1) :
    ∃ c : ℕ → Polynomial F,
      (∀ i ∈ range 1, (c i).degree < B.degree) ∧
      (B - 1) / M = ∑ i ∈ range 1, c i * B ^ i ∧
      ∑ i ∈ range 1, c i = (B - 1) / M ∧ (B - 1) / M ≠ 0 := by
  obtain ⟨Q, hQ⟩ := hdvd
  have hM0 : M ≠ 0 := fun h => by rw [h] at hM; simp at hM
  have hQeq : Q = (B - 1) / M := by
    refine EuclideanDomain.eq_div_of_mul_eq_left hM0 ?_
    rw [mul_comm]
    exact hQ.symm
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hB1 : B - 1 = 0 := by rw [hQ, h0, mul_zero]
    have hBeq : B = 1 := sub_eq_zero.mp hB1
    rw [hBeq] at hB
    simp at hB
  have hB0 : B ≠ 0 := fun h => by rw [h] at hB; simp at hB
  have hB1ne : B - 1 ≠ 0 := fun h => by
    have hBeq : B = 1 := sub_eq_zero.mp h
    rw [hBeq] at hB
    simp at hB
  have hdeg_sub : (B - 1).degree = B.degree := by
    apply Polynomial.degree_sub_eq_left_of_degree_lt
    rw [Polynomial.degree_one]
    exact hB
  have hnat : (B - 1).natDegree = B.natDegree := by
    refine WithBot.coe_injective ?_
    have h1 : (((B - 1).natDegree : ℕ) : WithBot ℕ) = (B - 1).degree :=
      (Polynomial.degree_eq_natDegree hB1ne).symm
    have h2 : ((B.natDegree : ℕ) : WithBot ℕ) = B.degree :=
      (Polynomial.degree_eq_natDegree hB0).symm
    exact h1.trans (hdeg_sub.trans h2.symm)
  have hmul : (B - 1).natDegree = M.natDegree + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hM0 hQ0]
  have hsum : M.natDegree + Q.natDegree = B.natDegree := by
    rw [← hmul, hnat]
  have hMpos : 0 < M.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hM
  have hQlt : Q.natDegree < B.natDegree := by omega
  have hQdeg : Q.degree < B.degree := by
    rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hB0]
    exact_mod_cast hQlt
  refine ⟨fun i => if i = 0 then Q else 0, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [show i = 0 by have := Finset.mem_range.mp hi; omega]
    simpa using hQdeg
  · rw [Finset.sum_range_one]
    simp only [ite_true, pow_zero, mul_one]
    exact hQeq.symm
  · rw [Finset.sum_range_one]
    simp only [ite_true]
    exact hQeq
  · rw [← hQeq]
    exact hQ0

/-- **Гипотеза `gcd(M, B−1) = 1` не может быть отброшена**: при `B = X`, `M = X−1`
(период 1) выполнены все прочие условия — включая `gcd(M, B) = 1`, — но сумма
цифр равна `1 ≠ 0`. -/
theorem gcd_hypothesis_necessary :
    ∃ (B M K : Polynomial F) (T : ℕ) (c : ℕ → Polynomial F),
      0 < B.degree ∧ B ^ T - 1 = M * K ∧ IsCoprime M B ∧
      K = ∑ i ∈ range T, c i * B ^ i ∧
      (∀ i ∈ range T, (c i).degree < B.degree) ∧
      ∑ i ∈ range T, c i ≠ 0 := by
  refine ⟨X, X - 1, 1, 1, fun _ => (1 : Polynomial F), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.degree_X]
    norm_num
  · ring
  · refine ⟨-1, 1, ?_⟩
    ring
  · simp
  · intro i hi
    rw [show i = 0 by have := Finset.mem_range.mp hi; omega]
    show (1 : Polynomial F).degree < X.degree
    rw [Polynomial.degree_one, Polynomial.degree_X]
    norm_num
  · rw [Finset.sum_range_one]
    exact one_ne_zero

/-! ## §D8. Разложение `1/M` по базе `B`: обратный порядок и повторение периодов -/

/-- Цифра `a_j` (`j ≥ 1`) дробной части `1/M = 0.a_1a_2…` по базе `B` в терминах
цифр `k_0,…,k_{T−1}` числителя `K = (B^T − 1)/M`: `a_j = k_{T−1−(j−1 mod T)}`
(циклически; для `j = 1..T` это `a_j = k_{T−j}`). -/
def repetendDigit (k : ℕ → Polynomial F) (T j : ℕ) : Polynomial F :=
  k (T - 1 - ((j - 1) % T))

/-- Обратный порядок: `a_{j+1} = k_{T−1−j}` при `j < T`. -/
theorem repetendDigit_eq {k : ℕ → Polynomial F} {T j : ℕ} (hj : j < T) :
    repetendDigit k T (j + 1) = k (T - 1 - j) := by
  unfold repetendDigit
  rw [show j + 1 - 1 = j by omega, Nat.mod_eq_of_lt hj]

/-- Периодичность цифр: `a_{mT+j+1} = a_{j+1}` (mod `T` от `j`). -/
theorem repetendDigit_add_mul_period {k : ℕ → Polynomial F} {T m j : ℕ} :
    repetendDigit k T (m * T + j + 1) = repetendDigit k T (j + 1) := by
  unfold repetendDigit
  rw [show m * T + j + 1 - 1 = m * T + j by omega, show j + 1 - 1 = j by omega,
      show m * T + j = j + m * T by omega, Nat.add_mul_mod_self_right]

/-- Сумма цифр одного периода: обращение `j ↦ T−1−j` переставляет цифры, поэтому
`Σ_{j<T} a_{j+1} = Σ_{i<T} k_i = S_B(M)`. -/
theorem sum_repetendDigit_range {k : ℕ → Polynomial F} {T : ℕ} :
    ∑ j ∈ range T, repetendDigit k T (j + 1) = ∑ i ∈ range T, k i := by
  have h1 : ∀ j ∈ range T, repetendDigit k T (j + 1) = k (T - 1 - j) :=
    fun j hj => repetendDigit_eq (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl h1, sum_range_reverse k T]

/-- Первый период собирает `K`: `Σ_{j<T} a_{j+1}·B^{T−1−j} = K`. -/
theorem sum_repetendDigit_pow {B K : Polynomial F} {T : ℕ} {k : ℕ → Polynomial F}
    (hK : K = ∑ i ∈ range T, k i * B ^ i) :
    ∑ j ∈ range T, repetendDigit k T (j + 1) * B ^ (T - 1 - j) = K := by
  have h1 : ∀ j ∈ range T, repetendDigit k T (j + 1) * B ^ (T - 1 - j) =
      k (T - 1 - j) * B ^ (T - 1 - j) :=
    fun j hj => by rw [repetendDigit_eq (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl h1, sum_range_reverse (fun i => k i * B ^ i) T]
  exact hK.symm

/-- **Сумма цифр `n` подряд идущих периодов**: `Σ_{j<nT} a_{j+1} = n • S_B(M)`. -/
theorem sum_repetendDigit_mul {k : ℕ → Polynomial F} {T n : ℕ} :
    ∑ j ∈ range (n * T), repetendDigit k T (j + 1) = n • ∑ i ∈ range T, k i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have htop : ∑ i ∈ range T, repetendDigit k T (m * T + i + 1) =
        ∑ i ∈ range T, repetendDigit k T (i + 1) :=
      Finset.sum_congr rfl (fun i _ => repetendDigit_add_mul_period)
    rw [htop, sum_repetendDigit_range, succ_nsmul]

/-- **Разложение `1/M` по базе `B`** (первые `n` периодов): числитель
`K·(1 + B^T + … + B^{(n−1)T})` имеет цифры `a_1 … a_{nT}` — блок `K`, прочитанный
в обратном порядке (`a_j = k_{T−j}`) и повторённый `n` раз. -/
theorem repetend_expansion {B K : Polynomial F} {T : ℕ} {k : ℕ → Polynomial F}
    (hK : K = ∑ i ∈ range T, k i * B ^ i) :
    ∀ n : ℕ, K * (∑ l ∈ range n, B ^ (l * T)) =
      ∑ j ∈ range (n * T), repetendDigit k T (j + 1) * B ^ (n * T - 1 - j) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hG : ∑ l ∈ range (m + 1), B ^ (l * T) = 1 + B ^ T * ∑ l ∈ range m, B ^ (l * T) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.zero_mul, pow_zero]
      rw [add_comm (∑ l ∈ range m, B ^ ((l + 1) * T))]
      rw [show (∑ l ∈ range m, B ^ ((l + 1) * T)) =
          ∑ l ∈ range m, B ^ T * B ^ (l * T) from
        Finset.sum_congr rfl (fun l _ => by rw [Nat.succ_mul, pow_add, mul_comm])]
    have hsplit : (∑ j ∈ range ((m + 1) * T),
          repetendDigit k T (j + 1) * B ^ ((m + 1) * T - 1 - j)) =
        (∑ j ∈ range (m * T), repetendDigit k T (j + 1) * B ^ (m * T - 1 - j)) * B ^ T +
          ∑ i ∈ range T, repetendDigit k T (i + 1) * B ^ (T - 1 - i) := by
      rw [Nat.succ_mul, Finset.sum_range_add]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j hj => by
          have hj' := Finset.mem_range.mp hj
          rw [show m * T + T - 1 - j = m * T - 1 - j + T by omega, pow_add]
          ring)
      · exact Finset.sum_congr rfl (fun i hi => by
          have hi' := Finset.mem_range.mp hi
          rw [repetendDigit_add_mul_period,
              show m * T + T - 1 - (m * T + i) = T - 1 - i by omega])
    calc K * (∑ l ∈ range (m + 1), B ^ (l * T))
        = K * (1 + B ^ T * ∑ l ∈ range m, B ^ (l * T)) := by rw [hG]
      _ = K + K * B ^ T * (∑ l ∈ range m, B ^ (l * T)) := by ring
      _ = (K * ∑ l ∈ range m, B ^ (l * T)) * B ^ T + K := by ring
      _ = (∑ j ∈ range (m * T), repetendDigit k T (j + 1) * B ^ (m * T - 1 - j)) * B ^ T +
            ∑ i ∈ range T, repetendDigit k T (i + 1) * B ^ (T - 1 - i) := by
          rw [ih, sum_repetendDigit_pow hK]
      _ = ∑ j ∈ range ((m + 1) * T),
            repetendDigit k T (j + 1) * B ^ ((m + 1) * T - 1 - j) := hsplit.symm

/-- Следствие теоремы 1 для разложения `1/M`: сумма цифр `n` полных периодов
равна нулю. -/
theorem sum_repetend_digit_eq_zero {B M K : Polynomial F} {T n : ℕ}
    {k : ℕ → Polynomial F}
    (hB : 0 < B.degree) (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B * (B - 1)))
    (hK : K = ∑ i ∈ range T, k i * B ^ i)
    (hdeg : ∀ i ∈ range T, (k i).degree < B.degree) :
    ∑ j ∈ range (n * T), repetendDigit k T (j + 1) = 0 := by
  rw [sum_repetendDigit_mul, digit_sum_eq_zero_gcd hB hT hcop hK hdeg, nsmul_zero]

/-- **Числитель аппроксимации `1/M`**: `M·K·(1 + B^T + … + B^{(n−1)T}) = B^{nT} − 1`
(т.е. `K·(1 + … + B^{(n−1)T})` — числитель `n`-периодного среза разложения `1/M`). -/
theorem geom_numerator {B M K : Polynomial F} {T : ℕ} (hMK : B ^ T - 1 = M * K) :
    ∀ n : ℕ, M * (K * ∑ l ∈ range n, B ^ (l * T)) = B ^ (n * T) - 1 := by
  intro n
  have hG : (B ^ T - 1) * (∑ l ∈ range n, B ^ (l * T)) = B ^ (n * T) - 1 := by
    have hsum : (∑ l ∈ range n, B ^ (l * T)) = ∑ l ∈ range n, (B ^ T) ^ l :=
      Finset.sum_congr rfl (fun l _ => by rw [← pow_mul, Nat.mul_comm l T])
    rw [hsum, Nat.mul_comm n T, pow_mul]
    exact mul_geom_sum (B ^ T) n
  calc M * (K * ∑ l ∈ range n, B ^ (l * T))
      = (M * K) * (∑ l ∈ range n, B ^ (l * T)) := by ring
    _ = (B ^ T - 1) * (∑ l ∈ range n, B ^ (l * T)) := by rw [← hMK]
    _ = B ^ (n * T) - 1 := hG

/-! ## §D9. Среднее по всем периодам; обратимость `T` в `F_q` -/

/-- **Средняя цифра не зависит от числа периодов**: если сумма цифр `nT`-блока равна
`n • S`, то `(n•S)/(n·T) = S/T` (при `n ≠ 0` в поле `F`). -/
theorem meanDigit_period_invariant {T n : ℕ} (hchar : (n : F) ≠ 0) {S : Polynomial F} :
    meanDigit (n * T) (n • S) = meanDigit T S := by
  have hcast : ((n * T : ℕ) : F) = (n : F) * (T : F) := Nat.cast_mul n T
  have hTinv : (((n * T : ℕ) : F))⁻¹ * (n : F) = (T : F)⁻¹ := by
    rw [hcast, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hchar, mul_one]
  unfold meanDigit
  rw [nsmul_eq_mul]
  have hC : ((n : Polynomial F)) = Polynomial.C (n : F) := by
    rw [Polynomial.C_eq_algebraMap]
    exact (map_natCast (algebraMap F (Polynomial F)) n).symm
  rw [hC, ← mul_assoc, ← Polynomial.C_mul, hTinv]

/-- **Все средние цифры равны нулю** (следствие теоремы 1): при её гипотезах сумма
цифр `n` периодов равна `n•0 = 0`, значит средняя цифра `A = S/T = 0` для любого
`n ≠ 0` в `F`. -/
theorem meanDigit_periods_eq_zero {B M K : Polynomial F} {T n : ℕ} {k : ℕ → Polynomial F}
    (hB : 0 < B.degree) (hchar : (n : F) ≠ 0)
    (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B * (B - 1)))
    (hK : K = ∑ i ∈ range T, k i * B ^ i)
    (hdeg : ∀ i ∈ range T, (k i).degree < B.degree) :
    meanDigit (n * T) (∑ j ∈ range (n * T), repetendDigit k T (j + 1)) = 0 := by
  rw [sum_repetendDigit_mul]
  rw [meanDigit_period_invariant hchar]
  exact meanDigit_eq_zero (digit_sum_eq_zero_gcd hB hT hcop hK hdeg)

/-- **`T` обратимо в `F_q`, если `T ∣ q^n − 1`** (`n > 0`): `q^n = 0`, значит
`q^n − 1 = −1 ≠ 0`. Это оправдывает деление на длину периода `T` в определении
средней цифры `A_B(P)` (для неприводимого `P` длины `d`: `T ∣ q^d − 1`,
а `|P| − 1 = q^d − 1`). -/
theorem natCast_ne_zero_of_dvd_card_pow_sub_one [Fintype F] {T n : ℕ} (hn : 0 < n)
    (hT : T ∣ Fintype.card F ^ n - 1) : (T : F) ≠ 0 := by
  intro hT0
  obtain ⟨c, hc⟩ := hT
  have hcard : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
  have hpow : ((Fintype.card F ^ n : ℕ) : F) = 0 := by
    rw [Nat.cast_pow, hcard, zero_pow hn.ne']
  have hcard_ne : Fintype.card F ≠ 0 := (Fintype.card_pos_iff.mpr inferInstance).ne'
  have h1le : 1 ≤ Fintype.card F ^ n :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n hcard_ne)
  have hsplit : ((Fintype.card F ^ n : ℕ) : F) =
      ((Fintype.card F ^ n - 1 : ℕ) : F) + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel h1le]
    push_cast
    ring
  have hneg : ((Fintype.card F ^ n - 1 : ℕ) : F) = -1 :=
    (add_eq_zero_iff_eq_neg).mp (by rw [← hsplit]; exact hpow)
  have hzero : ((Fintype.card F ^ n - 1 : ℕ) : F) = 0 := by
    rw [hc, Nat.cast_mul, hT0, zero_mul]
  rw [hneg] at hzero
  exact one_ne_zero (show (1 : F) = 0 by simpa using congrArg Neg.neg hzero)

/-! ## §D10. Мультипликативная структура: кратные периоды и числители -/

/-- **Кратные периоды**: если `t ∣ T` и `M ∣ B^t − 1`, то `M ∣ B^T − 1`
(`B^T − 1 = (B^t)^{T/t} − 1 = (B^t − 1)·Σ`). Вместе с `geom_numerator` это даёт
согласованность числителей: `K_T = K_t·(1 + B^t + … + B^{(T/t−1)t})`. -/
theorem dvd_pow_sub_one_of_dvd_period {B M : Polynomial F} {t T : ℕ}
    (h : M ∣ B ^ t - 1) (ht : t ∣ T) : M ∣ B ^ T - 1 := by
  obtain ⟨c, rfl⟩ := ht
  rw [pow_mul, ← mul_geom_sum (B ^ t) c]
  exact dvd_mul_of_dvd_left h _

/-- **Числители антимонотонны по делимости**: если `M₁ ∣ M₂` и `M₂ ∣ B^T − 1`
(оба ненулевые), то `K(M₁) = (M₂/M₁)·K(M₂)`, где `K(M) = (B^T − 1)/M`. Это
согласованность семейства числителей с решёткой делителей `B^T − 1`. -/
theorem numer_divisor {B M₁ M₂ : Polynomial F} {T : ℕ}
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) (hdvd : M₁ ∣ M₂) (hT : M₂ ∣ B ^ T - 1) :
    (B ^ T - 1) / M₁ = (M₂ / M₁) * ((B ^ T - 1) / M₂) := by
  obtain ⟨Q, rfl⟩ := hdvd
  have hQ0 : Q ≠ 0 := fun h0 => hM₂ (by rw [h0, mul_zero])
  have hdiv : (M₁ * Q) / M₁ = Q :=
    (EuclideanDomain.eq_div_of_mul_eq_left hM₁ (mul_comm Q M₁)).symm
  rw [hdiv]
  have h1 : M₁ * ((B ^ T - 1) / M₁) = B ^ T - 1 :=
    EuclideanDomain.mul_div_cancel' hM₁ ((dvd_mul_right M₁ Q).trans hT)
  have h2 : (M₁ * Q) * ((B ^ T - 1) / (M₁ * Q)) = B ^ T - 1 :=
    EuclideanDomain.mul_div_cancel' (mul_ne_zero hM₁ hQ0) hT
  have heq : M₁ * ((B ^ T - 1) / M₁) = M₁ * (Q * ((B ^ T - 1) / (M₁ * Q))) := by
    rw [h1]
    rw [show M₁ * (Q * ((B ^ T - 1) / (M₁ * Q))) =
        (M₁ * Q) * ((B ^ T - 1) / (M₁ * Q)) by ring, h2]
  exact mul_left_cancel₀ hM₁ heq

/-! ## §D11. Контроль: строка 1 таблицы 1 Ру́дника -/

/-- 𝔽₂, `B = x`, `M = x²+x+1`, `gcd(M, x(x−1)) = 1`: `T = 3`, `K = x+1`,
цифры `1,1,0`; сумма цифр равна нулю (теорема 1). -/
example : (∑ i ∈ range 3, (fun i : ℕ =>
    if i = 0 then (1 : ZMod 2) else if i = 1 then 1 else 0) i) = 0 := by
  refine digit_sum_eq_zero_base_X (F := ZMod 2) (M := X ^ 2 + X + 1) (K := X + 1)
    (T := 3) (c := fun i : ℕ => if i = 0 then (1 : ZMod 2) else if i = 1 then 1 else 0)
    ?_ ?_ ?_
  · ring_nf
    reduce_mod_char
  · refine ⟨1, -X, ?_⟩
    ring_nf
    reduce_mod_char
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    ring

/-- Обратный порядок цифр: `a_1 a_2 a_3 = 0,1,1` — в точности строка 1 таблицы 1
Ру́дника (`1/(x²+x+1) = 0.0,1,1` над 𝔽₂, период `T = 3`). -/
example : repetendDigit (fun i : ℕ =>
    if i = 0 then (1 : Polynomial (ZMod 2)) else if i = 1 then 1 else 0) 3 1 = 0 := by simp [repetendDigit]

example : repetendDigit (fun i : ℕ =>
    if i = 0 then (1 : Polynomial (ZMod 2)) else if i = 1 then 1 else 0) 3 2 = 1 := by simp [repetendDigit]

example : repetendDigit (fun i : ℕ =>
    if i = 0 then (1 : Polynomial (ZMod 2)) else if i = 1 then 1 else 0) 3 3 = 1 := by simp [repetendDigit]

/-- Смена базы НЕ сохраняет теорему дословно: над 𝔽₂ при `M = x²+x+1` (база
`B = x`, период `T = 3`) база `B' = x³` имеет период `T' = 1` (`B' ≡ 1 mod M`),
числитель `K' = (B'−1)/M = x+1 ≠ 0` — в точности период-1 случай §D7. Гипотеза
`gcd(M, B'(B'−1)) = 1` при замене `B ↦ B^k` не наследуется (`gcd(M, B'−1) = M`),
поэтому аналог теоремы 1 для базы `B^k` требует отдельных гипотез (ср. TODO §D12). -/
example : ((X ^ 3 - 1) / (X ^ 2 + X + 1) : Polynomial (ZMod 2)) = X + 1 := by
  have hM0 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
    simp at h0
  have hmul : (X + 1) * (X ^ 2 + X + 1) = (X ^ 3 - 1 : Polynomial (ZMod 2)) := by
    ring_nf
    reduce_mod_char
  exact (EuclideanDomain.eq_div_of_mul_eq_left hM0 hmul).symm

/-
  TODO (FQ-3 +): следующие естественные цели линии Ру́дника. Точные формулировки
  и барьеры — в отчёте `ath/research/fq2_report.md`, §§3–5. Здесь они зафиксированы
  без `sorry`, чтобы файл оставался rc=0 / 0 sorry.

  1. ПОРЯДОК `T = ord_M(B)` И `A_B(P) = S_B(P)/(|P| − 1)`.
     `IsFundamentalPeriod M B T ↔ T = orderOf (B mod M)` в группе
     `(F_q[x]/(M))ˣ`; тогда `T ∣ Φ(M)`, а для неприводимого `P` — `T ∣ q^{deg P} − 1`
     (`Φ(P) = |P| − 1`). Барьер: mathlib не имеет готовой теории порядка элемента
     в `F_q[x]/(P)` (units кольца частных, `orderOf`, кардинальность `q^{deg P}`).
     Полезное следствие уже формализовано без этого: `T ∣ q^n − 1 ⟹ (T : F_q) ≠ 0`
     (§D9), так что деление на длину периода законно.

  2. ПОЛНОЕ ТОЖДЕСТВО `1/M = 0.a_1a_2…` В `F_q((1/B))`.
     `1/M = Σ_{n≥1} a_n B^{−n}` — равенство в поле формальных рядов Лорана,
     где `a_n` периодичны (`a_{n+T} = a_n`) и `a_j = k_{T−j}`. Сейчас формализован
     конечный срез: `repetend_expansion` (числитель `nT`-среза) и `geom_numerator`
     (`M·(числитель) = B^{nT} − 1`). Барьер: мост `Polynomial F → HahnSeries/LaurentSeries`
     для подстановки `B ↦ B^{−1}` и суммирования геометрической прогрессии.

  3. МУЛЬТИПЛИКАТИВНОСТЬ `S_B` ПО ВЗАИМНО ПРОСТЫМ МОДУЛЯМ (открытый вопрос).
     Для `M = M₁M₂`, `gcd(M₁,M₂) = 1`, `M ∣ B^T − 1` числители `K(M)` не
     мультипликативны; формализованные факты (`numer_divisor`, `dvd_pow_sub_one_of_dvd_period`)
     покрывают лишь решёточную согласованность. Точная гипотеза (если она есть)
     для мультипликативного поведения `S_B(M₁M₂)` не найдена — численные пробы
     приветствуются.

  4. СЛУЧАЙ `M = 1` И НЕОБХОДИМОСТЬ `deg M > 0`.
     При `M = 1`, `B = X`, `K = B^T − 1` не существует `T`-значного разложения
     с `deg c_i < deg B` (нужна `T+1`-я цифра). Формализация доступна: сравнить
     `deg (B^T − 1) = T·deg B` с оценкой `deg (Σ_{i<T} c_i B^i) < T·deg B`
     (`degree_sum_lt`), но не входит в этот файл.

  5. СВЯЗЬ С ПИЛОТОМ (1/P в F_q[x] над 𝔽₂/𝔽₃, DFT-3): `digitSum_base_X_eq_eval_one`
     (мост из FQ-1) + `sum_repetend_digit_eq_zero` дают «сумма цифр полного периода
     `1/P` равна нулю» без class-number-поправок — контраст с числовым случаем
     (1/7 = 0.142857, сумма цифр 27 ≠ 0). Перенос на пилотные тождества `ΣH_k`
     требует отдельного моста «период ↔ H_k» (в этой волне не делался).
-/

end RudnickFq
