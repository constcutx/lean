/-
  rudnick_fq.lean — формализация Theorem 1 работы
  Z. Rudnick, «On the sum of digits of 1/M in F_q[x]», arXiv:2108.10142.

  Теорема (Rudnick, Thm 1). Пусть B, M ∈ F_q[x], deg B > 0, gcd(M, B(B−1)) = 1,
  и T — период базы B по модулю M (M ∣ B^T − 1). Обозначим через
  K = (B^T − 1)/M и через c_0, …, c_{T−1} — цифры базового B-разложения K:
  K = Σ_{i<T} c_i·B^i, deg c_i < deg B. Тогда сумма цифр S = Σ_{i<T} c_i
  (в статье: S_B(M); это же — сумма цифр полного периода разложения 1/M
  по базе B) равна нулю.

  Доказательство (элементарное, как в статье):
    * B^T − 1 = M·K;
    * K ≡ S (mod B−1), т.к. B^i ≡ 1 (mod B−1) для всех i (геометрическая сумма);
    * (B−1) ∣ B^T − 1 = M·K и gcd(M, B−1) = 1  ⟹  (B−1) ∣ K  (лемма Евклида);
    * значит (B−1) ∣ S, а deg S < deg B = deg(B−1)  ⟹  S = 0.

  Случай базы B = X (стандартный F_q[x], цифры — константы): редукция
  «mod (X−1)» — это подстановка x = 1, и S = K(1). Здесь S = 0 следует
  прямо из K(1) = 0, без аргумента степени.

  Источники: ath/docs/papers/REVIEW_3NEW_REFS.md §1; ath/docs/references/2108.10142.
  Журнальная форма (для неприводимого P): Chakraborty–Krishnamoorthy,
  Pacific J. Math. 319 (2022), Thm 5.

  РАСШИРЕНИЕ (RUDNICK-EXPAND, 11.09.2026):
    §D1. B-адическое разложение: существование цифр (`exists_base_expansion`);
         версия с запасом T цифр (`exists_expansion_of_natDegree_lt`);
    §D2. Число цифр периода: `K = (B^T − 1)/M` укладывается в T позиций при
         deg M > 0 (`exists_repetend_digits`), младшая цифра ≠ 0
         (`not_dvd_of_period`, `bottom_digit_ne_zero`), минимальность
         фундаментального периода (`IsFundamentalPeriod.le_of_isPeriod`);
    §D3. Средняя цифра `A_B(P)` (`meanDigit`) и следствие для неприводимого P
         (`meanDigit_digit_sum_eq_zero`); `gcd(P,B) = 1` автоматичен при
         deg B < deg P (`isCoprime_of_irreducible_of_degree_lt`);
    §D4. Примеры: база `B = X+1 ≠ X` над ℚ (Φ₃, T = 6) и база `B = X`
         над F₅ (M = X²−X+1 = Φ₆, T = 6);
    §D5. Мост к пилоту: `digitSum` и `S = K(1)` при `B = X`.

  Численная проверка расширения (Python): 1308 случайных пар (B, M) над F₃
  с deg M > 0, gcd(M,B) = 1, T = ord_M(B) ≤ 200: каноническая длина ≤ T,
  младшая цифра ≠ 0, сумма цифр = 0 при gcd(M, B(B−1)) = 1 — нарушений нет;
  контрпример к «ровно T ненулевых цифр» без deg M > 0: M = 1, B = X, T = 1,
  K = X − 1 (две цифры).
  ВНИМАНИЕ (честность): «ровно T цифр с ненулевой старшей» неверно и при
  deg M > 0 (M = X²−X+1, B = X, T = 6: K = X⁴+X³−X−1 — 5 цифр).
-/
import Mathlib

open Polynomial Finset

namespace RudnickFq

variable {F : Type*} [Field F]

/-! ## Период базы B по модулю M -/

/-- `T` — период базы `B` по модулю `M`: `M ∣ B^T − 1`. -/
def IsPeriod (M B : Polynomial F) (T : ℕ) : Prop := M ∣ B ^ T - 1

/-- `T` — минимальный (фундаментальный) период базы `B` по модулю `M`:
`M ∣ B^T − 1` и никакое меньшее положительное `T'` не даёт `M ∣ B^T' − 1`. -/
def IsFundamentalPeriod (M B : Polynomial F) (T : ℕ) : Prop :=
  IsPeriod M B T ∧ ∀ T' : ℕ, 0 < T' → T' < T → ¬ IsPeriod M B T'

/-- Фундаментальный период является периодом. -/
theorem IsFundamentalPeriod.isPeriod {M B : Polynomial F} {T : ℕ}
    (h : IsFundamentalPeriod M B T) : IsPeriod M B T := h.1

/-- Минимальность фундаментального периода: любой положительный период не меньше. -/
theorem IsFundamentalPeriod.le_of_isPeriod {M B : Polynomial F} {T : ℕ}
    (h : IsFundamentalPeriod M B T) {T' : ℕ} (h' : IsPeriod M B T') (hpos : 0 < T') :
    T ≤ T' := by
  by_contra hle
  exact (h.2 T' hpos (lt_of_not_ge hle)) h'

/-! ## Элементарные леммы о делимости -/

/-- `(B − 1) ∣ (B^T − 1)` в `F[X]`: `B^T − 1 = (B − 1)·Σ_{i<T} B^i`
(геометрическая сумма). -/
theorem sub_one_dvd_pow_sub_one (B : Polynomial F) (T : ℕ) :
    B - 1 ∣ B ^ T - 1 :=
  ⟨∑ i ∈ range T, B ^ i, (mul_geom_sum B T).symm⟩

/-- Сумма многочленов степени `< d` имеет степень `< d` (для `d ≠ ⊥`). -/
theorem degree_sum_lt {ι : Type*} {s : Finset ι} {f : ι → Polynomial F}
    {d : WithBot ℕ} (hd : ⊥ < d) (h : ∀ i ∈ s, (f i).degree < d) :
    (∑ i ∈ s, f i).degree < d :=
  calc (∑ i ∈ s, f i).degree ≤ s.sup (fun i => (f i).degree) :=
        Polynomial.degree_sum_le s f
    _ < d := (Finset.sup_lt_iff hd).mpr h

/-- Если `p ∣ q` и `deg q < deg p`, то `q = 0`. -/
theorem eq_zero_of_dvd_of_degree_lt {p q : Polynomial F}
    (h : p ∣ q) (hdeg : q.degree < p.degree) : q = 0 := by
  by_contra hq
  exact absurd (Polynomial.degree_le_of_dvd h hq) (not_le_of_gt hdeg)

/-- Из `gcd(M, B·(B−1)) = 1` следует `gcd(M, B−1) = 1`. -/
theorem isCoprime_of_isCoprime_mul_right {R : Type*} [CommSemiring R]
    {a b c : R} (h : IsCoprime a (b * c)) : IsCoprime a c := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨x, y * b, by rw [mul_assoc]; exact hxy⟩

/-! ## Ядро: сравнение K ≡ S (mod B−1) и лемма Евклида -/

/-- Ключевой шаг: если `B^T − 1 = M·K` и `gcd(M, B−1) = 1`, то `(B−1) ∣ K`.
Здесь используются `(B−1) ∣ B^T − 1` и лемма Евклида для взаимно простых. -/
theorem dvd_of_pow_sub_one_eq_mul {B M K : Polynomial F} {T : ℕ}
    (h : B ^ T - 1 = M * K) (hcop : IsCoprime M (B - 1)) :
    B - 1 ∣ K := by
  have h1 : B - 1 ∣ M * K := by
    rw [← h]
    exact sub_one_dvd_pow_sub_one B T
  exact (hcop.symm).dvd_of_dvd_mul_left h1

/-- Сравнение `K ≡ S (mod B−1)`: если `K = Σ_{i<T} c_i·B^i`, то `(B−1)` делит
`K − Σ_{i<T} c_i` (все `B^i ≡ 1` по модулю `B−1`). -/
theorem dvd_sub_digit_sum {B K : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (hK : K = ∑ i ∈ range T, c i * B ^ i) :
    B - 1 ∣ K - ∑ i ∈ range T, c i := by
  rw [hK, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i _ => ?_)
  have h2 : c i * B ^ i - c i = c i * (B ^ i - 1) := by ring
  rw [h2]
  exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one B i) (c i)

/-- Следствие: при гипотезах теоремы сумма цифр `S = Σ_{i<T} c_i` делится на `B−1`. -/
theorem dvd_digit_sum {B M K : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (h : B ^ T - 1 = M * K) (hcop : IsCoprime M (B - 1))
    (hK : K = ∑ i ∈ range T, c i * B ^ i) :
    B - 1 ∣ ∑ i ∈ range T, c i := by
  have h1 : B - 1 ∣ K := dvd_of_pow_sub_one_eq_mul h hcop
  have h2 : B - 1 ∣ K - ∑ i ∈ range T, c i := dvd_sub_digit_sum hK
  have h3 : ∑ i ∈ range T, c i = K - (K - ∑ i ∈ range T, c i) := by ring
  rw [h3]
  exact dvd_sub h1 h2

/-- Абстрактная форма ключевого инварианта: если `B^T − 1 = M·K`,
`gcd(M, B−1) = 1`, `K ≡ S (mod B−1)` и `deg S < deg(B−1)`, то `S = 0`. -/
theorem eq_zero_of_congruent_digit_sum {B M K S : Polynomial F} {T : ℕ}
    (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B - 1))
    (hcong : B - 1 ∣ K - S) (hdeg : S.degree < (B - 1).degree) :
    S = 0 := by
  have h1 : B - 1 ∣ K := dvd_of_pow_sub_one_eq_mul hT hcop
  have h2 : B - 1 ∣ S := by
    have : S = K - (K - S) := by ring
    rw [this]
    exact dvd_sub h1 hcong
  exact eq_zero_of_dvd_of_degree_lt h2 hdeg

/-! ## Theorem 1 Ру́дника -/

/-- **Theorem 1 (Rudnick, arXiv:2108.10142), общая база `B`.**

Пусть `F` — поле, `B, M, K ∈ F[X]`, `deg B > 0`, `B^T − 1 = M·K`,
`gcd(M, B−1) = 1`, и `K = Σ_{i<T} c_i·B^i` — базовое `B`-разложение `K`
с цифрами `deg c_i < deg B`. Тогда сумма цифр `S = Σ_{i<T} c_i` равна нулю. -/
theorem digit_sum_eq_zero {B M K : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (hB : 0 < B.degree)
    (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B - 1))
    (hK : K = ∑ i ∈ range T, c i * B ^ i)
    (hdeg : ∀ i ∈ range T, (c i).degree < B.degree) :
    ∑ i ∈ range T, c i = 0 := by
  have hdiv : B - 1 ∣ ∑ i ∈ range T, c i := dvd_digit_sum hT hcop hK
  have hsum : (∑ i ∈ range T, c i).degree < B.degree :=
    degree_sum_lt (lt_of_le_of_lt bot_le hB) hdeg
  have hsub : (B - 1).degree = B.degree := by
    apply Polynomial.degree_sub_eq_left_of_degree_lt
    rw [Polynomial.degree_one]
    exact hB
  rw [← hsub] at hsum
  exact eq_zero_of_dvd_of_degree_lt hdiv hsum

/-- **Theorem 1 Ру́дника** в форме гипотезы статьи `gcd(M, B·(B−1)) = 1`. -/
theorem digit_sum_eq_zero_gcd {B M K : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (hB : 0 < B.degree)
    (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B * (B - 1)))
    (hK : K = ∑ i ∈ range T, c i * B ^ i)
    (hdeg : ∀ i ∈ range T, (c i).degree < B.degree) :
    ∑ i ∈ range T, c i = 0 :=
  digit_sum_eq_zero hB hT (isCoprime_of_isCoprime_mul_right hcop) hK hdeg

/-- **Theorem 1 Ру́дника** в «делимой» форме: `K = (B^T − 1)/M`,
где `M ∣ B^T − 1`, `M ≠ 0` (для `Polynomial F` как евклидова кольца). -/
theorem digit_sum_eq_zero_div {B M : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (hB : 0 < B.degree)
    (hM : M ∣ B ^ T - 1) (hM0 : M ≠ 0) (hcop : IsCoprime M (B - 1))
    (hK : (B ^ T - 1) / M = ∑ i ∈ range T, c i * B ^ i)
    (hdeg : ∀ i ∈ range T, (c i).degree < B.degree) :
    ∑ i ∈ range T, c i = 0 :=
  digit_sum_eq_zero hB (EuclideanDomain.mul_div_cancel' hM0 hM).symm hcop hK hdeg

/-- Бонус: половина гипотезы `gcd(M, B(B−1)) = 1` автоматична —
из `M ∣ B^T − 1` при `T > 0` следует `gcd(M, B) = 1`. -/
theorem isCoprime_of_dvd_pow_sub_one {B M : Polynomial F} {T : ℕ}
    (hT : M ∣ B ^ T - 1) (hTpos : 0 < T) : IsCoprime M B := by
  obtain ⟨K, hK⟩ := hT
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hTpos)
  have hK' : B ^ (n + 1) - 1 = M * K := hK
  refine ⟨-K, B ^ n, ?_⟩
  calc (-K) * M + B ^ n * B = B ^ (n + 1) - M * K := by rw [← pow_succ]; ring
    _ = 1 := by rw [← hK']; ring

/-! ## База `B = X`: редукция mod (X−1) — подстановка x = 1 -/

/-- Оценка в точке `x = 1` зануляется на `(X − 1)`. -/
theorem eval_one_eq_zero_of_dvd_X_sub_one {P : Polynomial F} (h : X - 1 ∣ P) :
    P.eval 1 = 0 := by
  obtain ⟨Q, rfl⟩ := h
  simp

/-- Для базы `B = X` сумма цифр `K` — это значение `K(1)`. -/
theorem eval_one_eq_digit_sum {K : Polynomial F} {T : ℕ} {c : ℕ → F}
    (hK : K = ∑ i ∈ range T, C (c i) * X ^ i) :
    K.eval 1 = ∑ i ∈ range T, c i := by
  rw [hK, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => by simp)

/-- **Theorem 1 Ру́дника для базы `B = X`** (стандартный случай `F_q[x]`,
цифры — константы). Здесь `gcd(M, X−1) = 1`; `(X−1) ∣ K` из леммы Евклида,
и `S = K(1) = 0` — без аргумента степени. -/
theorem digit_sum_eq_zero_base_X {M K : Polynomial F} {T : ℕ} {c : ℕ → F}
    (hT : X ^ T - 1 = M * K) (hcop : IsCoprime M (X - 1))
    (hK : K = ∑ i ∈ range T, C (c i) * X ^ i) :
    ∑ i ∈ range T, c i = 0 := by
  have hdiv : X - 1 ∣ K := dvd_of_pow_sub_one_eq_mul hT hcop
  have hzero : K.eval 1 = 0 := eval_one_eq_zero_of_dvd_X_sub_one hdiv
  rw [eval_one_eq_digit_sum hK] at hzero
  exact hzero

/-- **Theorem 1 Ру́дника для базы `B = X`** в форме гипотезы статьи
`gcd(M, X·(X−1)) = 1`. -/
theorem digit_sum_eq_zero_base_X_gcd {M K : Polynomial F} {T : ℕ} {c : ℕ → F}
    (hT : X ^ T - 1 = M * K) (hcop : IsCoprime M (X * (X - 1)))
    (hK : K = ∑ i ∈ range T, C (c i) * X ^ i) :
    ∑ i ∈ range T, c i = 0 :=
  digit_sum_eq_zero_base_X hT (isCoprime_of_isCoprime_mul_right hcop) hK

/-! ## Сквозной контрольный пример (нетривиальная отмена цифр) -/

/-- ℚ[x], база `B = X`, `M = X² − X + 1 = Φ₆`: период `T = 6`
(так как `X⁶ − 1 = M·(X⁴+X³−X−1)`), `gcd(M, X−1) = 1` (Безу: `1 = M − X·(X−1)`),
`K = (X⁶−1)/M = X⁴+X³−X−1` с цифрами `−1, −1, 0, 1, 1, 0`;
сумма цифр `−1 − 1 + 0 + 1 + 1 + 0 = 0`. Все гипотезы теоремы доказаны. -/
example : (∑ i ∈ range 6, (fun i : ℕ =>
    if i = 0 then (-1 : ℚ) else if i = 1 then -1 else if i = 2 then 0
    else if i = 3 then 1 else if i = 4 then 1 else 0) i) = 0 := by
  refine digit_sum_eq_zero_base_X (F := ℚ)
    (M := X ^ 2 - X + 1) (K := X ^ 4 + X ^ 3 - X - 1) (T := 6)
    (c := fun i : ℕ =>
      if i = 0 then (-1 : ℚ) else if i = 1 then -1 else if i = 2 then 0
      else if i = 3 then 1 else if i = 4 then 1 else 0) ?_ ?_ ?_
  · ring
  · refine ⟨(1 : Polynomial ℚ), -(X), ?_⟩
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    ring

/-! ## §D1. B-адическое разложение: существование цифр -/

/-- Тождество деления с остатком в `F[X]`: `K = (K / B)·B + K mod B`. -/
theorem div_mul_add_mod (B K : Polynomial F) : K / B * B + K % B = K := by
  simpa [mul_comm] using EuclideanDomain.div_add_mod K B

/-- **B-адическое разложение с запасом `T` цифр.**
Если `deg K < T·deg B`, то существуют цифры `c_0, …, c_{T−1}` базовой `B`
с `deg c_i < deg B` и `K = Σ_{i<T} c_i·B^i`. Индукция по `T`; шаг — деление
`K` на `B` с остатком: `K = (K/B)·B + K%B`, к частному применяется
индукционное предположение (его степень меньше). -/
theorem exists_expansion_of_natDegree_lt (B : Polynomial F) (hB : 0 < B.degree) :
    ∀ (T : ℕ) (K : Polynomial F), K.natDegree < T * B.natDegree →
      ∃ c : ℕ → Polynomial F, K = ∑ i ∈ range T, c i * B ^ i ∧
        ∀ i ∈ range T, (c i).degree < B.degree := by
  intro T
  induction T with
  | zero =>
      intro K hK
      exact absurd hK (by rw [Nat.zero_mul]; exact Nat.not_lt_zero K.natDegree)
  | succ n ih =>
      intro K hK
      have hB0 : B ≠ 0 := fun h => by simp [h] at hB
      have hr : (K % B).degree < B.degree := Polynomial.degree_mod_lt K hB0
      by_cases hq : K / B = 0
      · have hKr : K = K % B := by
          have h := EuclideanDomain.div_add_mod K B
          rw [hq, mul_zero, zero_add] at h
          exact h.symm
        refine ⟨fun i => if i = 0 then K else 0, ?_, ?_⟩
        · rw [Finset.sum_range_succ']
          have h1 : ∀ k ∈ range n,
              (if k + 1 = 0 then K else (0 : Polynomial F)) * B ^ (k + 1) = 0 := by
            intro k _
            by_cases hk : k + 1 = 0
            · exfalso; omega
            · rw [if_neg hk, zero_mul]
          rw [Finset.sum_eq_zero h1, zero_add, pow_zero, mul_one]
          change K = (if (0 : ℕ) = 0 then K else (0 : Polynomial F))
          rfl
        · intro i hi
          rcases i with _ | j
          · change K.degree < B.degree
            rw [hKr]
            exact hr
          · have hz : (if j + 1 = 0 then K else (0 : Polynomial F)).degree < B.degree := by
              rw [if_neg (Nat.succ_ne_zero j), Polynomial.degree_zero]
              exact lt_of_le_of_lt bot_le hB
            simpa using hz
      · have hrlt : (K % B).degree < (K / B * B).degree := by
          have h1 : (K % B).degree < (((B.natDegree : ℕ)) : WithBot ℕ) := by
            simpa [Polynomial.degree_eq_natDegree hB0] using hr
          have h2 : ((B.natDegree : ℕ) : WithBot ℕ) ≤
              (((K / B).natDegree + B.natDegree : ℕ) : WithBot ℕ) :=
            WithBot.coe_le_coe.mpr (Nat.le_add_left B.natDegree (K / B).natDegree)
          have h3 : (((K / B).natDegree + B.natDegree : ℕ) : WithBot ℕ) =
              (K / B * B).degree := by
            rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hq,
              Polynomial.degree_eq_natDegree hB0]
            exact (WithBot.coe_add _ _).symm
          have hmid : (K % B).degree <
              (((K / B).natDegree + B.natDegree : ℕ) : WithBot ℕ) :=
            lt_of_lt_of_le h1 h2
          rwa [h3] at hmid
        have hnd : K.natDegree = (K / B).natDegree + B.natDegree := by
          have h1 : (K / B * B + K % B).natDegree = (K / B * B).natDegree :=
            Polynomial.natDegree_add_eq_left_of_degree_lt hrlt
          rw [div_mul_add_mod] at h1
          rw [h1, Polynomial.natDegree_mul hq hB0]
        have hqnd : (K / B).natDegree < n * B.natDegree := by
          have h' : (K / B).natDegree + B.natDegree <
              n * B.natDegree + B.natDegree := by
            calc (K / B).natDegree + B.natDegree = K.natDegree := hnd.symm
              _ < (n + 1) * B.natDegree := hK
              _ = n * B.natDegree + B.natDegree := Nat.succ_mul n B.natDegree
          exact Nat.lt_of_add_lt_add_right h'
        obtain ⟨c', hsum, hdeg'⟩ := ih (K / B) hqnd
        let c : ℕ → Polynomial F := fun i => if i = 0 then K % B else c' (i - 1)
        have hc0 : c 0 = K % B := by simp [c]
        have hc_succ : ∀ j, c (j + 1) = c' j := by
          intro j
          simp [c]
        refine ⟨c, ?_, ?_⟩
        · have hsum_c : ∑ i ∈ range (n + 1), c i * B ^ i =
              (∑ j ∈ range n, c' j * B ^ j) * B + K % B := by
            rw [Finset.sum_range_succ']
            have hs : ∑ k ∈ range n, c (k + 1) * B ^ (k + 1) =
                ∑ k ∈ range n, c' k * B ^ (k + 1) :=
              Finset.sum_congr rfl (fun k _ => by rw [hc_succ k])
            rw [hs, hc0, pow_zero, mul_one]
            rw [show (∑ j ∈ range n, c' j * B ^ (j + 1)) =
                (∑ j ∈ range n, c' j * B ^ j) * B from by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun j _ => by rw [pow_succ']; ring)]
          rw [hsum_c, ← hsum]
          exact (div_mul_add_mod B K).symm
        · intro i hi
          rcases i with _ | j
          · rw [hc0]
            exact hr
          · rw [hc_succ j]
            exact hdeg' j (Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hi
              omega))

/-- **Существование B-адического разложения** (без априорной оценки `T`):
для любого `K` есть цифры с `deg c_i < deg B`. Берём `T = deg K + 1`. -/
theorem exists_base_expansion (B : Polynomial F) (hB : 0 < B.degree) (K : Polynomial F) :
    ∃ (T : ℕ) (c : ℕ → Polynomial F),
      K = ∑ i ∈ range T, c i * B ^ i ∧ ∀ i ∈ range T, (c i).degree < B.degree := by
  refine ⟨K.natDegree + 1, ?_⟩
  refine exists_expansion_of_natDegree_lt B hB (K.natDegree + 1) K ?_
  have hBnat : 0 < B.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hB
  exact lt_of_lt_of_le (Nat.lt_succ_self K.natDegree)
    (Nat.le_mul_of_pos_right (K.natDegree + 1) hBnat)

/-! ## §D2. Число цифр периода и младшая цифра -/

/-- **Число позиций блока повторения.** Если `M ∣ B^T − 1`, `M` не константа
(`deg M > 0`) и `T > 0`, то `K = (B^T − 1)/M` разлагается по базе `B`
не более чем в `T` цифр: `deg K < T·deg B`. Ведущие цифры могут быть нулями
(«ровно `T` ненулевых цифр» неверно: `M = X²−X+1`, `B = X`, `T = 6`,
`K = X⁴+X³−X−1` — 5 цифр). -/
theorem exists_repetend_digits {B M : Polynomial F} (hB : 0 < B.degree)
    {T : ℕ} (hT : 0 < T) (hM : 0 < M.degree) (hdiv : M ∣ B ^ T - 1) :
    ∃ c : ℕ → Polynomial F,
      (B ^ T - 1) / M = ∑ i ∈ range T, c i * B ^ i ∧
      ∀ i ∈ range T, (c i).degree < B.degree := by
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  have hBnat : 0 < B.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hB
  have hM0 : M ≠ 0 := fun h => by simp [h] at hM
  have hMK : B ^ T - 1 = M * ((B ^ T - 1) / M) :=
    (EuclideanDomain.mul_div_cancel' hM0 hdiv).symm
  have hTnd : (B ^ T - 1).natDegree = T * B.natDegree := by
    have hdeg1 : (-1 : Polynomial F).degree < (B ^ T).degree := by
      have h0 : (-1 : Polynomial F).degree = (0 : WithBot ℕ) := by
        rw [Polynomial.degree_neg, Polynomial.degree_one]
      rw [h0, Polynomial.degree_eq_natDegree (pow_ne_zero T hB0),
        Polynomial.natDegree_pow]
      exact_mod_cast Nat.mul_pos hT hBnat
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg1,
      Polynomial.natDegree_pow]
  have hK0 : (B ^ T - 1) / M ≠ 0 := by
    intro h
    have hz : (B ^ T - 1).natDegree = 0 := by
      rw [hMK, h, mul_zero]
      simp
    rw [hTnd] at hz
    exact absurd hz (Nat.ne_of_gt (Nat.mul_pos hT hBnat))
  have hlt : ((B ^ T - 1) / M).natDegree < T * B.natDegree := by
    have hmul : M.natDegree + ((B ^ T - 1) / M).natDegree = T * B.natDegree := by
      rw [← Polynomial.natDegree_mul hM0 hK0, ← hMK]
      exact hTnd
    have hMpos : 0 < M.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hM
    omega
  exact exists_expansion_of_natDegree_lt B hB T _ hlt

/-- **Младшая цифра не ноль.** Если `B^T − 1 = M·K` и `T > 0`, то `B ∤ K`:
в любом разложении `K` по базе `B` младшая цифра `c_0 = K mod B` отлична
от нуля (в частности, последняя цифра блока повторения не ноль). -/
theorem not_dvd_of_period {B M K : Polynomial F} {T : ℕ}
    (hB : 0 < B.degree) (hT : 0 < T) (hMK : B ^ T - 1 = M * K) : ¬ B ∣ K := by
  intro hdvd
  have hBT : B ∣ B ^ T := ⟨B ^ (T - 1), by
    calc B ^ T = B ^ ((T - 1) + 1) := by
          conv_lhs => rw [show T = (T - 1) + 1 from by omega]
      _ = B * B ^ (T - 1) := by rw [pow_succ']⟩
  have h1 : B ∣ B ^ T - 1 := by
    rw [hMK]
    exact dvd_mul_of_dvd_right hdvd M
  have h2 : B ∣ (1 : Polynomial F) := by
    have h := dvd_sub hBT h1
    have heq : B ^ T - (B ^ T - 1) = (1 : Polynomial F) := by ring
    rwa [heq] at h
  have hle := Polynomial.degree_le_of_dvd h2 (one_ne_zero (α := Polynomial F))
  rw [Polynomial.degree_one] at hle
  exact absurd hle (not_le_of_gt hB)

/-- Следствие: младшая цифра `c 0` разложения `K` отлична от нуля. -/
theorem bottom_digit_ne_zero {B M K : Polynomial F} {T : ℕ} {c : ℕ → Polynomial F}
    (hB : 0 < B.degree) (hT : 0 < T) (hMK : B ^ T - 1 = M * K)
    (hK : K = ∑ i ∈ range T, c i * B ^ i) : c 0 ≠ 0 := by
  intro hc0
  refine not_dvd_of_period hB hT hMK
    ⟨∑ i ∈ range (T - 1), c (i + 1) * B ^ i, ?_⟩
  have hsplit : ∑ i ∈ range T, c i * B ^ i =
      B * ∑ i ∈ range (T - 1), c (i + 1) * B ^ i := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos hT]
    rw [Finset.sum_range_succ', hc0, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ']; ring)
  rw [hK, hsplit]

/-! ## §D3. Средняя цифра и следствие для неприводимого `P` -/

/-- Средняя цифра: сумма цифр, умноженная на скаляр `(T : F)⁻¹`
(для неприводимого `P` длины `T = |P| − 1` деление корректно: `|P| − 1 ≡ −1
(mod p) ≠ 0` в `F_q`). Ноль суммы цифр влечёт ноль средней цифры. -/
noncomputable def meanDigit (T : ℕ) (S : Polynomial F) : Polynomial F :=
  C ((T : F)⁻¹) * S

/-- Средняя цифра нулевой суммы цифр равна нулю. -/
theorem meanDigit_eq_zero {T : ℕ} {S : Polynomial F} (hS : S = 0) :
    meanDigit T S = 0 := by
  simp [meanDigit, hS]

/-- **Следствие для неприводимого `P`** (журнальная форма: Chakraborty–
Krishnamoorthy, PJM 319 (2022), Thm 5). При `gcd(P, B·(B−1)) = 1` сумма цифр
полного периода нулевая, значит и средняя цифра `A_B(P) = S/T` равна нулю
— «смещения нет никогда». -/
theorem meanDigit_digit_sum_eq_zero {B P K : Polynomial F} {T : ℕ}
    {c : ℕ → Polynomial F}
    (hB : 0 < B.degree) (hT : B ^ T - 1 = P * K) (hcop : IsCoprime P (B * (B - 1)))
    (hK : K = ∑ i ∈ range T, c i * B ^ i)
    (hdeg : ∀ i ∈ range T, (c i).degree < B.degree) :
    meanDigit T (∑ i ∈ range T, c i) = 0 :=
  meanDigit_eq_zero (digit_sum_eq_zero_gcd hB hT hcop hK hdeg)

/-- Для неприводимого `P` при `deg B < deg P` условие `gcd(P, B) = 1`
автоматично: общий делитель делит `P`, а `P` неприводим и не делит `B` по степени. -/
theorem isCoprime_of_irreducible_of_degree_lt {P B : Polynomial F}
    (hP : Irreducible P) (hdeg : B.degree < P.degree) (hB : B ≠ 0) : IsCoprime P B := by
  refine (IsRelPrime.isCoprime ?_)
  intro d hdP hdB
  obtain ⟨a, ha⟩ := hdP
  rcases hP.isUnit_or_isUnit ha with hunit | hunit
  · exact hunit
  · exfalso
    have hPdvd : P ∣ d := by
      refine ⟨↑hunit.unit⁻¹, ?_⟩
      calc d = d * (a * ↑hunit.unit⁻¹) := by rw [hunit.mul_val_inv, mul_one]
        _ = (d * a) * ↑hunit.unit⁻¹ := by ring
        _ = P * ↑hunit.unit⁻¹ := by rw [← ha]
    have hPB : P ∣ B := hPdvd.trans hdB
    have hle := Polynomial.degree_le_of_dvd hPB hB
    exact absurd (lt_of_le_of_lt hle hdeg) (lt_irrefl _)

/-- Версия Theorem 1 со «скалярными» (константными) цифрами: сумма значений
цифр равна нулю. Удобна для примеров и для базы `B = X`. -/
theorem digit_sum_eq_zero_of_const_digits {B M K : Polynomial F} {T : ℕ} {a : ℕ → F}
    (hB : 0 < B.degree) (hT : B ^ T - 1 = M * K) (hcop : IsCoprime M (B - 1))
    (hK : K = ∑ i ∈ range T, C (a i) * B ^ i) :
    ∑ i ∈ range T, a i = 0 := by
  have h := digit_sum_eq_zero hB hT hcop hK
    (fun i _ => lt_of_le_of_lt Polynomial.degree_C_le hB)
  have h0 := congrArg (fun p : Polynomial F => p.coeff 0) h
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h0
  simpa using h0

/-- Покомпонентная форма: если сумма цифр равна нулю, то и сумма коэффициентов
при каждой степени `x^k` равна нулю (в частности, средний коэффициент нулевой). -/
theorem coeff_digit_sum_eq_zero {T : ℕ} {c : ℕ → Polynomial F}
    (h : ∑ i ∈ range T, c i = 0) (k : ℕ) :
    ∑ i ∈ range T, (c i).coeff k = 0 := by
  have hc := Polynomial.finsetSum_coeff (range T) c k
  rw [h, Polynomial.coeff_zero] at hc
  exact hc.symm

/-! ## §D4. Примеры: нетривиальные базы -/

/-- Пример с базой `B = X + 1 ≠ X` над ℚ: `M = X² + X + 1`, период `T = 6`
(минимальный: `(X+1)^k − 1` не делится на `M` при `k < 6`), `gcd(M, B−1) = 1`
(Безу: `1 = M − (X+1)·(B−1)`), `K = X⁴ + 5X³ + 9X² + 6X`, цифры
`−1, −1, 0, 1, 1, 0`, сумма `0`. -/
example : (∑ i ∈ range 6, (fun i : ℕ =>
    if i = 0 then (-1 : ℚ) else if i = 1 then -1 else if i = 2 then 0
    else if i = 3 then 1 else if i = 4 then 1 else 0) i) = 0 := by
  have hB : 0 < (X + 1 : Polynomial ℚ).degree := by
    have h : (X + 1 : Polynomial ℚ) = X + C (1 : ℚ) := by simp
    rw [h, Polynomial.degree_X_add_C]
    norm_num
  refine digit_sum_eq_zero_of_const_digits (F := ℚ)
    (B := X + 1) (M := X ^ 2 + X + 1) (K := X ^ 4 + 5 * X ^ 3 + 9 * X ^ 2 + 6 * X)
    (T := 6)
    (a := fun i : ℕ => if i = 0 then (-1 : ℚ) else if i = 1 then -1 else if i = 2 then 0
      else if i = 3 then 1 else if i = 4 then 1 else 0) hB ?_ ?_ ?_
  · ring
  · refine ⟨(1 : Polynomial ℚ), -(X + 1), ?_⟩
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    ring

set_option maxHeartbeats 4000000 in
/-- Пример в характеристике 5: база `B = X`, `M = X² − X + 1 = Φ₆`
(`gcd(M, X(X−1)) = 1` в `F₅`), `T = 6`, `K = X⁴ + X³ − X − 1`, цифры
`−1, −1, 0, 1, 1, 0`, сумма `0`. Все тождества «целые» (характеристика
не используется), но поле имеет положительную характеристику. -/
example : (∑ i ∈ range 6, (fun i : ℕ =>
    if i = 0 then (-1 : ZMod 5) else if i = 1 then -1 else if i = 2 then 0
    else if i = 3 then 1 else if i = 4 then 1 else 0) i) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine digit_sum_eq_zero_base_X (F := ZMod 5) (M := X ^ 2 - X + 1)
    (K := X ^ 4 + X ^ 3 - X - 1) (T := 6)
    (c := fun i : ℕ =>
      if i = 0 then (-1 : ZMod 5) else if i = 1 then -1 else if i = 2 then 0
      else if i = 3 then 1 else if i = 4 then 1 else 0) ?_ ?_ ?_
  · ring
  · refine ⟨(1 : Polynomial (ZMod 5)), -(X), ?_⟩
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    ring

/-! ## §D5. Мост к пилоту: `S_B(M) = K(1)` при `B = X` -/

/-- Сумма цифр в скалярной форме (база `B = X`, цифры — элементы `F`). -/
def digitSum (T : ℕ) (a : ℕ → F) : F := ∑ i ∈ range T, a i

/-- Для базы `B = X` сумма цифр `K` — это значение `K(1)`: мост между
`eval_one_eq_digit_sum` и определениями сумм пилота (`Σ H_k`). -/
theorem digitSum_base_X_eq_eval_one {K : Polynomial F} {T : ℕ} {a : ℕ → F}
    (hK : K = ∑ i ∈ range T, C (a i) * X ^ i) :
    digitSum T a = K.eval 1 :=
  (eval_one_eq_digit_sum hK).symm

end RudnickFq
