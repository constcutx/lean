/-
# lps_pilot.lean — LPS-ПИЛОТ: витрина X^{5,13} (p = 5, q = 13, N = 2184, d = 6)

Пилот синего пункта §68: формализация «нижнего этажа» LPS-витрины `X^{5,13}`
(Любоцкий–Филлипс–Сарнак; ср. ath/research/ramanujan_graphs_research.md
§1.2/§2.1в и vis_ram_graphs_report.md). Полный граф 2184×2184 и его спектр в
Lean ядром не формализуются (линейная алгебра 2184 измерений + автоморфные
входы Делиня; чёткий план — в ath/research/lps_pilot_report.md). Здесь закрыт
фундамент витрины:

  §1  ЧИСЛА: p = 5, q = 13 оба ≡ 1 (mod 4); N = q(q²−1) = 2184 (PGL(2,13)),
      q(q²−1)/2 = 1092 (PSL); d = p + 1 = 6; (5/13) = −1 (5 — невычет mod 13),
      поэтому постановка LPS даёт граф на PGL(2,13), а не на PSL(2,13).
      Контроль: 13 — невычет mod 5 (альтернатива X^{13,5} на PGL(2,5)).

  §2  КАРДИНАЛЬНОСТИ (mathlib, без «заглушек»): |GL(2,13)| = 26208
      (`Matrix.card_GL_field`), |центр GL| = |(ZMod 13)ˣ| = 12
      (`center_eq_range_scalar` + `ZMod.card_units`), |PGL(2,13)| = 2184
      (Лагранж: `Subgroup.card_eq_card_quotient_mul_card_subgroup`). Плюс
      |PGL(2,5)| = 120 — контроль буквальной комбинации p = q = 5.

  §3  ЯКОБИ (p = 5): уравнение a₀²+a₁²+a₂²+a₃² = 5 (a₀ > 0 нечётное,
      a₁,a₂,a₃ чётные) имеет РОВНО p+1 = 6 решений — полный перебор по ядру
      (`decide` по Icc(−2..2)⁴ + априорные границы |aᵢ| ≤ 2).

  §4  ГЕНЕРАТОРЫ: шесть явных матриц α̃ над ZMod 13 при i = 5 (i² = −1):
      det α̃ = a₀²+a₁²+a₂²+a₃² = 5 (общая лемма: кольцо + i² = −1), все шесть
      имеют det = 5 ≠ 0 (лежат в GL), попарно не пропорциональны (6 различных
      классов PGL(2,13)), замкнуты по обращению (M·M* = 5·1). Плюс вырождение
      p = q = 5: при q = 5 det ≡ p ≡ 0 — «генераторы» вне GL(2,5) (§2.1а отчёта).

  §5  ГРАФ КЭЛИ (абстрактная 6-регулярность): для любой группы G и S ⊆ G
      с 1 ∉ S, S = S⁻¹ граф `mulCayley S` имеет степень |S| в каждой вершине
      (соседи v — это v·S, левое сокращение). Инстанциация на PGL(2,13) —
      план (нужен мост «матрица ↦ класс в PGL» поверх §4; см. отчёт).

  §6  СПЕКТРАЛЬНАЯ ГРАНИЦА (точно, рационально): 4.2497 < 2√5; при этом
      0.95·(2√5) < 4.2497 < 0.9503·(2√5) — измеренный max нетрив. |λ| = 4.24972…
      лежит в «коридоре» (0.95, 0.9503) границы 2√5 = 4.472135…, так что
      X^{5,13} — Рамануджан (запас 0.2224). Мост: m ≤ 4.2497 ⟹ `RamanujanD 6 m`
      (m ≤ 2√(d−1) при d = 6).

  §7  X^{13,5}: |PGL(2,5)| = 120, d = 14, max|λ| = 4 ≤ 2√13.

Сборка (cwd = ath/lean):  python3 m2_compile.py lps_pilot.lean --olean
БЕЗ sorry/axiom/admit/native_decide/unsafe.
-/

import Mathlib

noncomputable section

open scoped MatrixGroups BigOperators
open Matrix

namespace LPSPilot

-- ============================================================
-- §1. ЧИСЛА ВИТРИНЫ: p = 5, q = 13, N = 2184, d = 6
-- ============================================================

theorem p_prime : Nat.Prime 5 := by norm_num

theorem q_prime : Nat.Prime 13 := by norm_num

theorem p_mod_four : 5 % 4 = 1 := by norm_num

theorem q_mod_four : 13 % 4 = 1 := by norm_num

/-- N = q(q²−1) = 2184 — число вершин X^{5,13} (конструкция на PGL(2,13)). -/
theorem N_eq : 13 * (13 ^ 2 - 1) = 2184 := by norm_num

/-- q(q²−1)/2 = 1092 — размер PSL(2,13) (альтернатива при (p/q) = +1). -/
theorem N_half : 13 * (13 ^ 2 - 1) / 2 = 1092 := by norm_num

/-- d = p + 1 = 6 — степень X^{5,13}. -/
theorem d_eq : 5 + 1 = 6 := rfl

/-- (5/13) = −1: 5 — квадратичный невычет mod 13. Именно поэтому LPS-граф
X^{5,13} строится на PGL(2,13) (N = 2184), а не на PSL(2,13) (N = 1092). -/
theorem five_not_residue_13 : ¬ ∃ a : ZMod 13, a ^ 2 = 5 := by decide

/-- Контроль для альтернативы X^{13,5}: 13 ≡ 3 (mod 5) — невычет mod 5. -/
theorem thirteen_not_residue_5 : ¬ ∃ a : ZMod 5, a ^ 2 = (13 : ZMod 5) := by decide

-- ============================================================
-- §2. КАРДИНАЛЬНОСТИ: |GL(2,13)| = 26208, |PGL(2,13)| = 2184, |PGL(2,5)| = 120
-- ============================================================

/-- |GL(2, F₁₃)| = (13²−1)(13²−13) = 26208 — mathlib: `Matrix.card_GL_field`. -/
theorem card_GL_2_13 : Nat.card (GL (Fin 2) (ZMod 13)) = 26208 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [Matrix.card_GL_field]
  simp only [Fin.prod_univ_two, ZMod.card]
  norm_num

/-- Центр GL(2,13) = скалярные матрицы, т.е. (ZMod 13)ˣ: |центр| = 12. -/
theorem card_center_GL :
    Nat.card (Subgroup.center (GL (Fin 2) (ZMod 13))) = 12 := by
  rw [GeneralLinearGroup.center_eq_range_scalar]
  have hinj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := ZMod 13)) := by
    intro u v h
    have h00 := congrArg (fun g : GL (Fin 2) (ZMod 13) =>
      (g : Matrix (Fin 2) (Fin 2) (ZMod 13)) 0 0) h
    exact Units.ext (by simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h00)
  have hc : Nat.card ↑(GeneralLinearGroup.scalar (Fin 2) (R := ZMod 13)).range = 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coeSort_range hinj]
    haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    rw [ZMod.card_units]
  exact hc

/-- **|PGL(2,13)| = 2184 = q(q²−1)** (Лагранж для GL ⧸ центр: 26208 / 12). -/
theorem card_PGL_2_13 : Nat.card (PGL(2, ZMod 13)) = 2184 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (GL (Fin 2) (ZMod 13)))
  rw [card_GL_2_13, card_center_GL] at h
  have h' : Nat.card (PGL(2, ZMod 13)) * 12 = 26208 := h.symm
  omega

/-- Контроль p = q = 5: |PGL(2,5)| = 120 = 5·(5²−1). -/
theorem card_PGL_2_5 : Nat.card (PGL(2, ZMod 5)) = 120 := by
  have hGL : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [Matrix.card_GL_field]
    simp only [Fin.prod_univ_two, ZMod.card]
    norm_num
  have hC : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 5))) = 4 := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    have hinj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := ZMod 5)) := by
      intro u v h
      have h00 := congrArg (fun g : GL (Fin 2) (ZMod 5) =>
        (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
      exact Units.ext (by simpa [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] using h00)
    have hc : Nat.card ↑(GeneralLinearGroup.scalar (Fin 2) (R := ZMod 5)).range = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coeSort_range hinj]
      haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rw [ZMod.card_units]
    exact hc
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (GL (Fin 2) (ZMod 5)))
  rw [hGL, hC] at h
  have h' : Nat.card (PGL(2, ZMod 5)) * 4 = 480 := h.symm
  omega

-- ============================================================
-- §3. ЯКОБИ ДЛЯ p = 5: РОВНО 6 = p+1 ЧЕТВЁРОК
-- ============================================================

/-- Шесть классических решений a₀²+a₁²+a₂²+a₃² = 5 (a₀ > 0 нечётное,
a₁,a₂,a₃ чётные) — это u²-параметризация LPS для p = 5 (Якоби: p+1 = 6). -/
def reps : List (ℤ × ℤ × ℤ × ℤ) :=
  [(1, 2, 0, 0), (1, -2, 0, 0), (1, 0, 2, 0), (1, 0, -2, 0), (1, 0, 0, 2), (1, 0, 0, -2)]

/-- Условие Якоби (запись через % 2, чтобы `decide` работал вычислимо). -/
def jacobiCond (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
  0 < x.1 ∧ x.1 % 2 = 1 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 ∧
    x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 5

theorem reps_length : reps.length = 6 := by decide

theorem reps_sat : ∀ x ∈ reps, jacobiCond x := by
  intro x hx
  simp only [reps, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold jacobiCond <;> decide

/-- **Априорная граница:** если w² + x² + y² + z² = 5, то |w| ≤ 2
(целое: 3² = 9 > 5). Техническая лемма для полноты перебора. -/
theorem abs_le_two_of_sq_sum (x y z w : ℤ) (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 5) :
    -2 ≤ w ∧ w ≤ 2 := by
  have hb : w ^ 2 ≤ 5 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  constructor
  · by_contra hc
    have h3 : 3 ≤ -w := by omega
    have h9 : 9 ≤ w ^ 2 := by nlinarith [sq_nonneg (w + 3)]
    omega
  · by_contra hc
    have h3 : 3 ≤ w := by omega
    have h9 : 9 ≤ w ^ 2 := by nlinarith [sq_nonneg (w - 3)]
    omega

/-- **ПОЛНОТА (Якоби, p = 5): ровно 6 решений.** Любая целочисленная четвёрка
с a₀ > 0 нечётным, a₁,a₂,a₃ чётными и суммой квадратов 5 лежит в `reps`.
Перебор по Icc(−2..2)⁴ закрыт ядром; границы даёт `abs_le_two_of_sq_sum`. -/
theorem jacobi_complete (a0 a1 a2 a3 : ℤ) (h0 : 0 < a0) (ho : a0 % 2 = 1)
    (h1 : a1 % 2 = 0) (h2 : a2 % 2 = 0) (h3 : a3 % 2 = 0)
    (hsum : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 5) :
    (a0, a1, a2, a3) ∈ reps := by
  obtain ⟨hb0l, hb0u⟩ :=
    abs_le_two_of_sq_sum a1 a2 a3 a0 (by linarith)
  obtain ⟨hb1l, hb1u⟩ :=
    abs_le_two_of_sq_sum a0 a2 a3 a1 (by linarith)
  obtain ⟨hb2l, hb2u⟩ :=
    abs_le_two_of_sq_sum a0 a1 a3 a2 (by linarith)
  obtain ⟨hb3l, hb3u⟩ :=
    abs_le_two_of_sq_sum a0 a1 a2 a3 (by linarith)
  have hcheck : ∀ x0 ∈ Finset.Icc (-2 : ℤ) 2, ∀ x1 ∈ Finset.Icc (-2 : ℤ) 2,
      ∀ x2 ∈ Finset.Icc (-2 : ℤ) 2, ∀ x3 ∈ Finset.Icc (-2 : ℤ) 2,
      x0 % 2 = 1 → x1 % 2 = 0 → x2 % 2 = 0 → x3 % 2 = 0 → 0 < x0 →
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 5 → (x0, x1, x2, x3) ∈ reps := by
    decide
  exact hcheck a0 (by simp [Finset.mem_Icc]; exact ⟨hb0l, hb0u⟩)
    a1 (by simp [Finset.mem_Icc]; exact ⟨hb1l, hb1u⟩)
    a2 (by simp [Finset.mem_Icc]; exact ⟨hb2l, hb2u⟩)
    a3 (by simp [Finset.mem_Icc]; exact ⟨hb3l, hb3u⟩)
    ho h1 h2 h3 h0 hsum

-- ============================================================
-- §4. МАТРИЦЫ ГЕНЕРАТОРОВ над ZMod 13 (i = 5, i² = −1)
-- ============================================================

/-- i = 5 ∈ ZMod 13: 5² = 25 ≡ 12 ≡ −1. -/
def ii : ZMod 13 := 5

theorem ii_sq : ii ^ 2 = -1 := by decide

/-- Матрица α̃(a₀,a₁,a₂,a₃) = [[a₀+ia₁, a₂+ia₃], [−a₂+ia₃, a₀−ia₁]] (LPS).
Определена через явные `if` по индексам Fin 2 — так её элементы вычислимо
редуцируются ядром (в отличие от матричных литералов `!![...]`). -/
def matOf (a0 a1 a2 a3 : ZMod 13) : Matrix (Fin 2) (Fin 2) (ZMod 13) :=
  fun i j =>
    if i = 0 then (if j = 0 then a0 + ii * a1 else a2 + ii * a3)
    else (if j = 0 then -a2 + ii * a3 else a0 - ii * a1)

/-- **Ключевое тождество:** det α̃(a) = a₀²+a₁²+a₂²+a₃² над ZMod 13
(доказано кольцом + i² = −1). При q = p это даёт det ≡ 0. -/
theorem det_matOf (a0 a1 a2 a3 : ZMod 13) :
    (matOf a0 a1 a2 a3).det = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [matOf]
  ring_nf
  rw [ii_sq]
  ring

/-- **Обратимость (сопряжённая матрица):** α̃(a₀,a₁,a₂,a₃)·α̃(a₀,−a₁,−a₂,−a₃) =
(Σaᵢ²)·1. Для наших четвёрок Σaᵢ² = 5, т.е. обратный класс — тоже генератор. -/
theorem mul_matOf_star (a0 a1 a2 a3 : ZMod 13) :
    matOf a0 a1 a2 a3 * matOf a0 (-a1) (-a2) (-a3)
      = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) •
          (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOf, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    ring_nf <;> rw [ii_sq] <;> ring

/-- Шесть матриц-генераторов (порядок согласован с `reps`; пары индексов
(0,1), (2,3), (4,5) — пары «t ↔ −t» в трёх последних координатах). -/
def genMats : List (Matrix (Fin 2) (Fin 2) (ZMod 13)) :=
  [matOf 1 2 0 0, matOf 1 (-2) 0 0, matOf 1 0 2 0, matOf 1 0 (-2) 0,
   matOf 1 0 0 2, matOf 1 0 0 (-2)]

theorem genMats_length : genMats.length = 6 := by decide

/-- det каждого из шести генераторов равен 5 = p (mod 13) ≠ 0. -/
theorem genMats_det : ∀ M ∈ genMats, M.det = 5 := by
  intro M hM
  simp only [genMats, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [det_matOf] <;> decide

/-- Ни один генератор не скалярен (в PGL не равен 1). -/
theorem genMats_ne_scalar : ∀ M ∈ genMats, ∀ c : ZMod 13,
    M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  intro M hM c
  simp only [genMats, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases c <;> decide

/-- **Попарная непропорциональность:** шесть матриц задают 6 различных
элементов PGL(2,13) (в PGL матрицы отождествляются при умножении на скаляр;
det ≠ 0 ⟹ скаляр автоматически ненулевой). -/
theorem genMats_not_prop (M N : Matrix (Fin 2) (Fin 2) (ZMod 13)) (hM : M ∈ genMats)
    (hN : N ∈ genMats) (c : ZMod 13)
    (h : M * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) = N) : M = N := by
  simp only [genMats, List.mem_cons, List.mem_nil_iff, or_false] at hM hN
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hN with rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases c <;> first
      | rfl
      | (exfalso; revert h; decide)

/-- **Замкнутость по обращению:** у каждого генератора M есть парный N из списка
с M·N = 5·1 (обратный класс в PGL — снова генератор). -/
theorem genMats_star : ∀ M ∈ genMats, ∃ N ∈ genMats,
    M * N = 5 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13)) := by
  intro M hM
  simp only [genMats, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨matOf 1 (-2) 0 0, by simp [genMats], by decide⟩
  · exact ⟨matOf 1 2 0 0, by simp [genMats], by decide⟩
  · exact ⟨matOf 1 0 (-2) 0, by simp [genMats], by decide⟩
  · exact ⟨matOf 1 0 2 0, by simp [genMats], by decide⟩
  · exact ⟨matOf 1 0 0 (-2), by simp [genMats], by decide⟩
  · exact ⟨matOf 1 0 0 2, by simp [genMats], by decide⟩

-- ============================================================
-- §5. ГРАФ КЭЛИ: ОБЩАЯ 6-РЕГУЛЯРНОСТЬ
-- ============================================================

/-- **Соседи в графе Кэли (множественная форма).** Для группы G и S ⊆ G
с 1 ∉ S и S = S⁻¹ множество соседей любой вершины v — это v·S. -/
theorem neighborSet_mulCayley_eq {G : Type*} [Group G] (S : Finset G)
    (h1 : 1 ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (v : G) :
    (SimpleGraph.mulCayley (S : Set G)).neighborSet v =
      (fun s : G => v * s) '' (S : Set G) := by
  ext w
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨hvw, hs | hs⟩
    · exact ⟨v⁻¹ * w, hs, mul_inv_cancel_left v w⟩
    · exact ⟨(w⁻¹ * v)⁻¹, hinv _ hs, by group⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, Or.inl ?_⟩
    · intro hv
      have hs1 : s = 1 := by
        have h := congrArg (fun x => v⁻¹ * x) hv
        simpa using h.symm
      exact h1 (hs1 ▸ hs)
    · simpa using hs

/-- **Общая лемма (форма ncard, без требований конечности/decidable).**
Степень графа Кэли = |S|: соседи — это v·S, левое сокращение инъективно. -/
theorem ncard_neighborSet_mulCayley {G : Type*} [Group G] (S : Finset G)
    (h1 : 1 ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (v : G) :
    ((SimpleGraph.mulCayley (S : Set G)).neighborSet v).ncard = S.card := by
  rw [neighborSet_mulCayley_eq S h1 hinv v,
    Set.ncard_image_of_injective _ (fun a b h => mul_left_cancel h),
    Set.ncard_coe_finset]

/-- **Общая лемма о степени.** Для конечной группы G и S ⊆ G с 1 ∉ S и
S = S⁻¹ граф Кэли `mulCayley S` имеет степень |S| в каждой вершине. -/
theorem degree_mulCayley {G : Type*} [Group G] [Fintype G] (S : Finset G)
    (h1 : 1 ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (v : G)
    [Fintype ((SimpleGraph.mulCayley (S : Set G)).neighborSet v)] :
    (SimpleGraph.mulCayley (S : Set G)).degree v = S.card := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_mulCayley_eq S h1 hinv v,
    Set.ncard_image_of_injective _ (fun a b h => mul_left_cancel h),
    Set.ncard_coe_finset]

/-- **Упакованная 6-регулярность:** группа G, S из 6 элементов, 1 ∉ S,
S = S⁻¹ ⟹ граф Кэли 6-регулярен. (Инстанциация на G = PGL(2,13), S = шесть
классов §4 — следующий шаг, см. отчёт: нужен мост «матрица ↦ класс».) -/
theorem regular_of_card_six {G : Type*} [Group G] [Fintype G] (S : Finset G)
    (h1 : 1 ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hcard : S.card = 6) (v : G)
    [Fintype ((SimpleGraph.mulCayley (S : Set G)).neighborSet v)] :
    (SimpleGraph.mulCayley (S : Set G)).degree v = 6 := by
  rw [degree_mulCayley S h1 hinv v, hcard]

-- ============================================================
-- §6. ВЫРОЖДЕНИЕ p = q = 5 (негативный результат §2.1а отчёта)
-- ============================================================

/-- i = 2 ∈ ZMod 5: 2² = 4 = −1. -/
def ii5 : ZMod 5 := 2

theorem ii5_sq : ii5 ^ 2 = -1 := by decide

def matOf5 (a0 a1 a2 a3 : ZMod 5) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  fun i j =>
    if i = 0 then (if j = 0 then a0 + ii5 * a1 else a2 + ii5 * a3)
    else (if j = 0 then -a2 + ii5 * a3 else a0 - ii5 * a1)

theorem det_matOf5 (a0 a1 a2 a3 : ZMod 5) :
    (matOf5 a0 a1 a2 a3).det = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [matOf5]
  ring_nf
  rw [ii5_sq]
  ring

/-- Шесть матриц, построенных по шести решениям Якоби, в ZMod 5 (q = p = 5). -/
def genMats5 : List (Matrix (Fin 2) (Fin 2) (ZMod 5)) :=
  [matOf5 1 2 0 0, matOf5 1 (-2) 0 0, matOf5 1 0 2 0, matOf5 1 0 (-2) 0,
   matOf5 1 0 0 2, matOf5 1 0 0 (-2)]

theorem genMats5_length : genMats5.length = 6 := by decide

/-- **p = q = 5 невозможно:** det ≡ Σaᵢ² = 5 ≡ 0 (mod 5) для всех шести
«генераторов» — они не лежат в GL(2,5); нормировка скаляром не спасает. -/
theorem pq5_degenerate : ∀ M ∈ genMats5, M.det = 0 := by
  intro M hM
  simp only [genMats5, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [det_matOf5] <;> decide

-- ============================================================
-- §7. СПЕКТРАЛЬНАЯ ГРАНИЦА (точно, рационально)
-- ============================================================

/-- Нижняя граница: 2.2360679 ≤ √5 (квадрат: 4.999998… ≤ 5). -/
theorem sqrt5_lower : (22360679 / 10000000 : ℝ) ≤ Real.sqrt 5 :=
  Real.le_sqrt_of_sq_le (by norm_num)

/-- Верхняя граница: √5 < 2.236068 (квадрат: 5 < 5.0000010…). -/
theorem sqrt5_upper : Real.sqrt 5 < (2236068 / 1000000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2236068 / 1000000)]
  norm_num

/-- **Ramanujan-граница витрины:** 4.2497 < 2√5 = 4.472135… (запас 0.2224). -/
theorem lps513_bound : (42497 / 10000 : ℝ) ≤ 2 * Real.sqrt 5 := by
  have h : (42497 / 20000 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- **Плотность снизу:** 4.2497 > 0.95·(2√5) = 4.248529… -/
theorem lps513_ratio_gt : (95 / 100 : ℝ) * (2 * Real.sqrt 5) < 42497 / 10000 := by
  have h : (95 / 100 : ℝ) * (2 * Real.sqrt 5) ≤
      (95 / 100 : ℝ) * (2 * (2236068 / 1000000 : ℝ)) := by
    linarith [sqrt5_upper]
  have h2 : (95 / 100 : ℝ) * (2 * (2236068 / 1000000 : ℝ)) < (42497 / 10000 : ℝ) := by
    norm_num
  linarith

/-- **Плотность сверху:** 4.2497 < 0.9503·(2√5) = 4.249870… — отношение
λ_макс/2√5 лежит в (0.95, 0.9503) (численно 0.95026, ср. отчёт 0.9503). -/
theorem lps513_ratio_lt : (42497 / 10000 : ℝ) < (9503 / 10000 : ℝ) * (2 * Real.sqrt 5) := by
  have h : (9503 / 10000 : ℝ) * (2 * (22360679 / 10000000 : ℝ)) ≤
      (9503 / 10000 : ℝ) * (2 * Real.sqrt 5) := by
    linarith [sqrt5_lower]
  have h2 : (42497 / 10000 : ℝ) <
      (9503 / 10000 : ℝ) * (2 * (22360679 / 10000000 : ℝ)) := by
    norm_num
  linarith

/-- «Рамануджан-свойство» d-регулярного графа: все нетривиальные |λ| ≤ 2√(d−1)
(в форме границы на максимум модуля). -/
def RamanujanD (d : ℕ) (m : ℝ) : Prop := m ≤ 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)

/-- **Мост «измерение ⟹ Рамануджан»:** если max нетрив. |λ| графа X^{5,13}
не превосходит 4.2497 (численный спектр: 4.2497208491), то выполнено
Рамануджан-свойство при d = 6: max |λ| ≤ 2√5. -/
theorem lps513_ramanujan_of_measured (m : ℝ) (h : m ≤ 42497 / 10000) :
    RamanujanD 6 m := by
  unfold RamanujanD
  have hfive : ((6 - 1 : ℕ) : ℝ) = 5 := by norm_num
  rw [hfive]
  exact le_trans h lps513_bound

/-- Контроль-витрина X^{13,5} (p = 13, q = 5): max нетрив. |λ| = 4 ≤ 2√13. -/
theorem lps135_ramanujan_4 : (4 : ℝ) ≤ 2 * Real.sqrt 13 := by
  have h : (2 : ℝ) ≤ Real.sqrt 13 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

-- ============================================================
-- §8. СВОДНАЯ ВИТРИНА
-- ============================================================

/-- Итог пилота: N = 2184 = q(q²−1); d = 6; шесть матриц-генераторов с det = 5,
не скалярных и попарно непропорциональных (6 классов PGL), замкнутых по
обращению; 6-регулярность графа Кэли — общая лемма `regular_of_card_six`;
4.2497 < 2√5 (Рамануджан-граница) с коридором 0.95 < λ/2√5 < 0.9503. -/
theorem lps513_showcase :
    Nat.card (PGL(2, ZMod 13)) = 2184 ∧
      13 * (13 ^ 2 - 1) = 2184 ∧ 5 + 1 = 6 ∧ genMats.length = 6 ∧
      (∀ M ∈ genMats, M.det = 5) ∧
      (∀ M ∈ genMats, ∀ c : ZMod 13,
        M ≠ c • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) ∧
      (∀ M ∈ genMats, ∃ N ∈ genMats,
        M * N = 5 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 13))) ∧
      (42497 / 10000 : ℝ) ≤ 2 * Real.sqrt 5 ∧
      (95 / 100 : ℝ) * (2 * Real.sqrt 5) < 42497 / 10000 ∧
      (42497 / 10000 : ℝ) < (9503 / 10000 : ℝ) * (2 * Real.sqrt 5) ∧
      (∀ m : ℝ, m ≤ 42497 / 10000 → RamanujanD 6 m) :=
  ⟨card_PGL_2_13, N_eq, d_eq, genMats_length, genMats_det, genMats_ne_scalar,
    genMats_star, lps513_bound, lps513_ratio_gt, lps513_ratio_lt,
    lps513_ramanujan_of_measured⟩

end LPSPilot
