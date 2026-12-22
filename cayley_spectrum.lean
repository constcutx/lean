import Mathlib

-- ============================================================
-- cayley_spectrum.lean — СПЕКТР АБЕЛЕВА ГРАФА КЭЛИ = DFT ИНДИКАТОРА
-- (план LEANIFY §70 + §69 частично; агент A5 RAMANUJAN; namespace CayleySpectrum)
--
-- §70 (ЛЕММА; закрыто полностью). G = (ZMod n, +), S ⊆ G — множество
-- связности. Матрица смежности циркулянта A_{xy} = 1_S(y − x) действует на
-- функции v : ZMod n → ℂ как (A v)(x) = Σ_{s∈S} v(x + s) (`adjOp`).
-- Характеры (собственные векторы) v_j(x) = ω^{jx}, где ω = ZMod.stdAddChar 1
-- (ω = exp(2πi/n)); ДОКАЗАНО (поточечно и как равенство операторов):
--     A · v_j = λ_j • v_j,        λ_j = Σ_{s∈S} ω^{js} = connSum S j
-- (`adjOp_charFun`, `adjOp_charFun_eigen`). Более того — мост к встроенной
-- DFT из mathlib (`ZMod.dft`, аддитивный характер `ZMod.stdAddChar`):
--     λ_j = (𝓕 1_S)(−j)          (`connSum_eq_dft`, `spectrum_eq_dft`),
-- т.е. СПЕКТР АБЕЛЕВА ГРАФА КЭЛИ = ДИСКРЕТНОЕ ПРЕОБРАЗОВАНИЕ ФУРЬЕ
-- ИНДИКАТОРА S — тождество, а не аналогия (ср. RAM-GRAPHS §1.5/§2c:
-- численная сверка eig(A) ↔ FFT(1_S) для p = 17: 5.3e−15).
-- Дополнительно: λ_0 = |S| (`connSum_zero`); conj(λ_j) = λ_{−j}
-- (`connSum_conj`); для СИММЕТРИЧНОГО S (S = −S) все λ_j вещественны
-- (`connSum_symm`, `connSum_conj_eq_of_symm`, `connSum_real_of_symm`);
-- λ_{S∪(−S)}(j) = λ_j + λ_{−j} = 2Re λ_j (`connSum_symmetrize`) — это и есть
-- «характер-сумма» λ_χ = χ(a) + χ(a⁻¹) = 2Re χ(a) в аддитивной записи;
-- для пары {a,b}: λ_j·λ_{−j} = 2 + ω^{(b−a)j} + ω^{(a−b)j} (`connSum_pair_mul`)
-- — точная алгебраическая форма |λ_j|² = 2 + 2cos(2π(b−a)j/n) без тригонометрии.
--
-- §70-ВИТРИНА (n = 17). S = {10, 10⁻¹} ⊂ ZMod 17: 10·12 ≡ 1 (`S17_ten_mul`,
-- `S17_ten_inv`); S НЕ симметрично (−10 = 7 ∉ S — направленный циркулянт d = 2,
-- `S17_not_symm`); симметризация T = S ∪ (−S) = {5, 7, 10, 12}, d = 4
-- (`T17_eq`, `T17_card`). Все витрины §70 заземлены: `S17_eigen`/`T17_eigen`
-- (A·v_j = λ_j·v_j), `S17_dft`/`T17_dft` (λ_j = 𝓕1_S(−j)), `T17_real`
-- (вещественность), `T17_eq_two_re` (2Re-форма), `S17_normSq` (точная форма
-- λ_j·conj λ_j). Численные сверки — ath/research/cayley_spectrum_check.py.
--
-- §69-ВИТРИНА (p = 31; ОТРИЦАТЕЛЬНЫЙ РЕЗУЛЬТАТ — закрыто частично: точное
-- значение + нарушение границы). S = {10, 10⁻¹} ⊂ ZMod 31 (10·28 ≡ 1);
-- T = S ∪ (−S) = {3, 10, 21, 28}, d = 4 (`T31_eq`, `T31_card`).
-- ТОЧНОЕ СОБСТВЕННОЕ ЗНАЧЕНИЕ (характер j = 5, `lam31_5`):
--     λ_5 = ω^{15} + ω^{19} + ω^{12} + ω^{16}
--         = −(2cos(π/31) + 2cos(7π/31))          [ω = exp(2πi/31)],
-- потому что 2π·15/31 = π − π/31, 2π·16/31 = π + π/31, 2π·19/31 = π + 7π/31,
-- 2π·12/31 = π − 7π/31, а пары exp(i(π∓x)) дают −2cos x
-- (`exp_pair_15_16`, `exp_pair_19_12`).
-- НАРУШЕНИЕ ГРАНИЦЫ РАМАНУДЖАНА (`not_ramanujan_31`):
--     2√3 < ‖λ_5‖,   т.е. max|λ| ≥ 2cos(π/31) + 2cos(7π/31)
--         = 3.5072548921… > 3.4641016151… = 2√(d−1),
-- запас 0.0432 (численно max_{j≠0}|λ_j| реализуется ровно на j = 5, 26 —
-- см. cayley_spectrum_check.py; ср. RAM-GRAPHS §2.2: нарушения с p = 31, 61:
-- p = 61 даёт 3.910231). Нижняя граница: cos x ≥ 1 − x²/2
-- (`Real.one_sub_sq_div_two_le_cos`) + π < 3.15 (`Real.pi_lt_d2`).
-- «Характер порядка 2»: 14² ≡ 10 (mod 31), χ₂(10) = (10/31) = +1
-- (`qr_ten`); 10 = 3¹⁴, ord₃₁(10) = 15 (`ten_pow15`, `three_pow14`),
-- 3 — невычет (`nqr_three`). В МУЛЬТИПЛИКАТИВНОМ чтении (Z/31)* циркулянт
-- с S = {10,10⁻¹} даёт λ_χ = χ(10)+χ(10⁻¹) = 2Re χ(10) ≤ 2 = 2√(d−1) —
-- Рамануджан; отрицательный результат — именно про аддитивную симметризацию
-- (сверено с ath/research/ramanujan_graphs_research.md §2.2).
--
-- БЕЗ sorry/axiom/admit/native_decide/unsafe.
-- ============================================================

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate
open scoped Real

namespace CayleySpectrum

variable {n : ℕ} [NeZero n]

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- Характер-вектор (собственный вектор циркулянта): v_j(x) = ω^{jx},
где ω = ZMod.stdAddChar (1 : ZMod n), т.е. ω = exp(2πi/n). -/
def charFun (j : ZMod n) : ZMod n → ℂ := fun x => ZMod.stdAddChar (x * j)

/-- Характерная сумма (собственное значение): λ_j = Σ_{s∈S} ω^{js}. -/
def connSum (S : Finset (ZMod n)) (j : ZMod n) : ℂ :=
  ∑ s ∈ S, ZMod.stdAddChar (s * j)

/-- Оператор смежности графа Кэли на (ZMod n, +) с множеством связности S:
(A v)(x) = Σ_{s∈S} v(x + s), т.е. циркулянт A_{xy} = 1_S(y − x). -/
def adjOp (S : Finset (ZMod n)) (v : ZMod n → ℂ) : ZMod n → ℂ :=
  fun x => ∑ s ∈ S, v (x + s)

/-- Индикатор S как ℂ-функция (для DFT-моста). -/
def ind (S : Finset (ZMod n)) : ZMod n → ℂ := fun x => if x ∈ S then 1 else 0

-- ============================================================
-- §2. СОБСТВЕННЫЙ ВЕКТОР: A · v_j = λ_j • v_j
-- ============================================================

/-- Мультипликативность характера по сдвигу: v_j(x + s) = v_j(x)·v_j(s). -/
lemma charFun_add (j x s : ZMod n) : charFun j (x + s) = charFun j x * charFun j s := by
  unfold charFun
  rw [add_mul, ZMod.stdAddChar.map_add_eq_mul]

/-- ЯДРО §70 (поточечно): (A v_j)(x) = λ_j · v_j(x). Сумма сдвигов
Σ_{s∈S} v_j(x+s) распадается на v_j(x)·Σ_{s∈S} v_j(s) по charFun_add. -/
theorem adjOp_charFun (S : Finset (ZMod n)) (j x : ZMod n) :
    adjOp S (charFun j) x = connSum S j * charFun j x := by
  unfold adjOp connSum charFun
  calc ∑ s ∈ S, ZMod.stdAddChar ((x + s) * j)
      = ∑ s ∈ S, ZMod.stdAddChar (x * j) * ZMod.stdAddChar (s * j) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [add_mul, ZMod.stdAddChar.map_add_eq_mul]
    _ = ZMod.stdAddChar (x * j) * ∑ s ∈ S, ZMod.stdAddChar (s * j) :=
        (Finset.mul_sum S (fun s => ZMod.stdAddChar (s * j)) (ZMod.stdAddChar (x * j))).symm
    _ = (∑ s ∈ S, ZMod.stdAddChar (s * j)) * ZMod.stdAddChar (x * j) := by rw [mul_comm]

/-- ФИНАЛ §70 (операторная форма): A · v_j = λ_j • v_j. -/
theorem adjOp_charFun_eigen (S : Finset (ZMod n)) (j : ZMod n) :
    adjOp S (charFun j) = connSum S j • charFun j := by
  funext x
  rw [adjOp_charFun, Pi.smul_apply, smul_eq_mul]

/-- Тривиальное собственное значение: λ_0 = |S| (степень регулярного графа). -/
theorem connSum_zero (S : Finset (ZMod n)) : connSum S 0 = (S.card : ℂ) := by
  unfold connSum
  simp

-- ============================================================
-- §3. МОСТ К DFT: λ_j = (𝓕 1_S)(−j)
-- ============================================================

/-- Сумма по универсуму от if-индикатора = сумма по S. -/
theorem sum_univ_ite (S : Finset (ZMod n)) (f : ZMod n → ℂ) :
    (∑ x : ZMod n, (if x ∈ S then f x else 0)) = ∑ x ∈ S, f x := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- СПЕКТР = DFT ИНДИКАТОРА: λ_j = (𝓕 1_S)(−j), где 𝓕 — дискретное
преобразование Фурье mathlib (`ZMod.dft`) по стандартному характеру
`ZMod.stdAddChar` (аддитивная группа ZMod n). -/
theorem connSum_eq_dft (S : Finset (ZMod n)) (j : ZMod n) :
    connSum S j = ZMod.dft (ind S) (-j) := by
  rw [ZMod.dft_apply]
  rw [show (∑ x : ZMod n, ZMod.stdAddChar (-(x * -j)) • ind S x)
        = ∑ x : ZMod n, (if x ∈ S then ZMod.stdAddChar (x * j) else 0) from by
    apply Finset.sum_congr rfl
    intro x _
    unfold ind
    by_cases h : x ∈ S
    · rw [if_pos h, if_pos h, smul_eq_mul, mul_one]
      congr 1
      ring
    · rw [if_neg h, if_neg h, smul_zero]]
  rw [sum_univ_ite]
  rfl

/-- Функциональная форма моста: j ↦ λ_j есть (сдвинутая по −j) DFT индикатора. -/
theorem spectrum_eq_dft (S : Finset (ZMod n)) :
    (fun j : ZMod n => connSum S j) = fun j : ZMod n => ZMod.dft (ind S) (-j) :=
  funext (connSum_eq_dft S)

-- ============================================================
-- §4. СОПРЯЖЕНИЕ, СИММЕТРИЯ, СУММЫ ПО ОБЪЕДИНЕНИЮ
-- ============================================================

/-- conj (ω^t) = ω^{−t} (ω — корень из 1 единичного модуля; через Circle). -/
theorem conj_stdAddChar (t : ZMod n) :
    conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj]
  congr 1
  exact (AddChar.map_neg_eq_inv ZMod.toCircle t).symm

/-- Сопряжение собственного значения: conj(λ_j) = λ_{−j}. -/
theorem connSum_conj (S : Finset (ZMod n)) (j : ZMod n) :
    conj (connSum S j) = connSum S (-j) := by
  unfold connSum
  rw [map_sum (starRingEnd ℂ)]
  apply Finset.sum_congr rfl
  intro s _
  rw [conj_stdAddChar]
  congr 1
  ring

/-- Переиндексация s ↦ −s: Σ_{s∈S} ω^{(−s)j} = Σ_{t∈S.image neg} ω^{tj}. -/
theorem connSum_image_neg (S : Finset (ZMod n)) (j : ZMod n) :
    connSum (S.image (fun x => -x)) j = ∑ s ∈ S, ZMod.stdAddChar ((-s) * j) := by
  unfold connSum
  exact Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)

/-- λ_{−j} для S равен λ_j для симметризованного S.image neg. -/
theorem connSum_neg_eq (S : Finset (ZMod n)) (j : ZMod n) :
    connSum S (-j) = connSum (S.image (fun x => -x)) j := by
  rw [connSum_image_neg]
  unfold connSum
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ring

/-- СИММЕТРИЧНЫЙ S: λ_{−j} = λ_j. -/
theorem connSum_symm (S : Finset (ZMod n)) (hS : S.image (fun x => -x) = S) (j : ZMod n) :
    connSum S (-j) = connSum S j := by
  rw [connSum_neg_eq, hS]

/-- Для симметричного S собственные значения вещественны: λ_j = conj λ_j. -/
theorem connSum_conj_eq_of_symm (S : Finset (ZMod n))
    (hS : S.image (fun x => -x) = S) (j : ZMod n) : conj (connSum S j) = connSum S j := by
  rw [connSum_conj, connSum_symm S hS]

/-- Вещественность в явной форме: λ_j = (r : ℂ) для некоторого r : ℝ. -/
theorem connSum_real_of_symm (S : Finset (ZMod n)) (hS : S.image (fun x => -x) = S)
    (j : ZMod n) : ∃ r : ℝ, connSum S j = (r : ℂ) := by
  have h := connSum_conj_eq_of_symm S hS j
  have him : (connSum S j).im = 0 := by
    have h2 : -((connSum S j).im) = (connSum S j).im := by
      simpa [Complex.conj_im] using congrArg Complex.im h
    linarith
  exact ⟨(connSum S j).re, by
    apply Complex.ext <;> simp [Complex.ofReal_re, Complex.ofReal_im, him]⟩

/-- Аддитивность по дизъюнктному объединению множеств связности. -/
theorem connSum_union (S T : Finset (ZMod n)) (hd : Disjoint S T) (j : ZMod n) :
    connSum (S ∪ T) j = connSum S j + connSum T j := by
  unfold connSum
  rw [Finset.sum_union hd]

/-- ХАРАКТЕР-СУММА (λ_χ = χ(a) + χ(a⁻¹) = 2Re χ(a)): для симметризации
T = S ∪ (−S) (S ∩ (−S) = ∅) собственное значение равно 2Re λ_j(S). -/
theorem connSum_symmetrize (S : Finset (ZMod n)) (hd : Disjoint S (S.image (fun x => -x)))
    (j : ZMod n) : connSum (S ∪ S.image (fun x => -x)) j = 2 * ((connSum S j).re : ℂ) := by
  rw [connSum_union S (S.image (fun x => -x)) hd j]
  rw [show connSum (S.image (fun x => -x)) j = connSum S (-j) from (connSum_neg_eq S j).symm]
  rw [← connSum_conj]
  rw [Complex.add_conj]
  push_cast
  ring

/-- Точная алгебраическая форма для пары {a, b} (a ≠ b):
λ_j · λ_{−j} = 2 + ω^{(b−a)j} + ω^{(a−b)j}; в частности для S = {a, a⁻¹}
(b − a = d) это |λ_j|² = 2 + 2cos(2πdj/n) — без тригонометрии. -/
theorem connSum_pair_mul (a b j : ZMod n) (hab : a ≠ b) :
    connSum ({a, b} : Finset (ZMod n)) j * connSum ({a, b} : Finset (ZMod n)) (-j)
      = 2 + ZMod.stdAddChar ((b - a) * j) + ZMod.stdAddChar ((a - b) * j) := by
  have h1 : ZMod.stdAddChar (a * j) * conj (ZMod.stdAddChar (a * j)) = 1 := by
    rw [conj_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul]
    simp
  have h2 : ZMod.stdAddChar (a * j) * conj (ZMod.stdAddChar (b * j))
      = ZMod.stdAddChar ((a - b) * j) := by
    rw [conj_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    ring
  have h3 : ZMod.stdAddChar (b * j) * conj (ZMod.stdAddChar (a * j))
      = ZMod.stdAddChar ((b - a) * j) := by
    rw [conj_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    ring
  have h4 : ZMod.stdAddChar (b * j) * conj (ZMod.stdAddChar (b * j)) = 1 := by
    rw [conj_stdAddChar, ← ZMod.stdAddChar.map_add_eq_mul]
    simp
  have hmem : a ∉ ({b} : Finset (ZMod n)) := by simpa using hab
  unfold connSum
  rw [Finset.sum_insert hmem, Finset.sum_singleton, Finset.sum_insert hmem, Finset.sum_singleton]
  rw [mul_neg, mul_neg, ← conj_stdAddChar, ← conj_stdAddChar]
  calc (ZMod.stdAddChar (a * j) + ZMod.stdAddChar (b * j))
        * (conj (ZMod.stdAddChar (a * j)) + conj (ZMod.stdAddChar (b * j)))
      = ZMod.stdAddChar (a * j) * conj (ZMod.stdAddChar (a * j))
        + ZMod.stdAddChar (a * j) * conj (ZMod.stdAddChar (b * j))
        + ZMod.stdAddChar (b * j) * conj (ZMod.stdAddChar (a * j))
        + ZMod.stdAddChar (b * j) * conj (ZMod.stdAddChar (b * j)) := by ring
    _ = 1 + ZMod.stdAddChar ((a - b) * j) + ZMod.stdAddChar ((b - a) * j) + 1 := by
        rw [h1, h2, h3, h4]
    _ = 2 + ZMod.stdAddChar ((b - a) * j) + ZMod.stdAddChar ((a - b) * j) := by ring

-- ============================================================
-- §5. ВИТРИНА n = 17: S = {10, 10⁻¹}, T = S ∪ (−S) = {5,7,10,12}
-- ============================================================

/-- Направленное множество связности {10, 12} ⊂ ZMod 17 (12 = 10⁻¹). -/
def S17 : Finset (ZMod 17) := {10, 12}

/-- Симметризация T = S ∪ (−S) = {5, 7, 10, 12} (неориентированный циркулянт). -/
def T17 : Finset (ZMod 17) := {5, 7, 10, 12}

theorem S17_ten_mul : (10 : ZMod 17) * 12 = 1 := by decide

theorem S17_ten_inv : ((10 : ZMod 17))⁻¹ = 12 :=
  ZMod.inv_eq_of_mul_eq_one 17 10 12 S17_ten_mul

theorem S17_card : S17.card = 2 := by decide

theorem T17_card : T17.card = 4 := by decide

theorem T17_eq : T17 = S17 ∪ S17.image (fun x => -x) := by decide

theorem T17_symm : T17.image (fun x => -x) = T17 := by decide

theorem S17_disj : Disjoint S17 (S17.image (fun x => -x)) := by decide

/-- S = {10,10⁻¹} НЕ симметрично по отрицанию (−10 = 7 ∉ S): направленный
циркулянт; для честного неориентированного графа нужна симметризация T. -/
theorem S17_not_symm : -((10 : ZMod 17)) ∉ S17 := by decide

theorem S17_zero : connSum S17 0 = 2 := by
  rw [connSum_zero, S17_card]
  norm_num

theorem T17_zero : connSum T17 0 = 4 := by
  rw [connSum_zero, T17_card]
  norm_num

/-- §70 в действии (направленный случай): A_{17} · v_j = λ_j • v_j. -/
theorem S17_eigen (j : ZMod 17) : adjOp S17 (charFun j) = connSum S17 j • charFun j :=
  adjOp_charFun_eigen S17 j

/-- §70 в действии (симметризованный случай, d = 4). -/
theorem T17_eigen (j : ZMod 17) : adjOp T17 (charFun j) = connSum T17 j • charFun j :=
  adjOp_charFun_eigen T17 j

/-- Спектр направленного циркулянта = DFT индикатора S. -/
theorem S17_dft (j : ZMod 17) : connSum S17 j = ZMod.dft (ind S17) (-j) :=
  connSum_eq_dft S17 j

/-- Спектр симметризованного циркулянта = DFT индикатора T. -/
theorem T17_dft (j : ZMod 17) : connSum T17 j = ZMod.dft (ind T17) (-j) :=
  connSum_eq_dft T17 j

/-- Симметричность T ⟹ вещественность спектра. -/
theorem T17_real (j : ZMod 17) : conj (connSum T17 j) = connSum T17 j :=
  connSum_conj_eq_of_symm T17 T17_symm j

/-- Форма «2Re»: λ_T(j) = 2Re λ_S(j) (аддитивная запись χ(a)+χ(a⁻¹) = 2Re χ(a)). -/
theorem T17_eq_two_re (j : ZMod 17) : connSum T17 j = 2 * ((connSum S17 j).re : ℂ) := by
  rw [T17_eq]
  exact connSum_symmetrize S17 S17_disj j

/-- Точная форма: для S = {10,10⁻¹} (12 − 10 = 2) λ_j·conj λ_j =
2 + ω^{2j} + ω^{−2j} (т.е. |λ_j|² = 2 + 2cos(4πj/17)). -/
theorem S17_normSq (j : ZMod 17) :
    connSum S17 j * conj (connSum S17 j)
      = 2 + ZMod.stdAddChar ((2 : ZMod 17) * j) + ZMod.stdAddChar (-((2 : ZMod 17) * j)) := by
  unfold S17
  rw [connSum_conj,
      connSum_pair_mul (a := (10 : ZMod 17)) (b := (12 : ZMod 17)) j (by decide)]
  have e1 : ((12 : ZMod 17) - 10) * j = (2 : ZMod 17) * j := by ring
  have e2 : ((10 : ZMod 17) - 12) * j = -((2 : ZMod 17) * j) := by ring
  rw [e1, e2]

-- ============================================================
-- §6. ВИТРИНА p = 31: НЕ Рамануджан для T = {3,10,21,28} (d = 4)
-- ============================================================

/-- Направленное множество связности {10, 28} ⊂ ZMod 31 (28 = 10⁻¹). -/
def S31 : Finset (ZMod 31) := {10, 28}

/-- Симметризация T = S ∪ (−S) = {3, 10, 21, 28}. -/
def T31 : Finset (ZMod 31) := {3, 10, 21, 28}

theorem S31_ten_mul : (10 : ZMod 31) * 28 = 1 := by decide

theorem S31_ten_inv : ((10 : ZMod 31))⁻¹ = 28 :=
  ZMod.inv_eq_of_mul_eq_one 31 10 28 S31_ten_mul

theorem S31_card : S31.card = 2 := by decide

theorem T31_card : T31.card = 4 := by decide

theorem T31_eq : T31 = S31 ∪ S31.image (fun x => -x) := by decide

theorem T31_symm : T31.image (fun x => -x) = T31 := by decide

theorem S31_disj : Disjoint S31 (S31.image (fun x => -x)) := by decide

/-- Характер порядка 2 (Лежандр): χ₂(10) = (10/31) = +1, свидетель 14² ≡ 10. -/
theorem qr_ten : ∃ a : ZMod 31, a ^ 2 = 10 := ⟨14, by decide⟩

/-- Контроль: 3 — невычет mod 31 (χ₂(3) = −1). -/
theorem nqr_three : ¬ ∃ a : ZMod 31, a ^ 2 = 3 := by decide

/-- 10 — элемент порядка 15 (QR-подгруппа (Z/31)*): 10¹⁵ = 1. -/
theorem ten_pow15 : (10 : ZMod 31) ^ 15 = 1 := by decide

/-- 3 — первообразный корень: 3¹⁴ = 10 (dlog₁₀ = 14 mod 30). -/
theorem three_pow14 : (3 : ZMod 31) ^ 14 = 10 := by decide

/-- Общий характер: ZMod.stdAddChar (k : ZMod 31) = exp(2πik/31). -/
theorem stdAddChar_exp31 (k : ℕ) :
    ZMod.stdAddChar (k : ZMod 31) =
      Complex.exp (((2 * π * k / 31 : ℝ) : ℂ) * Complex.I) := by
  rw [← Int.cast_natCast (R := ZMod 31) k, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem cos_pi_add (x : ℝ) : Real.cos (π + x) = -Real.cos x := by
  rw [Real.cos_add, Real.cos_pi, Real.sin_pi]
  ring

theorem sin_pi_add (x : ℝ) : Real.sin (π + x) = -Real.sin x := by
  rw [Real.sin_add, Real.cos_pi, Real.sin_pi]
  ring

/-- Пара ω^{15} + ω^{16} = exp(i(π−π/31)) + exp(i(π+π/31)) = −2cos(π/31). -/
theorem exp_pair_15_16 :
    ZMod.stdAddChar (15 : ZMod 31) + ZMod.stdAddChar (16 : ZMod 31)
      = -(((2 : ℝ) * Real.cos (π / 31) : ℝ) : ℂ) := by
  change ZMod.stdAddChar ((15 : ℕ) : ZMod 31) + ZMod.stdAddChar ((16 : ℕ) : ZMod 31)
    = -(((2 : ℝ) * Real.cos (π / 31) : ℝ) : ℂ)
  rw [stdAddChar_exp31 15, stdAddChar_exp31 16]
  simp only [Nat.cast_ofNat]
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Complex.neg_re, Complex.ofReal_re]
    rw [show 2 * π * 15 / 31 = π - π / 31 by ring, Real.cos_pi_sub]
    rw [show 2 * π * 16 / 31 = π + π / 31 by ring, cos_pi_add]
    ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Complex.neg_im, Complex.ofReal_im]
    rw [show 2 * π * 15 / 31 = π - π / 31 by ring, Real.sin_pi_sub]
    rw [show 2 * π * 16 / 31 = π + π / 31 by ring, sin_pi_add]
    ring

/-- Пара ω^{19} + ω^{12} = exp(i(π+7π/31)) + exp(i(π−7π/31)) = −2cos(7π/31). -/
theorem exp_pair_19_12 :
    ZMod.stdAddChar (19 : ZMod 31) + ZMod.stdAddChar (12 : ZMod 31)
      = -(((2 : ℝ) * Real.cos (7 * π / 31) : ℝ) : ℂ) := by
  change ZMod.stdAddChar ((19 : ℕ) : ZMod 31) + ZMod.stdAddChar ((12 : ℕ) : ZMod 31)
    = -(((2 : ℝ) * Real.cos (7 * π / 31) : ℝ) : ℂ)
  rw [stdAddChar_exp31 19, stdAddChar_exp31 12]
  simp only [Nat.cast_ofNat]
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Complex.neg_re, Complex.ofReal_re]
    rw [show 2 * π * 19 / 31 = π + 7 * π / 31 by ring, cos_pi_add]
    rw [show 2 * π * 12 / 31 = π - 7 * π / 31 by ring, Real.cos_pi_sub]
    ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Complex.neg_im, Complex.ofReal_im]
    rw [show 2 * π * 19 / 31 = π + 7 * π / 31 by ring, sin_pi_add]
    rw [show 2 * π * 12 / 31 = π - 7 * π / 31 by ring, Real.sin_pi_sub]
    ring

/-- Разложение суммы по T = {3,10,21,28} при j = 5 (аргументы 15, 19, 12, 16). -/
theorem connSum_T31_five :
    connSum T31 (5 : ZMod 31)
      = ZMod.stdAddChar (15 : ZMod 31) + ZMod.stdAddChar (19 : ZMod 31)
        + ZMod.stdAddChar (12 : ZMod 31) + ZMod.stdAddChar (16 : ZMod 31) := by
  unfold connSum
  rw [show T31 = ({3, 10, 21, 28} : Finset (ZMod 31)) from rfl,
      Finset.sum_insert (by decide : (3 : ZMod 31) ∉ ({10, 21, 28} : Finset (ZMod 31))),
      Finset.sum_insert (by decide : (10 : ZMod 31) ∉ ({21, 28} : Finset (ZMod 31))),
      Finset.sum_insert (by decide : (21 : ZMod 31) ∉ ({28} : Finset (ZMod 31))),
      Finset.sum_singleton]
  have e1 : (3 : ZMod 31) * 5 = 15 := by decide
  have e2 : (10 : ZMod 31) * 5 = 19 := by decide
  have e3 : (21 : ZMod 31) * 5 = 12 := by decide
  have e4 : (28 : ZMod 31) * 5 = 16 := by decide
  rw [e1, e2, e3, e4]
  ring

/-- ТОЧНОЕ СОБСТВЕННОЕ ЗНАЧЕНИЕ j = 5: λ_5 = −(2cos(π/31) + 2cos(7π/31)). -/
theorem lam31_5 :
    connSum T31 (5 : ZMod 31)
      = -(((2 : ℝ) * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) : ℝ) : ℂ) := by
  rw [connSum_T31_five]
  rw [show (ZMod.stdAddChar (15 : ZMod 31) + ZMod.stdAddChar (19 : ZMod 31)
        + ZMod.stdAddChar (12 : ZMod 31) + ZMod.stdAddChar (16 : ZMod 31))
      = (ZMod.stdAddChar (15 : ZMod 31) + ZMod.stdAddChar (16 : ZMod 31))
        + (ZMod.stdAddChar (19 : ZMod 31) + ZMod.stdAddChar (12 : ZMod 31))
      from by ring]
  rw [exp_pair_15_16, exp_pair_19_12]
  push_cast
  ring

/-- Модуль λ_5: ‖λ_5‖ = 2cos(π/31) + 2cos(7π/31) = 3.5072548921… -/
theorem lam31_5_norm :
    ‖connSum T31 (5 : ZMod 31)‖ = 2 * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) := by
  have hcos1 : 1 - (π / 31) ^ 2 / 2 ≤ Real.cos (π / 31) := Real.one_sub_sq_div_two_le_cos
  have hcos7 : 1 - (7 * π / 31) ^ 2 / 2 ≤ Real.cos (7 * π / 31) :=
    Real.one_sub_sq_div_two_le_cos
  have hpi2 : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hlow : 4 - 50 * π ^ 2 / 961 ≤
      2 * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) := by
    nlinarith [hcos1, hcos7]
  have hpos : 0 ≤ 2 * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) := by
    have h1 : (4 : ℝ) - 50 * (3.15 : ℝ) ^ 2 / 961 ≤ 4 - 50 * π ^ 2 / 961 := by
      nlinarith [hpi2]
    have h2 : (0 : ℝ) < 4 - 50 * (3.15 : ℝ) ^ 2 / 961 := by norm_num
    linarith
  have hnorm : ‖(((2 : ℝ) * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) : ℝ) : ℂ)‖
      = |2 * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31)| := RCLike.norm_ofReal _
  rw [lam31_5, norm_neg, hnorm, abs_of_nonneg hpos]

/-- §69: max|λ| ≥ ‖λ_5‖ = 3.5072548921… > 3.4641016151… = 2√3 = 2√(d−1)
(d = 4) — симметризованный циркулянт {10,10⁻¹} при p = 31 НЕ Рамануджан. -/
theorem not_ramanujan_31 : 2 * Real.sqrt 3 < ‖connSum T31 (5 : ZMod 31)‖ := by
  rw [lam31_5_norm]
  have hnum : 2 * Real.sqrt 3 < 4 - 50 * (3.15 : ℝ) ^ 2 / 961 := by
    have h : Real.sqrt 3 < (26783 / 15376 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 26783 / 15376)]
      norm_num
    linarith
  have hpi2 : π ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hmono : 4 - 50 * (3.15 : ℝ) ^ 2 / 961 ≤ 4 - 50 * π ^ 2 / 961 := by
    nlinarith [hpi2]
  have hcos1 : 1 - (π / 31) ^ 2 / 2 ≤ Real.cos (π / 31) := Real.one_sub_sq_div_two_le_cos
  have hcos7 : 1 - (7 * π / 31) ^ 2 / 2 ≤ Real.cos (7 * π / 31) :=
    Real.one_sub_sq_div_two_le_cos
  have hlow : 4 - 50 * π ^ 2 / 961 ≤
      2 * Real.cos (π / 31) + 2 * Real.cos (7 * π / 31) := by
    nlinarith [hcos1, hcos7]
  linarith

/-- Сводная витрина §69: T симметрично (T = S ∪ (−S)), d = 4, собственное
значение на v_5 нарушает границу Рамануджана 2√(d−1) = 2√3. -/
theorem p31_showcase :
    (T31 = S31 ∪ S31.image (fun x => -x)) ∧ T31.card = 4 ∧
      adjOp T31 (charFun (5 : ZMod 31)) = connSum T31 (5 : ZMod 31) • charFun (5 : ZMod 31) ∧
      2 * Real.sqrt 3 < ‖connSum T31 (5 : ZMod 31)‖ :=
  ⟨T31_eq, T31_card, adjOp_charFun_eigen T31 5, not_ramanujan_31⟩

end CayleySpectrum
