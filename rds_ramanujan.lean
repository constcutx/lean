/-
# rds_ramanujan.lean — RDS-Prop: спектральная часть Proposition 4.1

Формализация ПОСИЛЬНОЙ части Proposition 4.1 из `ath/research/t4_rds_proposition.md`
(«RDS → Ramanujan», задача RDS-LEAN; namespace `RdsRamanujan`).

Математика (T38 + T4-RDS):
  * P — простое, b — первообразный корень mod P (full reptend);
  * G = ZMod (P−1) × ZMod P — группа вершин;
  * S = {(i, b^i mod P) : i ∈ ZMod (P−1)} — решётка T38 (two-axis RDS/Welch W1);
  * T = S ∪ (−S) — симметризация; ov = S ∩ (−S); d = |T| = 2(P−1) − |ov|;
  * Γ = Cay(G, T) — граф Кэли; характеры χ_{(u,v)}(i,r) = ζ^{ui} ω^{vr}
    (ζ = exp(2πi/(P−1)), ω = exp(2πi/P)) — собственные векторы A:
        A · χ = λ_χ • χ,   λ_{(u,v)} = Σ_{t∈T} χ_{(u,v)}(t) = Ŝ + conj Ŝ − Σ_ov χ,
    где Ŝ(u,v) = Σ_{s∈S} χ_{(u,v)}(s) (2D-ДПФ индикатора T38).

ЧТО ФОРМАЛИЗОВАНО (rc=0, без sorry/axiom/native_decide):
  §1 модель grid и |S| = P−1 (`grid_card`);
  §2 симметризация: |T| = 2|S| − |ov| (`symm_card`) — общая лемма;
  §3 спектральная лемма на группе ZMod n × ZMod m: `char2_add`, `char2_neg`
     (χ(−s) = conj χ(s), через `CayleySpectrum.conj_stdAddChar` — связка с
     `cayley_spectrum.lean`!), `adjOp2_char2` (A·χ = λ•χ), тождество включений-
     исключений `connSum2_symm`, ФОРМА 2Re `connSum2_symm_of_ov_empty`
     (‖λ‖ = 2|Re Ŝ| при ov = ∅) и точная `connSum2_symm_correction`
     (λ = 2Re Ŝ − Σ_ov χ); `‖λ‖ ≤ 2‖Ŝ‖ + |ov|` (редукция к границе Рамануджана);
  §4 суммы решётки (вход T38): Ŝ(0,0) = P−1, Ŝ(u,0) = 0 (u ≠ 0) — ДОКАЗАНО ОБЩО
     через ортогональность `AddChar.sum_mulShift`; Ŝ(0,v) = −1 (v ≠ 0) — при
     гипотезах «b покрывает F_P^*» (для P = 17 проверено `decide`);
  §5 связка с `cayley_spectrum.lean`: суммы по осям (i,0), (0,r) суть 1D
     характер-суммы `CayleySpectrum.connSum`;
  §6 витрины P = 17 (b = 3): |S| = 16, ov = {(4,13), (12,4)}, |ov| = 2,
     d = |T| = 30, Ŝ(0,v) = −1, λ_{(0,0)} = 30, отсутствие петель,
     симметричность T, связность (сертификат: (1,3) ∈ T порождает G);
     P = 7 (b = 3): |S| = 6, ov = ∅, d = 12, ‖λ‖ = 2|Re Ŝ| без поправки;
  §7 арифметика границ Рамануджана (бумажная часть §4 Proposition 4.1):
     |ov| = 0: 2√p ≤ 2√(2p−3) при p ≥ 3;  |ov| = 2: 2√p + 2 ≤ 2√(2p−5) при p ≥ 17.

БУМАГА / НЕ ФОРМАЛИЗОВАНО (вход через гауссовы суммы, см. отчёт):
  * |Ŝ(u,v)|² = P при u,v ≠ 0 (оценка |G(χ,ψ)| = √P; mathlib: нет теории
    гауссовых сумм произвольного порядка) — поэтому сама Рамануджановость
    Γ(P, b) для P ≥ 17 в Lean условна относительно этого входа;
  * |ov| ∈ {0,2} по P mod 4 в общем виде (для витрин доказано `decide`);
  * связность в общем P (для P = 17 — сертификат `T17_generates`).

Ссылки: ath/research/t4_rds_proposition.md (Proposition 4.1),
ath/lean/cayley_spectrum.lean (§70: λ_j = Σ_s ω^{js} = DFT индикатора),
ath/lean/paley.lean (границы, стиль `decide`), ath/research/rds_lean_report.md.
-/

import Mathlib
import cayley_spectrum

noncomputable section

open scoped BigOperators
open scoped ComplexConjugate

namespace RdsRamanujan

variable {n m : ℕ} [NeZero n] [NeZero m]

-- ============================================================
-- §1. МОДЕЛЬ: G = ZMod n × ZMod m, S = {(i, b^i)}
-- ============================================================

/-- Решётка T38: S = {(i, b^i)} ⊆ ZMod n × ZMod m (в задаче n = P−1, m = P,
b — первообразный корень mod P). Экспонента — `i.val`, так что множество
вычислимо (без дискретного логарифма). -/
def grid (b : ZMod m) : Finset (ZMod n × ZMod m) :=
  Finset.univ.image (fun i : ZMod n => (i, b ^ i.val))

omit [NeZero m] in
/-- |S| = n: проекция на первую координату инъективна. -/
theorem grid_card (b : ZMod m) : (grid (n := n) b).card = n := by
  rw [grid, Finset.card_image_of_injective (f := fun i : ZMod n => (i, b ^ i.val))
    Finset.univ (fun _ _ h => congrArg Prod.fst h)]
  simp [ZMod.card]

-- ============================================================
-- §2. СИММЕТРИЗАЦИЯ: T = S ∪ (−S), ov = S ∩ (−S), d = 2|S| − |ov|
-- ============================================================

/-- −S (покомпонентное отрицание). -/
def negS (S : Finset (ZMod n × ZMod m)) : Finset (ZMod n × ZMod m) :=
  S.image (fun x => -x)

/-- Симметризация T = S ∪ (−S). -/
def symm (S : Finset (ZMod n × ZMod m)) : Finset (ZMod n × ZMod m) :=
  S ∪ negS S

/-- Перекрытие ov = S ∩ (−S). -/
def ov (S : Finset (ZMod n × ZMod m)) : Finset (ZMod n × ZMod m) :=
  S ∩ negS S

omit [NeZero n] [NeZero m] in
/-- |−S| = |S|. -/
theorem negS_card (S : Finset (ZMod n × ZMod m)) : (negS S).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ h => neg_inj.mp h)

omit [NeZero n] [NeZero m] in
/-- СТЕПЕНЬ d = |T| = 2|S| − |ov| (Proposition 4.1(а), структурная часть). -/
theorem symm_card (S : Finset (ZMod n × ZMod m)) :
    (symm S).card = 2 * S.card - (ov S).card := by
  have h := Finset.card_union_add_card_inter S (negS S)
  rw [negS_card S] at h
  simp only [symm, ov, negS] at h ⊢
  omega

-- ============================================================
-- §3. СПЕКТР: характеры χ_{(u,v)} и λ_χ = Ŝ + conj Ŝ − Σ_ov χ
-- ============================================================

/-- Характер χ_{(u,v)}(i, r) = ζ^{ui} ω^{vr}, ζ = exp(2πi/n), ω = exp(2πi/m)
(аддитивные характеры `ZMod.stdAddChar` произведения ZMod n × ZMod m). -/
def char2 (u : ZMod n) (v : ZMod m) (g : ZMod n × ZMod m) : ℂ :=
  ZMod.stdAddChar (u * g.1) * ZMod.stdAddChar (v * g.2)

/-- Мультипликативность: χ(x + y) = χ(x)·χ(y). -/
theorem char2_add (u : ZMod n) (v : ZMod m) (x y : ZMod n × ZMod m) :
    char2 u v (x + y) = char2 u v x * char2 u v y := by
  simp only [char2, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

/-- χ(−x) = conj χ(x) (характер унитарен). Связка с `cayley_spectrum.lean`:
использован `CayleySpectrum.conj_stdAddChar`. -/
theorem char2_neg (u : ZMod n) (v : ZMod m) (x : ZMod n × ZMod m) :
    char2 u v (-x) = conj (char2 u v x) := by
  simp only [char2, Prod.fst_neg, Prod.snd_neg, mul_neg, map_mul,
    CayleySpectrum.conj_stdAddChar]

/-- ДПФ-сумма (характерная сумма): Ŝ(u,v) = Σ_{s∈S} χ_{(u,v)}(s). -/
def connSum2 (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) : ℂ :=
  ∑ s ∈ S, char2 u v s

/-- Оператор смежности графа Кэли на G: (A f)(x) = Σ_{s∈S} f(x + s). -/
def adjOp2 (S : Finset (ZMod n × ZMod m)) (f : ZMod n × ZMod m → ℂ) :
    ZMod n × ZMod m → ℂ := fun x => ∑ s ∈ S, f (x + s)

/-- Поточечно: (A χ)(x) = λ_χ · χ(x). -/
theorem adjOp2_char2_apply (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m)
    (x : ZMod n × ZMod m) :
    adjOp2 S (char2 u v) x = connSum2 S u v * char2 u v x := by
  unfold adjOp2 connSum2
  calc ∑ s ∈ S, char2 u v (x + s)
      = ∑ s ∈ S, char2 u v x * char2 u v s := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [char2_add]
    _ = char2 u v x * ∑ s ∈ S, char2 u v s :=
        (Finset.mul_sum S (fun s => char2 u v s) (char2 u v x)).symm
    _ = (∑ s ∈ S, char2 u v s) * char2 u v x := by rw [mul_comm]

/-- ФИНАЛ (операторная форма): A · χ_{(u,v)} = λ_{(u,v)} • χ_{(u,v)},
λ_{(u,v)} = Σ_{t∈T} χ_{(u,v)}(t) — характеристика собственных значений Γ. -/
theorem adjOp2_char2 (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    adjOp2 S (char2 u v) = connSum2 S u v • char2 u v := by
  funext x
  rw [adjOp2_char2_apply, Pi.smul_apply, smul_eq_mul]

/-- Значения характера — на единичной окружности. -/
theorem norm_char2 (u : ZMod n) (v : ZMod m) (x : ZMod n × ZMod m) :
    ‖char2 u v x‖ = 1 := by
  simp only [char2, ZMod.stdAddChar_apply, norm_mul]
  simp

/-- Норма вещественного числа в ℂ = абсолютная величина (обёртка
`RCLike.norm_ofReal`, удобная для `rw`). -/
theorem norm_ofReal_eq_abs (r : ℝ) : ‖((r : ℝ) : ℂ)‖ = |r| :=
  RCLike.norm_ofReal r

/-- Тривиальный характер: λ_{(0,0)} = |S| (степень регулярного графа). -/
theorem connSum2_zero_zero (S : Finset (ZMod n × ZMod m)) :
    connSum2 S 0 0 = (S.card : ℂ) := by
  simp [connSum2, char2]

/-- λ_{(0,0)} симметризации = d (Theorem 3.1(а)). -/
theorem lam_trivial (S : Finset (ZMod n × ZMod m)) :
    connSum2 (symm S) 0 0 = ((symm S).card : ℂ) :=
  connSum2_zero_zero (symm S)

/-- Включения-исключения для сумм: Σ_{A∪B} = Σ_A + Σ_B − Σ_{A∩B}. -/
theorem sum_union_sub {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℂ) :
    ∑ x ∈ A ∪ B, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x - ∑ x ∈ A ∩ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  rw [← h]
  ring

/-- Σ по −S = сопряжение Σ по S (переиндексация s ↦ −s и χ(−s) = conj χ(s)). -/
theorem connSum2_negS (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    connSum2 (negS S) u v = conj (connSum2 S u v) := by
  unfold connSum2 negS
  rw [Finset.sum_image (fun _ _ _ _ h => neg_inj.mp h)]
  · rw [map_sum]
    exact Finset.sum_congr rfl (fun x _ => char2_neg u v x)

/-- ГЛАВНОЕ ТОЖДЕСТВО: λ_T = Ŝ + conj Ŝ − Σ_ov χ (Theorem 3.1(б)). -/
theorem connSum2_symm (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    connSum2 (symm S) u v
      = connSum2 S u v + conj (connSum2 S u v) - connSum2 (ov S) u v := by
  simp only [connSum2, symm, ov]
  rw [sum_union_sub]
  have h2 : ∑ x ∈ negS S, char2 u v x = conj (∑ x ∈ S, char2 u v x) := by
    simpa only [connSum2] using connSum2_negS S u v
  rw [h2]

/-- Точная форма с 2Re: λ = 2Re Ŝ − Σ_ov χ. -/
theorem connSum2_symm_correction (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    connSum2 (symm S) u v = 2 * ((connSum2 S u v).re : ℂ) - connSum2 (ov S) u v := by
  rw [connSum2_symm, Complex.add_conj]
  push_cast
  ring

/-- ПОСИЛЬНАЯ ЧАСТЬ: если ov = ∅, то λ_χ = 2Re Ŝ(χ) (чистая форма 2Re). -/
theorem connSum2_symm_of_ov_empty (S : Finset (ZMod n × ZMod m)) (h : ov S = ∅)
    (u : ZMod n) (v : ZMod m) :
    connSum2 (symm S) u v = 2 * ((connSum2 S u v).re : ℂ) := by
  rw [connSum2_symm_correction, h]
  simp only [connSum2, Finset.sum_empty, sub_zero]

/-- Та же форма в модулях: ‖λ_χ‖ = 2|Re Ŝ(χ)| (ov = ∅). -/
theorem norm_connSum2_symm_of_ov_empty (S : Finset (ZMod n × ZMod m)) (h : ov S = ∅)
    (u : ZMod n) (v : ZMod m) :
    ‖connSum2 (symm S) u v‖ = 2 * |(connSum2 S u v).re| := by
  rw [connSum2_symm_of_ov_empty S h u v, norm_mul, Complex.norm_ofNat]
  congr 1
  exact norm_ofReal_eq_abs _

/-- ‖Ŝ‖ ≤ |S| (сумма |S| слагаемых единичного модуля). -/
theorem norm_connSum2_le_card (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    ‖connSum2 S u v‖ ≤ ((S.card : ℝ)) := by
  calc ‖connSum2 S u v‖ ≤ ∑ s ∈ S, ‖char2 u v s‖ := by
        simpa only [connSum2] using norm_sum_le S (fun s => char2 u v s)
    _ = ∑ _s ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun s _ => norm_char2 u v s)
    _ = (S.card : ℝ) := by simp

/-- РЕДУКЦИЯ границы Рамануджана: ‖λ_χ‖ ≤ 2‖Ŝ(χ)‖ + |ov|.
Вход T38 (гауссовы суммы): ‖Ŝ‖ ≤ √P при u,v ≠ 0 — тогда в силу §7
получаем ‖λ‖ ≤ 2√P + |ov| ≤ 2√(d−1). -/
theorem norm_connSum2_symm_le (S : Finset (ZMod n × ZMod m)) (u : ZMod n) (v : ZMod m) :
    ‖connSum2 (symm S) u v‖ ≤ 2 * ‖connSum2 S u v‖ + ((ov S).card : ℝ) := by
  rw [connSum2_symm_correction]
  calc ‖2 * ((connSum2 S u v).re : ℂ) - connSum2 (ov S) u v‖
      ≤ ‖2 * ((connSum2 S u v).re : ℂ)‖ + ‖connSum2 (ov S) u v‖ := norm_sub_le _ _
    _ = 2 * |(connSum2 S u v).re| + ‖connSum2 (ov S) u v‖ := by
        rw [norm_mul, Complex.norm_ofNat, norm_ofReal_eq_abs]
    _ ≤ 2 * ‖connSum2 S u v‖ + ((ov S).card : ℝ) := by
        have h1 : |(connSum2 S u v).re| ≤ ‖connSum2 S u v‖ := Complex.abs_re_le_norm _
        have h2 : ‖connSum2 (ov S) u v‖ ≤ ((ov S).card : ℝ) :=
          norm_connSum2_le_card (ov S) u v
        linarith

-- ============================================================
-- §4. СУММЫ РЕШЁТКИ (вход T38): Ŝ(0,0), Ŝ(u,0), Ŝ(0,v)
-- ============================================================

/-- Разложение Ŝ по параметру i: Ŝ(u,v) = Σ_i ζ^{ui} ω^{v b^i}. -/
theorem connSum2_grid (b : ZMod m) (u : ZMod n) (v : ZMod m) :
    connSum2 (grid b) u v
      = ∑ i : ZMod n, ZMod.stdAddChar (u * i) * ZMod.stdAddChar (v * b ^ i.val) := by
  unfold connSum2 grid
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  rfl

/-- Ŝ(u,0) — 1D сумма по оси (i, 0), т.е. `CayleySpectrum.connSum` универсума:
связка с `cayley_spectrum.lean` (§70). -/
theorem connSum2_grid_u_zero_eq_connSum (b : ZMod m) (u : ZMod n) :
    connSum2 (grid b) u 0 = CayleySpectrum.connSum (Finset.univ : Finset (ZMod n)) u := by
  rw [connSum2_grid, CayleySpectrum.connSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, mul_comm u i]

/-- T38: Ŝ(u,0) = 0 при u ≠ 0 (ортогональность `AddChar.sum_mulShift`;
без первообразности b — это чистая ортогональность характеров ZMod n). -/
theorem connSum2_grid_u_zero (b : ZMod m) (u : ZMod n) :
    connSum2 (grid b) u 0 = if u = 0 then (n : ℂ) else 0 := by
  rw [connSum2_grid_u_zero_eq_connSum]
  by_cases h : u = 0
  · subst h
    rw [ite_eq_left rfl, CayleySpectrum.connSum_zero, Finset.card_univ, ZMod.card]
  · rw [ite_eq_right h, CayleySpectrum.connSum]
    have hm := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) (b := u)
      (ZMod.isPrimitive_stdAddChar n)
    simp only [h, ite_false, Nat.cast_zero] at hm
    exact hm

/-- Ŝ(0,v) = Σ_i ω^{v b^i} (сумма по «экспоненциальной» оси — Welch-строка). -/
theorem connSum2_grid_zero_v (b : ZMod m) (v : ZMod m) :
    connSum2 (grid (n := n) b) 0 v = ∑ i : ZMod n, ZMod.stdAddChar (v * b ^ i.val) := by
  rw [connSum2_grid]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]

/-- Ŝ(0,0) = n = P−1 (T38: тривиальная точка спектра). -/
theorem connSum2_grid_zero_zero (b : ZMod m) :
    connSum2 (grid (n := n) b) 0 0 = (n : ℂ) := by
  rw [connSum2_grid_u_zero_eq_connSum (u := (0 : ZMod n))]
  rw [CayleySpectrum.connSum_zero, Finset.card_univ, ZMod.card]

/-- T38: Ŝ(0,v) = −1 (v ≠ 0) — сумма по всему F_P^*, если b пробегает F_P^*
(первообразный корень). Гипотезы: инъективность i ↦ b^i и покрытие F_P^*. -/
theorem connSum2_grid_zero_v_eq_neg_one (b : ZMod m)
    (hbij : Function.Injective (fun i : ZMod n => b ^ i.val))
    (hcov : Finset.univ.image (fun i : ZMod n => b ^ i.val)
      = (Finset.univ : Finset (ZMod m)).erase 0)
    (v : ZMod m) (hv : v ≠ 0) :
    connSum2 (grid (n := n) b) 0 v = -1 := by
  rw [connSum2_grid_zero_v]
  rw [← Finset.sum_image (s := (Finset.univ : Finset (ZMod n)))
        (g := fun i : ZMod n => b ^ i.val)
        (f := fun x : ZMod m => ZMod.stdAddChar (v * x))
        (fun _ _ _ _ h => hbij h)]
  rw [hcov]
  have hsum : ∑ x : ZMod m, ZMod.stdAddChar (v * x) = 0 := by
    have hm := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) (b := v)
      (ZMod.isPrimitive_stdAddChar m)
    simp only [hv, ite_false, Nat.cast_zero] at hm
    simpa only [mul_comm v] using hm
  have h0 : ZMod.stdAddChar (v * 0) = 1 := by rw [mul_zero, AddChar.map_zero_eq_one]
  have herase := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod m)))
    (f := fun x : ZMod m => ZMod.stdAddChar (v * x)) (a := 0) (Finset.mem_univ 0)
  rw [h0, hsum] at herase
  exact eq_neg_of_add_eq_zero_left herase

-- ============================================================
-- §5. СВЯЗКА С cayley_spectrum.lean: 1D-оси
-- ============================================================

/-- Ось (i, 0): 2D-сумма = 1D `CayleySpectrum.connSum` по первой координате. -/
theorem connSum2_image_fst (S : Finset (ZMod n)) (u : ZMod n) (v : ZMod m) :
    connSum2 (S.image (fun i => (i, (0 : ZMod m)))) u v = CayleySpectrum.connSum S u := by
  rw [connSum2, CayleySpectrum.connSum,
    Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [char2, mul_zero, AddChar.map_zero_eq_one, mul_one, mul_comm u i]

/-- Ось (0, r): 2D-сумма = 1D `CayleySpectrum.connSum` по второй координате. -/
theorem connSum2_image_snd (S : Finset (ZMod m)) (u : ZMod n) (v : ZMod m) :
    connSum2 (S.image (fun r => ((0 : ZMod n), r))) u v = CayleySpectrum.connSum S v := by
  rw [connSum2, CayleySpectrum.connSum,
    Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [char2, mul_zero, AddChar.map_zero_eq_one, one_mul, mul_comm v r]

-- ============================================================
-- §6. ВИТРИНЫ: P = 17 (b = 3) и P = 7 (b = 3)
-- ============================================================

/-- S = {(i, 3^i)} ⊆ ZMod 16 × ZMod 17 (P = 17, b = 3 — первообразный корень). -/
def S17 : Finset (ZMod 16 × ZMod 17) := grid (3 : ZMod 17)

/-- T = S ∪ (−S). -/
def T17 : Finset (ZMod 16 × ZMod 17) := symm S17

/-- ov = S ∩ (−S). -/
def ov17 : Finset (ZMod 16 × ZMod 17) := ov S17

theorem S17_card : S17.card = 16 := grid_card (3 : ZMod 17)

/-- Перекрытие P = 17: ov = {(4,13), (12,4)} = {s₀, −s₀}, s₀ = ((P−1)/4, 3^{(P−1)/4})
(ср. Лемма 2.3: |ov| = 2 при P ≡ 1 mod 4). -/
theorem ov17_eq : ov17 = ({(4, 13), (12, 4)} : Finset (ZMod 16 × ZMod 17)) := by
  unfold ov17 S17 grid ov negS
  decide

theorem ov17_card : ov17.card = 2 := by
  rw [ov17_eq]
  decide

/-- d = |T| = 2·16 − 2 = 30 (Proposition 4.1(а) при P = 17). -/
theorem T17_card : T17.card = 30 := by
  have h2 : (ov S17).card = 2 := ov17_card
  rw [T17, symm_card, S17_card, h2]

theorem T17_symm : T17.image (fun x => -x) = T17 := by
  unfold T17 S17 grid symm negS
  decide

/-- Без петель: (0,0) ∉ T. -/
theorem zero_not_mem_T17 : ((0, 0) : ZMod 16 × ZMod 17) ∉ T17 := by
  unfold T17 S17 grid symm negS
  decide

theorem S17_zero_zero : connSum2 S17 0 0 = 16 := by
  rw [S17, connSum2_grid_zero_zero]
  simp only [Nat.cast_ofNat]

theorem S17_u_zero (u : ZMod 16) : connSum2 S17 u 0 = if u = 0 then 16 else 0 := by
  rw [S17, connSum2_grid_u_zero]
  simp only [Nat.cast_ofNat]

/-- P = 17, b = 3: 3 — первообразный корень (покрытие F_17^*). -/
theorem cover17 : Finset.univ.image (fun i : ZMod 16 => (3 : ZMod 17) ^ i.val)
    = (Finset.univ : Finset (ZMod 17)).erase 0 := by decide

theorem inj17 : Function.Injective (fun i : ZMod 16 => (3 : ZMod 17) ^ i.val) := by decide

/-- T38: Ŝ(0,v) = −1 (v ≠ 0) при P = 17. -/
theorem S17_zero_v (v : ZMod 17) (hv : v ≠ 0) : connSum2 S17 0 v = -1 := by
  rw [S17]
  exact connSum2_grid_zero_v_eq_neg_one (3 : ZMod 17) inj17 cover17 v hv

/-- Точная форма λ для P = 17: λ = 2Re Ŝ − Σ_ov χ. -/
theorem lam17_eq (u : ZMod 16) (v : ZMod 17) :
    connSum2 T17 u v = 2 * ((connSum2 S17 u v).re : ℂ) - connSum2 ov17 u v := by
  rw [T17, ov17]
  exact connSum2_symm_correction S17 u v

/-- Поправка ov = {s₀, −s₀} есть 2Re χ(s₀): λ = 2Re Ŝ − 2Re χ(s₀) (ср. c(u,v)). -/
theorem ov17_sum_eq (u : ZMod 16) (v : ZMod 17) :
    connSum2 ov17 u v = 2 * ((char2 u v ((4, 13) : ZMod 16 × ZMod 17)).re : ℂ) := by
  have hneg : -((4, 13) : ZMod 16 × ZMod 17) = (12, 4) := by decide
  rw [connSum2, ov17_eq]
  rw [Finset.sum_insert
      (by decide : ((4, 13) : ZMod 16 × ZMod 17) ∉ ({(12, 4)} : Finset (ZMod 16 × ZMod 17))),
    Finset.sum_singleton]
  rw [show char2 u v (4, 13) + char2 u v (12, 4)
        = 2 * ((char2 u v (4, 13)).re : ℂ) by
    rw [← hneg, char2_neg, Complex.add_conj]
    push_cast
    ring]

/-- Тривиальное собственное значение P = 17: λ_{(0,0)} = d = 30. -/
theorem lam17_zero_zero : connSum2 T17 0 0 = 30 := by
  rw [connSum2_zero_zero, T17_card]
  simp only [Nat.cast_ofNat]

/-- Сертификат связности: (1,3) ∈ T = S ∪ (−S). -/
theorem one_three_mem_T17 : ((1, 3) : ZMod 16 × ZMod 17) ∈ T17 := by
  unfold T17 S17 grid symm negS
  decide

/-- Общая формула кратных: k • (1,3) = (k mod 16, 3k mod 17). -/
theorem nsmul_one_three (k : ℕ) :
    k • ((1, 3) : ZMod 16 × ZMod 17) = ((k : ZMod 16), (3 * (k : ZMod 17))) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
      rw [succ_nsmul, ih]
      ext
      · simp only [Prod.fst_add]
        push_cast
        ring
      · simp only [Prod.snd_add]
        push_cast
        ring

theorem nsmul17_one_three : (17 : ℕ) • ((1, 3) : ZMod 16 × ZMod 17) = (1, 0) := by
  rw [nsmul_one_three]
  decide

theorem nsmul176_one_three : (176 : ℕ) • ((1, 3) : ZMod 16 × ZMod 17) = (0, 1) := by
  rw [nsmul_one_three]
  decide

/-- Γ(P=17) СВЯЗЕН: T17 порождает всю группу G (для P = 17 — сертификат;
в общем P связность — бумажная лемма 2.4(в) через Goursat). -/
theorem T17_generates : AddSubgroup.closure (T17 : Set (ZMod 16 × ZMod 17)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h13 : ((1, 3) : ZMod 16 × ZMod 17) ∈
      AddSubgroup.closure (T17 : Set (ZMod 16 × ZMod 17)) :=
    AddSubgroup.subset_closure one_three_mem_T17
  have h10 : ((1, 0) : ZMod 16 × ZMod 17) ∈ AddSubgroup.closure (T17 : Set _) := by
    have h := AddSubgroup.nsmul_mem _ h13 17
    rwa [nsmul17_one_three] at h
  have h01 : ((0, 1) : ZMod 16 × ZMod 17) ∈ AddSubgroup.closure (T17 : Set _) := by
    have h := AddSubgroup.nsmul_mem _ h13 176
    rwa [nsmul176_one_three] at h
  have hg : g = (g.1.val : ℕ) • ((1, 0) : ZMod 16 × ZMod 17)
      + (g.2.val : ℕ) • ((0, 1) : ZMod 16 × ZMod 17) := by
    apply Prod.ext <;> simp [nsmul_eq_mul]
  rw [hg]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h10 g.1.val)
    (AddSubgroup.nsmul_mem _ h01 g.2.val)

/-- P = 7 (b = 3): S = {(i, 3^i)} ⊆ ZMod 6 × ZMod 7. -/
def S7 : Finset (ZMod 6 × ZMod 7) := grid (3 : ZMod 7)

/-- T = S ∪ (−S). -/
def T7 : Finset (ZMod 6 × ZMod 7) := symm S7

/-- ov = ∅: −1 = 3³ не лежит на решётке, коллизий нет. -/
theorem ov7_eq_empty : ov S7 = ∅ := by
  unfold S7 grid ov negS
  decide

theorem S7_card : S7.card = 6 := grid_card (3 : ZMod 7)

/-- d = 2·6 − 0 = 12. -/
theorem T7_card : T7.card = 12 := by
  have h : (ov S7).card = 0 := by rw [ov7_eq_empty]; decide
  rw [T7, symm_card, S7_card, h]

/-- При ov = ∅: ‖λ_χ‖ = 2|Re Ŝ(χ)| — точная форма без поправки (T7). -/
theorem norm_lam7 (u : ZMod 6) (v : ZMod 7) :
    ‖connSum2 T7 u v‖ = 2 * |(connSum2 S7 u v).re| := by
  rw [T7]
  exact norm_connSum2_symm_of_ov_empty S7 ov7_eq_empty u v

-- ============================================================
-- §7. АРИФМЕТИКА ГРАНИЦ РАМАНУДЖАНА (бумажная часть Proposition 4.1)
-- ============================================================

/-- |ov| = 0: 2√p ≤ 2√(2p−3) = 2√(d−1) при p ≥ 3 (d = 2(p−1)). -/
theorem ramanujan_arith_ov0 (p : ℕ) (hp : 3 ≤ p) :
    2 * Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt ((2 * p - 3 : ℕ) : ℝ) := by
  have hcast : ((2 * p - 3 : ℕ) : ℝ) = 2 * (p : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * p)]
    push_cast
    ring
  rw [hcast]
  have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hle : (p : ℝ) ≤ 2 * (p : ℝ) - 3 := by linarith
  have h := Real.sqrt_le_sqrt hle
  linarith

/-- |ov| = 2: 2√p + 2 ≤ 2√(2p−5) = 2√(d−1) при p ≥ 17
(d = 2(p−1) − 2; порог p ≥ 17 — как в Proposition 4.1(б)). -/
theorem ramanujan_arith_ov2 (p : ℕ) (hp : 17 ≤ p) :
    2 * Real.sqrt (p : ℝ) + 2 ≤ 2 * Real.sqrt ((2 * p - 5 : ℕ) : ℝ) := by
  have hcast : ((2 * p - 5 : ℕ) : ℝ) = 2 * (p : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega : 5 ≤ 2 * p)]
    push_cast
    ring
  rw [hcast]
  have hp' : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
  have hkey : 2 * Real.sqrt (p : ℝ) ≤ (p : ℝ) - 6 := by
    nlinarith [sq_nonneg (Real.sqrt (p : ℝ) - 3), Real.sq_sqrt hp0,
      Real.sqrt_nonneg (p : ℝ), hp']
  have hsq : (2 * Real.sqrt (p : ℝ) + 2) ^ 2 ≤ 4 * (2 * (p : ℝ) - 5) := by
    nlinarith [Real.sq_sqrt hp0, hkey]
  calc 2 * Real.sqrt (p : ℝ) + 2
      = Real.sqrt ((2 * Real.sqrt (p : ℝ) + 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (4 * (2 * (p : ℝ) - 5)) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (2 * (p : ℝ) - 5) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h4]

/-- Витрина P = 17: 2√17 + 2 ≤ 2√29. -/
theorem ramanujan_arith_17 : 2 * Real.sqrt 17 + 2 ≤ 2 * Real.sqrt 29 := by
  have h := ramanujan_arith_ov2 17 (by norm_num)
  have hc : ((2 * 17 - 5 : ℕ) : ℝ) = 29 := by norm_num
  rw [hc] at h
  exact h

/-- Витрина P = 7: 2√7 ≤ 2√11 (случай |ov| = 0). -/
theorem ramanujan_arith_7 : 2 * Real.sqrt 7 ≤ 2 * Real.sqrt 11 := by
  have h := ramanujan_arith_ov0 7 (by norm_num)
  have hc : ((2 * 7 - 3 : ℕ) : ℝ) = 11 := by norm_num
  rw [hc] at h
  exact h

/-- Итог для витрины: 2√17 + 2 ≤ 2√(d−1) = 2√29 (d = |T17| = 30). -/
theorem showcase17_bound :
    2 * Real.sqrt 17 + 2 ≤ 2 * Real.sqrt (((T17.card - 1 : ℕ) : ℝ)) := by
  have h : ((T17.card - 1 : ℕ) : ℝ) = 29 := by
    rw [T17_card]
    norm_num
  rw [h]
  exact ramanujan_arith_17

/-- Итог для витрины P = 7: 2√7 ≤ 2√(d−1) = 2√11 (d = |T7| = 12). -/
theorem showcase7_bound :
    2 * Real.sqrt 7 ≤ 2 * Real.sqrt (((T7.card - 1 : ℕ) : ℝ)) := by
  have h : ((T7.card - 1 : ℕ) : ℝ) = 11 := by
    rw [T7_card]
    norm_num
  rw [h]
  exact ramanujan_arith_7

end RdsRamanujan
