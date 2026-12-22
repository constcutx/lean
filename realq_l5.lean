import realq_l4
import param_power
import param_identity
import analytic_primitive

/-!
# realq_l5.lean — REALQ-L5: факторизация ζ_{K₅} = ζ·L(χ₅) и ЗАМЫКАНИЕ формулы L(1,χ₅) = 2·ln φ/√5

Продолжение REALQ-L4 (фазы 3 + 6a: юниты/регулятор/вычет, `realq_l4.lean`).
Следующий компонент плана `ath/research/realq_lean_report.md` §4 — **фаза 4**:
коэффициентное тождество a_n(K₅) = Σ_{d|n} χ₅(d) (Kummer–Dedekind классификация)
⟹ **ζ_{K₅}(s) = ζ(s)·L(s,χ₅)** на Re s > 1. Бонусом — **фаза 6b**: предельный переход
s → 1⁺ даёт L(1,χ₅) = Res ζ_{K₅} = 2·ln φ/√5 БЕЗУСЛОВНО, т.е. закрывает
`RealqL.realqLGoal5` (пункт №49 LEANIFY) — без фаз 5a/5b (лог-синусный маршрут
остаётся независимой альтернативой).

## Что закрыто в этом файле (0 sorry/axiom/admit/unsafe, namespace `RealqL5`)

§1. **QR-мост для вещественного случая c = −1**: корень X²−X−1 mod q
    (простое q ≠ 5) существует ⟺ (q/5) = 1 (`root_iff_legendreSym`);
    квадратичная взаимность (5/q) = (q/5) (5 ≡ 1 mod 4, `five_qr`);
    отдельный случай q = 2 ((2/5) = −1, корней нет).
§2. **Заземление KD**: 𝓞 K₅ = ℤ[ω] (`adjoin_top_theta`), exponent(ω) = 1,
    minpoly ℤ ω = X²−X−1.
§3. **Kummer–Dedekind классификация** (q — любое простое): расщепление
    (корень x: ровно два простых PsplitA ≠ PsplitB нормы q), инерция
    (корней нет: ровно один PinertKD нормы q²), разветвление q = 5
    ((X−3)² mod 5: ровно один PramifiedKD нормы 5) — с инерциями,
    нормами и cover-леммами.
§4. **Локальные факторы**: zetaCoeff K₅ (q^k) = Σ_{i=0}^k χ₅(q)^i
    (дихотомия legendreSym + QR-мост §1 + KD §3 + общий счёт идеалов
    `ParamPower.PowerCoeff.*`).
§5. **Коэффициентное тождество** (`coeffIdentityK5`) — индукция по n
    (порт §3 конвейеров coeff_identity*); **ФАКТОРИЗАЦИЯ ДЗЕТЫ**
    `zetaK5_factor`: ζ_{K₅}(s) = ζ(s)·L(s,χ₅) на Re s > 1.
§6. **ФАЗА 6b — ЗАМЫКАНИЕ №49**: `chi5_LFunction_one`:
    L(1,χ₅) = 2·ln φ/√5 БЕЗУСЛОВНО (умножение пределов s → 1⁺:
    (s−1)ζ_{K₅}(s) → Res ζ_{K₅} = 2 lnφ/√5 [realq_l4] и
    (s−1)ζ(s)·L(s,χ₅) → 1·L(1,χ₅)); следствие — `REALQ_L5_main`:
    `RealqL.realqLGoal5`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial
open scoped NumberField

namespace RealqL5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open RealqL3 RealqL4
open AnalyticFactor
open scoped Topology
open Filter

-- =====================================================================
-- §1. QR-МОСТ: КОРЕНЬ X²−X−1 mod q ⟺ χ₅(q) = (q/5) = 1
-- =====================================================================

/-- f₅(q) = X²−X−1 = X²−X+C(−1) над ZMod q (редукция fZ). -/
def f5mod (q : ℕ) : (ZMod q)[X] := X ^ 2 - X + C (-1 : ZMod q)

/-- Редукция fZ = X²−X+C(−1) mod q. -/
lemma fZ_map_zmod5 (q : ℕ) :
    (fZ).map (Int.castRingHom (ZMod q)) = f5mod q := by
  unfold fZ f5mod
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]

/-- x² − x + c = 0 ⟹ x² = x − c (в любом кольце). -/
lemma sq_eq_sub_c5 {R : Type*} [Ring R] {x c : R} (hx : x ^ 2 - x + c = 0) :
    x ^ 2 = x - c := by
  apply eq_sub_of_add_eq
  calc
    x ^ 2 + c = (x ^ 2 - x + c) + x := by noncomm_ring
    _ = x := by rw [hx, zero_add]

/-- x² = x в ZMod 2. -/
lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  have hx : (x.val : ZMod 2) = x := ZMod.natCast_zmod_val x
  have hcases : x.val = 0 ∨ x.val = 1 := by
    have hv : x.val < 2 := ZMod.val_lt x
    omega
  rw [← hx]
  rcases hcases with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num

/-- Над F₂ у X²−X−1 корней нет (x² = x, остаётся −1 = 1 ≠ 0). -/
lemma no_root_mod_two : ¬ ∃ x : ZMod 2, x ^ 2 - x + (-1 : ZMod 2) = 0 := by
  rintro ⟨x, hx⟩
  have hx2 : x ^ 2 = x := zmod2_sq x
  rw [hx2, sub_self, zero_add] at hx
  exact (by decide : (-1 : ZMod 2) ≠ 0) hx

/-- (2/5) = −1 (критерий Эйлера: 2² = 4 ≡ −1 mod 5). -/
lemma legendreSym_five_two : legendreSym 5 (((2 : ℕ)) : ℤ) = -1 := by
  have hc : ((legendreSym 5 (((2 : ℕ)) : ℤ) : ℤ) : ZMod 5) =
      (2 : ZMod 5) ^ (5 / 2) :=
    legendreSym.eq_pow (p := 5) (a := ((2 : ℕ) : ℤ))
  rw [show 5 / 2 = 2 by norm_num] at hc
  have h4 : (2 : ZMod 5) ^ 2 = (-1 : ZMod 5) := by decide
  rw [h4] at hc
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := ((2 : ℕ) : ℤ)) (by decide) with h1 | hm1
  · rw [h1] at hc
    exact absurd (by simpa using hc) (by decide)
  · exact hm1

/-- (2 : ZMod q) ≠ 0 для простого q ≠ 2. -/
lemma two_ne_zero_zmod5 {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  have hq2' : q = 2 := le_antisymm (Nat.le_of_dvd (by norm_num) hd)
    (Fact.out : q.Prime).two_le
  exact hq2 hq2'

/-- (4 : ZMod q) ≠ 0 для простого q ≠ 2. -/
lemma four_ne_zero_zmod5 {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (4 : ZMod q) ≠ 0 := by
  have h' : (2 : ZMod q) * (2 : ZMod q) ≠ 0 :=
    mul_ne_zero (two_ne_zero_zmod5 hq2) (two_ne_zero_zmod5 hq2)
  have hc4 : (2 : ZMod q) * (2 : ZMod q) = (4 : ZMod q) := by norm_num
  exact hc4 ▸ h'

/-- (5 : ZMod q) ≠ 0 для простого q ≠ 5. -/
lemma five_ne_zero_zmod5 {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5) : (5 : ZMod q) ≠ 0 := by
  intro hz
  have hd : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hz
  have hq5' : q = 5 := by
    have hle : q ≤ 5 := Nat.le_of_dvd (by norm_num) hd
    have h2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    interval_cases q <;> first | rfl | (norm_num at hd)
  exact hq5 hq5'

/-- корень X²−X−1 mod q ⟹ (2x−1)² = 5: 4(x²−x−1) + 5 = (2x−1)². -/
lemma fp_root_imp_five_sq {q : ℕ} {x : ZMod q}
    (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    ∃ c : ZMod q, c ^ 2 = (5 : ZMod q) := by
  refine ⟨2 * x - 1, ?_⟩
  calc
    (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
    _ = 4 * (x - (-1 : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c5 hx]
    _ = (5 : ZMod q) := by ring

/-- 5 — квадрат mod q ⟹ корень: x = (1+c)/2 (q ≠ 2). -/
lemma five_sq_imp_fp_root {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {c : ZMod q}
    (hc : c ^ 2 = (5 : ZMod q)) :
    ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0 := by
  let x : ZMod q := (1 + c) * (2 : ZMod q)⁻¹
  refine ⟨x, ?_⟩
  have h2i : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 :=
    mul_inv_cancel₀ (two_ne_zero_zmod5 (q := q) hq2)
  have h2x : 2 * x - 1 = c := by
    dsimp [x]
    calc
      2 * ((1 + c) * (2 : ZMod q)⁻¹) - 1 = (1 + c) * (2 * (2 : ZMod q)⁻¹) - 1 := by ring
      _ = (1 + c) * 1 - 1 := by rw [h2i]
      _ = c := by ring
  have hmain : (4 : ZMod q) * (x ^ 2 - x + (-1 : ZMod q)) = 0 := by
    calc
      (4 : ZMod q) * (x ^ 2 - x + (-1 : ZMod q))
          = (2 * x - 1) ^ 2 - (5 : ZMod q) := by ring
      _ = c ^ 2 - (5 : ZMod q) := by rw [h2x]
      _ = 0 := by rw [hc]; ring
  exact (mul_eq_zero.mp hmain).resolve_left (four_ne_zero_zmod5 (q := q) hq2)

/-- 5 — квадрат mod q ⟺ legendreSym q 5 = 1 (q ≠ 5). -/
lemma five_sq_iff_legendreSym {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5) :
    (∃ c : ZMod q, c ^ 2 = (5 : ZMod q)) ↔ legendreSym q (5 : ℤ) = 1 := by
  have hne : ((5 : ℤ) : ZMod q) ≠ 0 := by
    simpa using five_ne_zero_zmod5 (q := q) hq5
  constructor
  · rintro ⟨c, hc⟩
    refine (legendreSym.eq_one_iff q hne).mpr ?_
    exact (isSquare_iff_exists_sq ((5 : ℤ) : ZMod q)).mpr ⟨c, by simpa using hc.symm⟩
  · intro hl
    have his := (legendreSym.eq_one_iff q hne).mp hl
    rcases (isSquare_iff_exists_sq ((5 : ℤ) : ZMod q)).mp his with ⟨r, hr⟩
    exact ⟨r, by simpa using hr.symm⟩

/-- Квадратичная взаимность: (5/q) = (q/5) (5 ≡ 1 mod 4, q нечётно). -/
lemma five_qr {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) :
    legendreSym q (5 : ℤ) = legendreSym 5 (q : ℤ) := by
  have hrec := legendreSym.quadratic_reciprocity' (p := 5) (q := q) (by norm_num) hq2
  have h1 : ((-1 : ℤ) ^ (5 / 2 * (q / 2))) = 1 := by
    rw [show 5 / 2 = 2 by norm_num]
    rw [pow_mul]
    norm_num
  rw [h1, one_mul] at hrec
  exact hrec

/-- **ГЛАВНЫЙ QR-МОСТ**: корень X²−X−1 mod q ⟺ χ₅(q) = (q/5) = 1
(любое простое q ≠ 5, включая q = 2: (2/5) = −1 и корней нет). -/
theorem root_iff_legendreSym (q : ℕ) [Fact q.Prime] (hq5 : q ≠ 5) :
    (∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) ↔ legendreSym 5 (q : ℤ) = 1 := by
  by_cases hq2 : q = 2
  · subst q
    have hnr := no_root_mod_two
    constructor
    · intro h
      exact absurd h hnr
    · intro h
      rw [legendreSym_five_two] at h
      norm_num at h
  · calc
      (∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0)
          ↔ ∃ c : ZMod q, c ^ 2 = (5 : ZMod q) := by
        constructor
        · rintro ⟨x, hx⟩
          exact fp_root_imp_five_sq hx
        · rintro ⟨c, hc⟩
          exact five_sq_imp_fp_root hq2 hc
      _ ↔ legendreSym q (5 : ℤ) = 1 := five_sq_iff_legendreSym hq5
      _ ↔ legendreSym 5 (q : ℤ) = 1 := by rw [five_qr hq2]

/-- χ₅(q) = −1 ⟹ корней X²−X−1 mod q нет. -/
lemma no_root_of_legendreSym_neg {q : ℕ} [Fact q.Prime] (hq5 : q ≠ 5)
    (h : legendreSym 5 (q : ℤ) = -1) :
    ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0 := by
  intro hr
  have h1 := (root_iff_legendreSym q hq5).mp hr
  rw [h1] at h
  norm_num at h

/-- χ₅(5) = 0 (разветвление): chiNat 5 5 = 0. -/
lemma chiNat5_self : chiNat 5 5 = 0 := by
  unfold AnalyticFactor.chiNat
  rw [show ((5 : ℕ) : ZMod 5) = 0 by decide]
  simp

-- =====================================================================
-- §2. ЗАЗЕМЛЕНИЕ KD: 𝓞 K₅ = ℤ[ω], exponent = 1, minpoly ℤ ω = fZ
-- =====================================================================

section ground_base

/-- ((k : 𝓞 K₅) : K₅) = (k : K₅). -/
lemma coe_intCast_ringOfIntegers (k : ℤ) : ((k : 𝓞 K5) : K5) = (k : K5) := rfl

/-- alg(k) = (k : K₅). -/
lemma alg_rat_int (k : ℤ) : algebraMap ℚ K5 (k : ℚ) = (k : K5) := by norm_num

/-- int_elem k = (k : 𝓞 K₅). -/
lemma int_elem_eq_intCast (k : ℤ) : int_elem k = (k : 𝓞 K5) := by
  apply Subtype.ext
  change algebraMap ℚ K5 (k : ℚ) = ((k : 𝓞 K5) : K5)
  rw [coe_intCast_ringOfIntegers]
  exact alg_rat_int k

/-- представление целого в 𝓞-терминах: x0 = (a : 𝓞) + (b : 𝓞)·ω. -/
lemma integral_basis_internal (x0 : 𝓞 K5) : ∃ a b : ℤ,
    x0 = int_elem a + int_elem b * omega_int := by
  rcases integral_basis_coord x0 with ⟨a, b, hx⟩
  refine ⟨a, b, ?_⟩
  apply Subtype.ext
  change (x0 : K5) = (int_elem a : K5) + (int_elem b : K5) * omega
  rw [hx]
  simp [alg_rat_int]

/-- ℤ[ω] = ⊤ (𝓞 K₅ = ℤ[ω]). -/
lemma adjoin_top_theta : Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K5)) = ⊤ := by
  apply Algebra.eq_top_iff.2
  intro x0
  rcases integral_basis_internal x0 with ⟨a, b, hx⟩
  let S : Subalgebra ℤ (𝓞 K5) := Algebra.adjoin ℤ ({omega_int} : Set (𝓞 K5))
  have hSt : omega_int ∈ S := by
    exact Algebra.self_mem_adjoin_singleton (R := ℤ) (x := omega_int)
  have hScalar (k : ℤ) : (k : 𝓞 K5) ∈ S := by
    simpa using (S.algebraMap_mem k)
  rw [hx, int_elem_eq_intCast a, int_elem_eq_intCast b]
  exact S.add_mem (hScalar a) (S.mul_mem (hScalar b) hSt)

/-- exponent(ω) = 1. -/
lemma exponent_omega_int_one : RingOfIntegers.exponent omega_int = 1 :=
  (RingOfIntegers.exponent_eq_one_iff (θ := omega_int)).mpr adjoin_top_theta

/-- q ∤ exponent(ω) для любого простого q (применимость KD). -/
lemma exponent_theta_not_dvd {q : ℕ} [Fact q.Prime] :
    ¬ q ∣ RingOfIntegers.exponent omega_int := by
  rw [exponent_omega_int_one]
  intro h
  have hq1 : q = 1 := Nat.dvd_one.mp h
  have hq2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  omega

/-- 𝓞 K₅ бесконечно (свободный ℤ-модуль ненулевого ранга). -/
instance instInfinite_ringOfIntegers : Infinite (𝓞 K5) :=
  Module.Free.infinite ℤ (𝓞 K5)

/-- map (fZ) в ℚ = fQ(−1). -/
lemma fZ_map_rat5 : (fZ).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (-1) := by
  unfold fZ QuadGeneric.fQ
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]

/-- aeval ω fZ = 0. -/
lemma aeval_theta_fZ5 : Polynomial.aeval omega_int (fZ) = 0 := by
  have hsub : (omega_int : 𝓞 K5) ^ 2 - omega_int + (-1 : 𝓞 K5) = 0 := by
    apply Subtype.ext
    change (omega : K5) ^ 2 - omega + (-1 : K5) = 0
    have h := omega_sq_sub'
    rw [show (omega : K5) ^ 2 - omega - 1 = omega ^ 2 - omega + (-1 : K5) by ring] at h
    exact h
  simpa [fZ, Polynomial.aeval_def] using hsub

/-- ω цел над ℤ. -/
lemma theta_isIntegral5 : IsIntegral ℤ omega_int :=
  ⟨fZ, fZ_monic, aeval_theta_fZ5⟩

/-- minpoly ℤ ω = fZ (целозамкнутость ℤ). -/
lemma minpolyZ_eq_fZ5 : minpoly ℤ omega_int = fZ := by
  have hfl := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (S := 𝓞 K5)
    ℚ K5 (s := omega_int) theta_isIntegral5
  have hmap : (minpoly ℤ omega_int).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (-1) := by
    simpa [minpoly_omega] using hfl.symm
  have hpZmap : (fZ).map (algebraMap ℤ ℚ) = QuadGeneric.fQ (-1) := fZ_map_rat5
  have hmapeq : (minpoly ℤ omega_int).map (algebraMap ℤ ℚ) =
      (fZ).map (algebraMap ℤ ℚ) := by
    rw [hmap, hpZmap]
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (by
    intro a b hab
    exact Rat.intCast_injective (by simpa [algebraMap_int_eq] using hab)) hmapeq)

/-- map minpoly ℤ ω = f5mod q. -/
lemma minpoly_map_eq_f5mod (q : ℕ) :
    map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int) = f5mod q := by
  rw [minpolyZ_eq_fZ5]
  exact fZ_map_zmod5 q

end ground_base

-- =====================================================================
-- §3. Kummer–Dedekind КЛАССИФИКАЦИЯ (K = K₅, θ = ω)
-- =====================================================================

section kd

variable {q : ℕ} [Fact q.Prime]

/-- (−X + C c) степени 1 (c = −1). -/
lemma lin_natDegree5 : (-X + C (-1 : ZMod q) : (ZMod q)[X]).natDegree = 1 := by
  have hlin : (-X + C (-1 : ZMod q) : (ZMod q)[X]) = -(X - C (-1 : ZMod q)) := by ring
  rw [hlin, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

/-- deg f5mod q = 2. -/
lemma f5mod_natDegree : (f5mod q).natDegree = 2 := by
  unfold f5mod
  have hdegX2 : (X ^ 2 : (ZMod q)[X]).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (n := 2) (r := (0 : ZMod q)))
  rw [show (X ^ 2 - X + C (-1 : ZMod q) : (ZMod q)[X]) =
      (X ^ 2 : (ZMod q)[X]) + (-X + C (-1 : ZMod q)) by ring]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (q := (-X + C (-1 : ZMod q) : (ZMod q)[X]))]
  · exact hdegX2
  · rw [lin_natDegree5, hdegX2]
    norm_num

/-- f5mod q монический. -/
lemma f5mod_monic : (f5mod q).Monic := by
  unfold Monic leadingCoeff
  rw [f5mod_natDegree]
  have hrewrite : f5mod q = (X ^ 2 : (ZMod q)[X]) + (-X + C (-1 : ZMod q)) := by
    unfold f5mod
    ring
  rw [hrewrite, Polynomial.coeff_add]
  have hX2 : ((X ^ 2 : (ZMod q)[X])).coeff 2 = 1 := by
    rw [Polynomial.coeff_X_pow]
    simp
  rw [hX2]
  have hlin0 : (-X + C (-1 : ZMod q) : (ZMod q)[X]).coeff 2 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [lin_natDegree5]; norm_num)
  rw [hlin0]
  simp

/-- f5mod q ≠ 0. -/
lemma f5mod_ne_zero : f5mod q ≠ 0 := by
  intro h
  have hd : (f5mod q).natDegree = 0 := by simp [h]
  rw [f5mod_natDegree] at hd
  norm_num at hd

/-- второй корень: x корень ⟹ 1−x корень. -/
lemma second_root5 {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    (1 - x) ^ 2 - (1 - x) + (-1 : ZMod q) = 0 := by
  calc
    (1 - x) ^ 2 - (1 - x) + (-1 : ZMod q) = x ^ 2 - x + (-1 : ZMod q) := by ring
    _ = 0 := hx

/-- f5mod q = (X−x)(X−(1−x)) при корне x. -/
lemma f5mod_splits {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    f5mod q = (X - C x) * (X - C (1 - x)) := by
  have hsum : x + (1 - x) = (1 : ZMod q) := by ring
  have hprod : x * (1 - x) = (-1 : ZMod q) := by
    calc
      x * (1 - x) = x - x ^ 2 := by ring
      _ = x - (x - (-1 : ZMod q)) := by rw [sq_eq_sub_c5 hx]
      _ = (-1 : ZMod q) := by ring
  have hmain : (X - C x) * (X - C (1 - x))
      = (X : (ZMod q)[X]) ^ 2 - X + C (-1 : ZMod q) := by
    calc
      (X - C x) * (X - C (1 - x))
          = X * X - X * C (1 - x) - C x * X + C x * C (1 - x) := by ring
      _ = (X : (ZMod q)[X]) ^ 2 - C (1 - x) * X - C x * X + C (x * (1 - x)) := by
            rw [← pow_two, mul_comm (X : (ZMod q)[X]) (C (1 - x)), ← Polynomial.C_mul]
      _ = (X : (ZMod q)[X]) ^ 2 - (C (1 - x) + C x) * X + C (x * (1 - x)) := by ring
      _ = (X : (ZMod q)[X]) ^ 2 - C ((1 - x) + x) * X + C (x * (1 - x)) := by
            rw [← Polynomial.C_add]
      _ = (X : (ZMod q)[X]) ^ 2 - C (x + (1 - x)) * X + C (x * (1 - x)) := by
            rw [add_comm (1 - x) x]
      _ = (X : (ZMod q)[X]) ^ 2 - X + C (-1 : ZMod q) := by
            rw [hsum, hprod, Polynomial.C_1]
            simp
  unfold f5mod
  exact hmain.symm

/-- x ≠ 1−x при q ≠ 5 (иначе 2x−1 = 0 ⟹ 5 = 0 mod q). -/
lemma root_ne_conj5 (hq5 : q ≠ 5) {x : ZMod q}
    (hx : x ^ 2 - x + (-1 : ZMod q) = 0) (hxeq : x = 1 - x) : False := by
  have hd : (2 * x - 1) ^ 2 = (5 : ZMod q) := by
    calc
      (2 * x - 1) ^ 2 = 4 * x ^ 2 - 4 * x + 1 := by ring
      _ = 4 * (x - (-1 : ZMod q)) - 4 * x + 1 := by rw [sq_eq_sub_c5 hx]
      _ = (5 : ZMod q) := by ring
  have hxx : x + x = 1 := by
    calc
      x + x = (1 - x) + x := by exact congrArg (fun t : ZMod q => t + x) hxeq
      _ = 1 := by ring
  have h2x : 2 * x = 1 := by
    calc
      2 * x = x + x := by ring
      _ = 1 := hxx
  have hd0 : 2 * x - 1 = 0 := by
    calc
      2 * x - 1 = 1 - 1 := by rw [h2x]
      _ = 0 := by norm_num
  have h0 : (5 : ZMod q) = 0 := by
    rw [← hd, hd0]
    ring
  exact five_ne_zero_zmod5 hq5 h0

/-- нет корней ⟹ f5mod q неприводим (deg 2). -/
lemma f5mod_irreducible_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) :
    Irreducible (f5mod q) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f5mod_natDegree]
    norm_num
  · intro x hx
    apply hnroot
    refine ⟨x, ?_⟩
    simpa [f5mod] using hx

/-- f5mod q ∈ monicFactorsMod ω q (нет корней). -/
lemma f5mod_mem_monicFactors_of_no_root
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) :
    f5mod q ∈ RingOfIntegers.monicFactorsMod omega_int q := by
  change f5mod q ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff (f5mod_ne_zero)]
  exact ⟨f5mod_irreducible_of_no_root hnroot, f5mod_monic, dvd_rfl⟩

/-- (X−Cx) ∈ monicFactorsMod ω q при корне x. -/
lemma split_factorA_mem {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    (X - C x) ∈ RingOfIntegers.monicFactorsMod omega_int q := by
  change (X - C x) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [f5mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C x, Polynomial.monic_X_sub_C x, ⟨X - C (1 - x), rfl⟩⟩

/-- (X−C(1−x)) ∈ monicFactorsMod ω q при корне x. -/
lemma split_factorB_mem {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    (X - C (1 - x)) ∈ RingOfIntegers.monicFactorsMod omega_int q := by
  change (X - C (1 - x)) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int))).toFinset
  rw [minpoly_map_eq_f5mod q]
  rw [f5mod_splits hx]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C (1 - x), Polynomial.monic_X_sub_C (1 - x),
    ⟨X - C x, by rw [mul_comm]⟩⟩

/-- (X−C r) ∈ monicFactorsMod ω 5 при двойном корне r (q = 5). -/
lemma ram_factor_mem (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) :
    (X - C r) ∈ RingOfIntegers.monicFactorsMod omega_int 5 := by
  change (X - C r) ∈ (UniqueFactorizationMonoid.normalizedFactors
    (map (Int.castRingHom (ZMod 5)) (minpoly ℤ omega_int))).toFinset
  rw [minpoly_map_eq_f5mod 5]
  rw [← hr]
  rw [pow_two]
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_normalizedFactors_iff
    (mul_ne_zero (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero)]
  exact ⟨Polynomial.irreducible_X_sub_C r, Polynomial.monic_X_sub_C r, ⟨X - C r, rfl⟩⟩

/-- монический неприводимый Q ∈ normalizedFactors A, A неприводим монический ⟹ Q = A. -/
lemma monic_irred_eq_of_mem_normalizedFactors5 {F : Type} [Field F] [DecidableEq F]
    {A Q : F[X]} (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors A).toFinset)
    (hA : Irreducible A) (hAm : A.Monic) : Q = A := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors A :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F) hA.ne_zero).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  exact Polynomial.eq_of_monic_of_associated hQmon hAm
    (associated_of_dvd_dvd hQdvd (hQirr.dvd_symm hA hQdvd))

/-- монический неприводимый Q | A·B ⟹ Q = A ∨ Q = B. -/
lemma monic_irred_mem_dvd5 {F : Type} [Field F] [DecidableEq F] {A B Q : F[X]}
    (hQm : Q ∈ (UniqueFactorizationMonoid.normalizedFactors (A * B)).toFinset)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : Irreducible A) (hB : Irreducible B)
    (hAm : A.Monic) (hBm : B.Monic) : Q = A ∨ Q = B := by
  have hQms : Q ∈ UniqueFactorizationMonoid.normalizedFactors (A * B) :=
    Multiset.mem_toFinset.mp hQm
  have hfac := (Polynomial.mem_normalizedFactors_iff (R := F)
    (mul_ne_zero hA0 hB0)).mp hQms
  rcases hfac with ⟨hQirr, hQmon, hQdvd⟩
  have hQpri : Prime Q := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hQirr
  rcases hQpri.dvd_or_dvd hQdvd with hQA | hQB
  · left
    exact Polynomial.eq_of_monic_of_associated hQmon hAm
      (associated_of_dvd_dvd hQA (hQirr.dvd_symm hA hQA))
  · right
    exact Polynomial.eq_of_monic_of_associated hQmon hBm
      (associated_of_dvd_dvd hQB (hQirr.dvd_symm hB hQB))

/-- классификация: монический фактор minpoly mod q (нет корней) = f5mod q. -/
lemma inert_classify
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int))).toFinset) :
    Q = f5mod q := by
  rw [minpoly_map_eq_f5mod q] at hQ
  exact monic_irred_eq_of_mem_normalizedFactors5 (A := f5mod q) hQ
    (f5mod_irreducible_of_no_root hnroot) (f5mod_monic)

/-- классификация: монический фактор minpoly mod q (корень x) = X−x или X−(1−x). -/
lemma split_classify {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) {Q : (ZMod q)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod q)) (minpoly ℤ omega_int))).toFinset) :
    Q = X - C x ∨ Q = X - C (1 - x) := by
  rw [minpoly_map_eq_f5mod q] at hQ
  rw [f5mod_splits hx] at hQ
  exact monic_irred_mem_dvd5 (F := ZMod q) (A := X - C x) (B := X - C (1 - x)) hQ
    (Polynomial.monic_X_sub_C x).ne_zero (Polynomial.monic_X_sub_C (1 - x)).ne_zero
    (Polynomial.irreducible_X_sub_C x) (Polynomial.irreducible_X_sub_C (1 - x))
    (Polynomial.monic_X_sub_C x) (Polynomial.monic_X_sub_C (1 - x))

/-- классификация: монический фактор minpoly mod 5 (двойной корень r) = X−r. -/
lemma ram_classify (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) {Q : (ZMod 5)[X]}
    (hQ : Q ∈ (UniqueFactorizationMonoid.normalizedFactors
      (map (Int.castRingHom (ZMod 5)) (minpoly ℤ omega_int))).toFinset) :
    Q = X - C r := by
  rw [minpoly_map_eq_f5mod 5] at hQ
  rw [← hr] at hQ
  rw [pow_two] at hQ
  rcases monic_irred_mem_dvd5 (F := ZMod 5) (A := X - C r) (B := X - C r) hQ
    (Polynomial.monic_X_sub_C r).ne_zero (Polynomial.monic_X_sub_C r).ne_zero
    (Polynomial.irreducible_X_sub_C r) (Polynomial.irreducible_X_sub_C r)
    (Polynomial.monic_X_sub_C r) (Polynomial.monic_X_sub_C r) with h | h
  · exact h
  · exact h

/-- тип «простой идеал над (q)». -/
abbrev OverQ5 (q : ℕ) [Fact q.Prime] : Type :=
  (Ideal.span ({(q : ℤ)} : Set ℤ)).primesOver (𝓞 K5)

/-- IsPrime-свидетель элемента OverQ5. -/
lemma isPrime_of_over (Q : OverQ5 q) : (Q : Ideal (𝓞 K5)).IsPrime := Q.2.1

/-- LiesOver-свидетель элемента OverQ5. -/
lemma liesOver_of_over (Q : OverQ5 q) :
    (Q : Ideal (𝓞 K5)).LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := Q.2.2

/-- простой идеал над (q) при отсутствии корней (единственный; KD). -/
def PinertKD (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) : OverQ5 q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5) (θ := omega_int)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨f5mod q, f5mod_mem_monicFactors_of_no_root (q := q) hnroot⟩

/-- первый расщепляющий идеал над (q): фактор X−x. -/
def PsplitA {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) : OverQ5 q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5) (θ := omega_int)
    (p := q) (exponent_theta_not_dvd (q := q))).symm ⟨X - C x, split_factorA_mem hx⟩

/-- второй расщепляющий идеал над (q): фактор X−(1−x). -/
def PsplitB {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) : OverQ5 q :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5) (θ := omega_int)
    (p := q) (exponent_theta_not_dvd (q := q))).symm
      ⟨X - C (1 - x), split_factorB_mem hx⟩

/-- разветвлённый идеал над (5): фактор X−r (r — двойной корень). -/
def PramifiedKD (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) : OverQ5 5 :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5) (θ := omega_int)
    (p := 5) (exponent_theta_not_dvd (q := 5))).symm ⟨X - C r, ram_factor_mem r hr⟩

/-- классификация: любой простой над (q) равен PinertKD (нет корней). -/
lemma primesOver_inert_eq
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) (P : OverQ5 q) :
    P = PinertKD (q := q) hnroot := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5)
    (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = f5mod q := inert_classify hnroot hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨f5mod q, f5mod_mem_monicFactors_of_no_root hnroot⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PinertKD (q := q) hnroot := rfl

/-- классификация: любой простой над (q) равен PsplitA или PsplitB. -/
lemma primesOver_split_eq {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0)
    (P : OverQ5 q) :
    P = PsplitA (q := q) hx ∨ P = PsplitB (q := q) hx := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5)
    (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
  rcases h : e P with ⟨Q, hQm⟩
  have hQclass : Q = X - C x ∨ Q = X - C (1 - x) := split_classify hx hQm
  rcases hQclass with hQa | hQb
  · left
    calc
      P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
      _ = e.symm ⟨X - C x, split_factorA_mem hx⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQa)
      _ = PsplitA (q := q) hx := rfl
  · right
    calc
      P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
      _ = e.symm ⟨X - C (1 - x), split_factorB_mem hx⟩ := by
        apply congrArg (Equiv.symm e)
        exact h.trans (Subtype.ext hQb)
      _ = PsplitB (q := q) hx := rfl

/-- классификация: любой простой над (5) равен PramifiedKD (двойной корень r). -/
lemma primesOver_ram_eq (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) (P : OverQ5 5) :
    P = PramifiedKD r hr := by
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5)
    (θ := omega_int) (p := 5) (exponent_theta_not_dvd (q := 5))
  rcases h : e P with ⟨Q, hQm⟩
  have hQeq : Q = X - C r := ram_classify r hr hQm
  calc
    P = e.symm (e P) := (Equiv.symm_apply_apply e P).symm
    _ = e.symm ⟨X - C r, ram_factor_mem r hr⟩ := by
      apply congrArg (Equiv.symm e)
      exact h.trans (Subtype.ext hQeq)
    _ = PramifiedKD r hr := rfl

/-- инерция PinertKD = 2. -/
lemma PinertKD_inertia
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) :
    (((PinertKD (q := q) hnroot : OverQ5 q) : Ideal (𝓞 K5)).inertiaDeg ℤ) = 2 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5) (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := f5mod q) (f5mod_mem_monicFactors_of_no_root hnroot)
  rw [f5mod_natDegree] at h'
  simpa [PinertKD] using h'

/-- инерция PsplitA = 1. -/
lemma PsplitA_inertia {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    (((PsplitA (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5) (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C x) (split_factorA_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitA] using h'

/-- инерция PsplitB = 1. -/
lemma PsplitB_inertia {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    (((PsplitB (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5) (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
    (Q := X - C (1 - x)) (split_factorB_mem hx)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PsplitB] using h'

/-- инерция PramifiedKD = 1. -/
lemma PramifiedKD_inertia (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) :
    (((PramifiedKD r hr : OverQ5 5) : Ideal (𝓞 K5)).inertiaDeg ℤ) = 1 := by
  have h' := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    (K := K5) (θ := omega_int) (p := 5) (exponent_theta_not_dvd (q := 5))
    (Q := X - C r) (ram_factor_mem r hr)
  rw [Polynomial.natDegree_X_sub_C] at h'
  simpa [PramifiedKD] using h'

/-- absNorm PinertKD = q² (инертный случай). -/
lemma PinertKD_norm
    (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0) :
    Ideal.absNorm ((PinertKD (q := q) hnroot : OverQ5 q) : Ideal (𝓞 K5)) = q ^ 2 := by
  let P : Ideal (𝓞 K5) := (PinertKD (q := q) hnroot : OverQ5 q)
  haveI : P.IsPrime := (PinertKD (q := q) hnroot : OverQ5 q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) :=
    (PinertKD (q := q) hnroot : OverQ5 q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PinertKD_inertia hnroot]

/-- absNorm PsplitA = q. -/
lemma PsplitA_norm {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    Ideal.absNorm ((PsplitA (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) = q := by
  let P : Ideal (𝓞 K5) := (PsplitA (q := q) hx : OverQ5 q)
  haveI : P.IsPrime := (PsplitA (q := q) hx : OverQ5 q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) :=
    (PsplitA (q := q) hx : OverQ5 q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitA_inertia hx]
  norm_num

/-- absNorm PsplitB = q. -/
lemma PsplitB_norm {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    Ideal.absNorm ((PsplitB (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) = q := by
  let P : Ideal (𝓞 K5) := (PsplitB (q := q) hx : OverQ5 q)
  haveI : P.IsPrime := (PsplitB (q := q) hx : OverQ5 q).2.1
  haveI : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) :=
    (PsplitB (q := q) hx : OverQ5 q).2.2
  rw [← Ideal.pow_inertiaDeg (p := q) (P := P)]
  rw [PsplitB_inertia hx]
  norm_num

/-- absNorm PramifiedKD = 5. -/
lemma PramifiedKD_norm (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5) :
    Ideal.absNorm ((PramifiedKD r hr : OverQ5 5) : Ideal (𝓞 K5)) = 5 := by
  let P : Ideal (𝓞 K5) := (PramifiedKD r hr : OverQ5 5)
  haveI : P.IsPrime := (PramifiedKD r hr : OverQ5 5).2.1
  haveI : P.LiesOver (Ideal.span ({(5 : ℤ)} : Set ℤ)) :=
    (PramifiedKD r hr : OverQ5 5).2.2
  rw [← Ideal.pow_inertiaDeg (p := 5) (P := P)]
  rw [PramifiedKD_inertia r hr]
  norm_num

/-- PsplitA ≠ PsplitB (x ≠ 1−x при q ≠ 5). -/
lemma PsplitA_ne_PsplitB (hq5 : q ≠ 5) {x : ZMod q}
    (hx : x ^ 2 - x + (-1 : ZMod q) = 0) :
    ((PsplitA (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) ≠
      ((PsplitB (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) := by
  intro h
  have hS : (PsplitA (q := q) hx : OverQ5 q) = PsplitB (q := q) hx := by
    apply Subtype.ext
    exact h
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (K := K5)
    (θ := omega_int) (p := q) (exponent_theta_not_dvd (q := q))
  have hEq : (e (PsplitA (q := q) hx : OverQ5 q)).1 = (e (PsplitB (q := q) hx : OverQ5 q)).1 := by
    exact congrArg (fun x : OverQ5 q => (e x).1) hS
  have hfac : (X - C x : (ZMod q)[X]) = X - C (1 - x) := by
    simpa [PsplitA, PsplitB] using hEq
  have hcoeff := congrArg (fun q0 : (ZMod q)[X] => q0.coeff 0) hfac
  have hxeq : x = 1 - x := by
    apply neg_injective
    simpa using hcoeff
  exact (root_ne_conj5 hq5 hx) hxeq

end kd

-- =====================================================================
-- §4. ДВОЙНОЙ КОРЕНЬ mod 5 И COVER-ЛЕММЫ
-- =====================================================================

/-- Двойной корень mod 5: (X−3)² = X²−X−1 = f5mod 5
(2·3 = 6 ≡ 1, 3² = 9 ≡ −1 mod 5). -/
lemma five_sq_double_root : (X - C (3 : ZMod 5)) ^ 2 = f5mod 5 := by
  have hsum : (3 : ZMod 5) + 3 = 1 := by decide
  have hprod : (3 : ZMod 5) * 3 = (-1 : ZMod 5) := by decide
  unfold f5mod
  calc
    (X - C (3 : ZMod 5)) ^ 2 = (X - C (3 : ZMod 5)) * (X - C (3 : ZMod 5)) := by rw [pow_two]
    _ = X ^ 2 - (C (3 : ZMod 5) + C (3 : ZMod 5)) * X +
        C (3 : ZMod 5) * C (3 : ZMod 5) := by ring
    _ = X ^ 2 - C ((3 : ZMod 5) + 3) * X + C ((3 : ZMod 5) * 3) := by
          rw [← Polynomial.C_add, ← Polynomial.C_mul]
    _ = X ^ 2 - X + C (-1 : ZMod 5) := by
          rw [hsum, hprod, Polynomial.C_1]
          simp

section cover

variable {q : ℕ} [Fact q.Prime]

/-- cover-конверсия РАСЩЕПЛЕНИЯ. -/
lemma cover_split5 {x : ZMod q} (hx : x ^ 2 - x + (-1 : ZMod q) = 0)
    (Q : Ideal (𝓞 K5)) (hpr : Q.IsPrime)
    (hlie : Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    Q = ((PsplitA (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) ∨
      Q = ((PsplitB (q := q) hx : OverQ5 q) : Ideal (𝓞 K5)) := by
  rcases primesOver_split_eq (q := q) hx (⟨Q, hpr, hlie⟩ : OverQ5 q) with hA | hB
  · left
    exact congrArg (fun t : OverQ5 q => (t : Ideal (𝓞 K5))) hA
  · right
    exact congrArg (fun t : OverQ5 q => (t : Ideal (𝓞 K5))) hB

/-- cover-конверсия ИНЕРЦИИ. -/
lemma cover_inert5 (hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0)
    (Q : Ideal (𝓞 K5)) (hpr : Q.IsPrime)
    (hlie : Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ))) :
    Q = ((PinertKD (q := q) hnroot : OverQ5 q) : Ideal (𝓞 K5)) := by
  have hQ' := primesOver_inert_eq (q := q) hnroot (⟨Q, hpr, hlie⟩ : OverQ5 q)
  exact congrArg (fun t : OverQ5 q => (t : Ideal (𝓞 K5))) hQ'

/-- cover-конверсия РАЗВЕТВЛЕНИЯ (q = 5). -/
lemma cover_ram5 (r : ZMod 5) (hr : (X - C r) ^ 2 = f5mod 5)
    (Q : Ideal (𝓞 K5)) (hpr : Q.IsPrime)
    (hlie : Q.LiesOver (Ideal.span ({(5 : ℤ)} : Set ℤ))) :
    Q = ((PramifiedKD r hr : OverQ5 5) : Ideal (𝓞 K5)) := by
  have hQ' := primesOver_ram_eq r hr (⟨Q, hpr, hlie⟩ : OverQ5 5)
  exact congrArg (fun t : OverQ5 5 => (t : Ideal (𝓞 K5))) hQ'

end cover

-- =====================================================================
-- §5. ЛОКАЛЬНЫЕ ФАКТОРЫ: zetaCoeff K₅(q^k) = Σ χ₅(q)^i
-- =====================================================================

/-- Σ_{i=0}^k 0^i = 1 (0⁰ = 1; остальные члены нулевые). -/
lemma sum_zero_pow_range5 (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (0 : ℂ) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [pow_succ]

/-- **ЛОКАЛЬНЫЕ ФОРМУЛЫ ПРОСТЫХ СТЕПЕНЕЙ (закрытие кирпича G4 для K₅)**:
для любого простого q и k: zetaCoeff K₅(q^k) = Σ_{i=0}^k χ₅(q)^i. -/
theorem local_power5 (q : ℕ) [Fact q.Prime] (k : ℕ) :
    zetaCoeff K5 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 5 q) ^ i := by
  by_cases hq5 : q = 5
  · -- разветвление q = 5: (X−3)² = f5mod 5; один простой P нормы 5
    subst q
    let P : Ideal (𝓞 K5) := ((PramifiedKD (3 : ZMod 5) five_sq_double_root : OverQ5 5) :
      Ideal (𝓞 K5))
    have hPnorm : Ideal.absNorm P = 5 := by
      simpa [P] using (PramifiedKD_norm (r := (3 : ZMod 5)) five_sq_double_root)
    have hPcover : ∀ (Q : Ideal (𝓞 K5)), Q.IsPrime →
        Q.LiesOver (Ideal.span ({(5 : ℤ)} : Set ℤ)) → Q = P := by
      intro Q hpr hlie
      simpa [P] using (cover_ram5 (r := (3 : ZMod 5)) five_sq_double_root Q hpr hlie)
    have hz : zetaCoeff K5 (5 ^ k) = (1 : ℂ) := by
      unfold zetaCoeff
      rw [ParamPower.PowerCoeff.aK_ramified_pow_general (K := K5) (q := 5) (by norm_num)
        P hPnorm hPcover k]
      norm_num
    calc
      zetaCoeff K5 (5 ^ k) = (1 : ℂ) := hz
      _ = ∑ i ∈ Finset.range (k + 1), (chiNat 5 5) ^ i := by
        rw [chiNat5_self]
        exact (sum_zero_pow_range5 k).symm
  · -- дихотомия χ₅(q) = ±1
    have hne : ((q : ℤ) : ZMod 5) ≠ 0 := by
      intro hz
      have hd : 5 ∣ q := (ZMod.natCast_eq_zero_iff q 5).mp hz
      have hqeq : q = 5 := by
        rcases Nat.Prime.eq_one_or_self_of_dvd (Fact.out : q.Prime) (m := 5) hd with h1 | h5
        · exact absurd h1 (by norm_num)
        · exact h5.symm
      exact hq5 hqeq
    rcases legendreSym.eq_one_or_neg_one (p := 5) (a := (q : ℤ)) (by exact_mod_cast hne)
      with hχ1 | hχm1
    · -- расщепление: χ₅(q) = 1 ⟹ корень есть ⟹ ровно два простых нормы q
      have hroot : ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0 :=
        (root_iff_legendreSym q hq5).mpr hχ1
      rcases hroot with ⟨x, hx⟩
      have hχ1c : chiNat 5 q = (1 : ℂ) := by
        rw [chiNat_eq_legendreSym, hχ1]
        norm_num
      let A : Ideal (𝓞 K5) := ((PsplitA (q := q) hx : OverQ5 q) : Ideal (𝓞 K5))
      let B : Ideal (𝓞 K5) := ((PsplitB (q := q) hx : OverQ5 q) : Ideal (𝓞 K5))
      have hAnorm : Ideal.absNorm A = q := by
        simpa [A] using (PsplitA_norm (q := q) hx)
      have hBnorm : Ideal.absNorm B = q := by
        simpa [B] using (PsplitB_norm (q := q) hx)
      have hApr : A.IsPrime := by
        simpa [A] using (PsplitA (q := q) hx : OverQ5 q).2.1
      have hBpr : B.IsPrime := by
        simpa [B] using (PsplitB (q := q) hx : OverQ5 q).2.1
      have hAB : A ≠ B := by
        simpa [A, B] using (PsplitA_ne_PsplitB (q := q) hq5 hx)
      have hcover : ∀ (Q : Ideal (𝓞 K5)), Q.IsPrime →
          Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = A ∨ Q = B := by
        intro Q hpr hlie
        rcases cover_split5 (q := q) hx Q hpr hlie with hQA | hQB
        · left
          simpa [A] using hQA
        · right
          simpa [B] using hQB
      have ha : aK K5 (q ^ k) = k + 1 := by
        exact ParamPower.PowerCoeff.aK_split_pow_general (K := K5) (Fact.out : q.Prime)
          A B hAnorm hBnorm hAB hApr hBpr hcover k
      calc
        zetaCoeff K5 (q ^ k) = ((k + 1 : ℕ) : ℂ) := by
          unfold zetaCoeff
          rw [ha]
        _ = ∑ i ∈ Finset.range (k + 1), (chiNat 5 q) ^ i := by
          rw [hχ1c]
          simp
    · -- инерция: χ₅(q) = −1 ⟹ корней нет ⟹ один простой нормы q²
      have hnroot : ¬ ∃ x : ZMod q, x ^ 2 - x + (-1 : ZMod q) = 0 :=
        no_root_of_legendreSym_neg hq5 hχm1
      have hχm1c : chiNat 5 q = (-1 : ℂ) := by
        rw [chiNat_eq_legendreSym, hχm1]
        norm_num
      let P : Ideal (𝓞 K5) := ((PinertKD (q := q) hnroot : OverQ5 q) : Ideal (𝓞 K5))
      have hPnorm : Ideal.absNorm P = q ^ 2 := by
        simpa [P] using (PinertKD_norm (q := q) hnroot)
      have hPcover : ∀ (Q : Ideal (𝓞 K5)), Q.IsPrime →
          Q.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) → Q = P := by
        intro Q hpr hlie
        simpa [P] using (cover_inert5 (q := q) hnroot Q hpr hlie)
      have hz : zetaCoeff K5 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 :=
        ParamPower.PowerCoeff.zetaCoeff_inert_pow_general (K := K5) (Fact.out : q.Prime)
          P hPnorm hPcover k
      calc
        zetaCoeff K5 (q ^ k) = (1 + (-1 : ℂ) ^ k) / 2 := hz
        _ = ∑ i ∈ Finset.range (k + 1), (chiNat 5 q) ^ i := by
          rw [hχm1c]
          exact (AnalyticFactor.sum_negOne_pow_range k).symm

-- =====================================================================
-- §6. МУЛЬТИПЛИКАТИВНОСТЬ aK И КОЭФФИЦИЕНТНОЕ ТОЖДЕСТВО
-- =====================================================================

/-- a_1(K₅) = 1. -/
lemma aK_one5 : aK K5 1 = 1 := by
  have h := zetaCoeff_one (K := K5)
  unfold zetaCoeff at h
  exact_mod_cast h

/-- мультипликативность aK по взаимно простым (включая вырожденные случаи). -/
theorem aK_mul_goal5 (m n : ℕ) (hcop : Nat.Coprime m n) :
    aK K5 (m * n) = aK K5 m * aK K5 n := by
  by_cases hm0 : m = 0
  · subst m
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst n
    simp [aK_one5]
  · by_cases hn0 : n = 0
    · subst n
      have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
      subst m
      simp [aK_one5]
    · exact ParamPower.PowerCoeff.aK_mul_of_coprime_general (K := K5) hm0 hn0 hcop

/-- из локального кирпича — форма суммы по делителям q^k. -/
lemma primePow_identity5 {q : ℕ} (hq : q.Prime) (k : ℕ)
    (hpow : zetaCoeff K5 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 5 q) ^ i) :
    zetaCoeff K5 (q ^ k) = ∑ d ∈ (q ^ k).divisors, chiNat 5 d := by
  rw [hpow]
  rw [Nat.sum_divisors_prime_pow hq]
  refine Finset.sum_congr rfl (fun i _hi => ?_)
  exact (AnalyticFactor.chiNat_pow 5 q i).symm

/-- индукционный шаг сборки коэффициентного тождества (сильная индукция по n;
порт §3 конвейеров `coeff_identity*` на K₅). -/
private theorem coeffIdentity_ind5
    (hpow : ∀ q : ℕ, q.Prime → ∀ k : ℕ,
      zetaCoeff K5 (q ^ k) = ∑ i ∈ Finset.range (k + 1), (chiNat 5 q) ^ i)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n →
      aK K5 (m * n) = aK K5 m * aK K5 n) :
    ∀ n : ℕ, n ≠ 0 →
      zetaCoeff K5 n = ∑ d ∈ n.divisors, chiNat 5 d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        rw [zetaCoeff_one (K := K5)]
        exact (ParamIdentity.divisorSumChi_one 5).symm
      · rcases Nat.exists_prime_and_dvd hn1 with ⟨q, hq, hqdvd⟩
        haveI : Fact q.Prime := ⟨hq⟩
        let e := n.factorization q
        let m := n / q ^ e
        have hqe_dvd : q ^ e ∣ n := by
          dsimp [e]
          exact (hq.pow_dvd_iff_le_factorization hn).2 le_rfl
        have hnm : m * q ^ e = n := by
          dsimp [m]
          exact Nat.div_mul_cancel hqe_dvd
        have hepos : 0 < e := by
          have h1 : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn).mp hqdvd
          dsimp [e]
          omega
        have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
        have hm0 : m ≠ 0 := by
          intro hmz
          apply hn
          rw [← hnm]
          simp [hmz]
        have hqnm : ¬ q ∣ m := by
          intro hqm
          have hmfac1 : 1 ≤ m.factorization q := (hq.dvd_iff_one_le_factorization hm0).mp hqm
          have hfacn : n.factorization q = m.factorization q + e := by
            rw [← hnm]
            rw [Nat.factorization_mul hm0 hqe0]
            rw [Finsupp.add_apply, Nat.factorization_pow_self hq]
          have hcon : e = m.factorization q + e := by
            simpa [e] using hfacn
          omega
        have hqcm : Nat.Coprime q m := (hq.coprime_iff_not_dvd).mpr hqnm
        have hcop : Nat.Coprime (q ^ e) m :=
          (Nat.coprime_pow_left_iff (n := e) hepos q m).mpr hqcm
        have hqe1 : 1 < q ^ e := by
          have hq1 : 1 ≤ q := Nat.Prime.one_le hq
          have hpow1 : q ^ 1 ≤ q ^ e := pow_le_pow_right' hq1 hepos
          have hqgt1 : 1 < q := lt_of_lt_of_le (by norm_num) (Nat.Prime.two_le hq)
          have hqege : q ≤ q ^ e := by simpa using hpow1
          exact lt_of_lt_of_le hqgt1 hqege
        have hmlt : m < n := by
          dsimp [m]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hqe1
        calc
          zetaCoeff K5 n = ((aK K5 (m * q ^ e) : ℕ) : ℂ) := by
            unfold zetaCoeff
            rw [← hnm]
          _ = ((aK K5 m * aK K5 (q ^ e) : ℕ) : ℂ) := by
            rw [hmul m (q ^ e) hcop.symm]
          _ = ((aK K5 m : ℂ) * (aK K5 (q ^ e) : ℂ)) := by
            norm_num
          _ = zetaCoeff K5 m * zetaCoeff K5 (q ^ e) := by
            simp [zetaCoeff]
          _ = (∑ d ∈ m.divisors, chiNat 5 d) * (∑ d ∈ (q ^ e).divisors, chiNat 5 d) := by
            rw [ih m hmlt hm0]
            rw [primePow_identity5 hq e (hpow q hq e)]
          _ = ∑ d ∈ (m * q ^ e).divisors, chiNat 5 d := by
            exact (ParamIdentity.divisorSumChi_mul_param (p := 5) (m := m) (n := q ^ e)
              hcop.symm).symm
          _ = ∑ d ∈ n.divisors, chiNat 5 d := by
            rw [hnm]

/-- **КОЭФФИЦИЕНТНОЕ ТОЖДЕСТВО (закрытие кирпича 7 плана)**: для всех n ≠ 0
a_n(K₅) = Σ_{d|n} χ₅(d). -/
theorem coeffIdentityK5 {n : ℕ} (hn : n ≠ 0) :
    zetaCoeff K5 n = ∑ d ∈ n.divisors, chiNat 5 d :=
  coeffIdentity_ind5 (fun q hq k => by
    haveI : Fact q.Prime := ⟨hq⟩
    exact local_power5 q k) aK_mul_goal5 n hn

-- =====================================================================
-- §7. ФАКТОРИЗАЦИЯ ζ_{K₅} = ζ·L(χ₅) НА Re s > 1
-- =====================================================================

/-- **ФАКТОРИЗАЦИЯ ДЗЕТЫ (кирпич 7)**: ζ_{K₅}(s) = ζ(s)·L(s,χ₅) при Re s > 1. -/
theorem zetaK5_factor {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta K5 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 5) s := by
  refine AnalyticFactor.dedekindZeta_eq_riemannZeta_mul_LFunction_of_coeff
    (p := 5) (K := K5) ?_ hs
  intro n hn
  rw [AnalyticFactor.dirichletConv_eq_divisorSum]
  exact coeffIdentityK5 hn

-- =====================================================================
-- §8. ФАЗА 6b — ЗАМЫКАНИЕ: L(1,χ₅) = 2·ln φ/√5 БЕЗУСЛОВНО
-- =====================================================================

/-- χ₅ ≠ 1 (χ₅(2) = −1; из `AnalyticPrimitive.chi_p_ne_one`). -/
lemma chi5_ne_one : AnalyticL.chi_p 5 ≠ 1 :=
  AnalyticPrimitive.chi_p_ne_one 5 (by norm_num)

/-- **ЗАМЫКАНИЕ №49**: L(1, χ₅) = 2·ln φ/√5 БЕЗУСЛОВНО.
Умножение пределов s → 1⁺: (s−1)ζ_{K₅}(s) → Res ζ_{K₅} = 2 lnφ/√5 (realq_l4)
и = ((s−1)ζ(s))·L(s,χ₅) → 1·L(1,χ₅) (ζ-резидуум + непрерывность L в 1). -/
theorem chi5_LFunction_one :
    DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 =
      ((2 * Real.log RealqL.phi) / Real.sqrt 5 : ℂ) := by
  classical
  have hχ1 : AnalyticL.chi_p 5 ≠ 1 := chi5_ne_one
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction (AnalyticL.chi_p 5)) 1 :=
    DirichletCharacter.differentiableAt_LFunction (AnalyticL.chi_p 5) 1 (Or.inr hχ1)
  have hLnhds : Tendsto (DirichletCharacter.LFunction (AnalyticL.chi_p 5)) (𝓝 (1 : ℂ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1)) :=
    hdiff.continuousAt.tendsto
  have hLreal : Tendsto (fun s : ℝ =>
        DirichletCharacter.LFunction (AnalyticL.chi_p 5) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1)) :=
    hLnhds.comp AnalyticSpecial7.tendsto_ofReal_nhdsGT_one
  have hz := AnalyticSpecial7.tendsto_sub_one_mul_riemannZeta_gt
  have hmul : Tendsto (fun s : ℝ =>
        (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 5) (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 (DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1)) := by
    simpa using (hz.mul hLreal)
  have heq : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ((s : ℂ) - 1) * NumberField.dedekindZeta K5 (s : ℂ) =
        ((s : ℂ) - 1) * riemannZeta (s : ℂ) *
          DirichletCharacter.LFunction (AnalyticL.chi_p 5) (s : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsre : 1 < (s : ℂ).re := by simpa using hs
    rw [zetaK5_factor hsre]
    ring
  have hresT : Tendsto (fun s : ℝ =>
        ((s : ℂ) - 1) * NumberField.dedekindZeta K5 (s : ℂ)) (𝓝[>] (1 : ℝ))
      (𝓝 ((NumberField.dedekindZeta_residue K5 : ℝ) : ℂ)) := by
    simpa using (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K5)
  have hres_eq : ((NumberField.dedekindZeta_residue K5 : ℝ) : ℂ) =
      DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 :=
    tendsto_nhds_unique (hresT.congr' heq) hmul
  rw [RealqL4.dedekindZeta_residue_K5] at hres_eq
  push_cast at hres_eq ⊢
  exact hres_eq.symm

/-- **ЛОГ-СИНУСНЫЙ МОСТ (кирпич 8) — ТЕПЕРЬ ТЕОРЕМА**: L(1,χ₅) совпадает с
лог-синусной стороной `RealqL2.logSineValue5` (обе равны 2·ln φ/√5);
`RealqL2.logSineBridge5` больше не гипотеза — она доказана. -/
theorem logSineBridge5_closed : RealqL2.logSineBridge5 := by
  show DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 = ((RealqL2.logSineValue5 : ℝ) : ℂ)
  rw [chi5_LFunction_one, RealqL2.logSineValue5_eq]
  push_cast
  ring

/-- Условное замыкание `RealqL2.realqLGoal5_of_logSineBridge` срабатывает
безусловно (мост закрыт): второй маршрут к `RealqL.realqLGoal5`. -/
theorem realqLGoal5_via_bridge : RealqL.realqLGoal5 :=
  RealqL2.realqLGoal5_of_logSineBridge logSineBridge5_closed

-- =====================================================================
-- §9. ВИТРИНЫ
-- =====================================================================

/-- **ВИТРИНА REALQ-L5**: факторизация ζ_{K₅} = ζ·L(χ₅) (Re s > 1) и
безусловное значение L(1,χ₅) = 2·ln φ/√5. -/
theorem REALQ_L5_zeta_factorization :
    (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta K5 s =
      riemannZeta s * DirichletCharacter.LFunction (AnalyticL.chi_p 5) s) ∧
    DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 =
      ((2 * Real.log RealqL.phi) / Real.sqrt 5 : ℂ) :=
  ⟨fun _s hs => zetaK5_factor hs, chi5_LFunction_one⟩

/-- **ГЛАВНАЯ ВИТРИНА**: №49 LEANIFY ЗАКРЫТ — `RealqL.realqLGoal5`. -/
theorem REALQ_L5_main : RealqL.realqLGoal5 := by
  show DirichletCharacter.LFunction (AnalyticL.chi_p 5) 1 =
    ((2 * Real.log RealqL.phi) / Real.sqrt 5 : ℂ)
  exact chi5_LFunction_one

#print axioms REALQ_L5_main
#print axioms chi5_LFunction_one
#print axioms zetaK5_factor
#print axioms coeffIdentityK5
#print axioms local_power5
#print axioms root_iff_legendreSym
#print axioms logSineBridge5_closed
#print axioms realqLGoal5_via_bridge

end RealqL5
