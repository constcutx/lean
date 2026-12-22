import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import gauss_sign_theta2

/-!
# octal_spike.lean — OCTAL-SPIKE: go/no-go по маршруту мультипликативности τ(χ_{−5p})

Спайк к `ath/docs/OCTAL_CONDUIT_PLAN.md` (§2.3, §6: риск №2/№3): проверяем в Lean
маршрут «знак τ(χ_{−5p}) через мультипликативность гауссовых сумм»:

* **мультипликативность** гауссовых сумм по CRT: для взаимно простых `m, n` и характеров
  `χ₁ (mod m)`, `χ₂ (mod n)`, `ψ₁`, `ψ₂` — гауссова сумма произведения характеров на
  `ZMod (m*n) ≅ ZMod m × ZMod n` равна произведению гауссовых сумм (`gaussSum_crt`);
* **определения**: `chi5p p = χ₅ ⊗ χ_p` как `MulChar (ZMod (5*p)) ℂ` (подъём вдоль
  CRT-проекций, `pull`), `psiCRT p` — CRT-произведение стандартных аддитивных характеров;
* **витрина p = 3** (модуль 15): `psiCRT 3 = ψ₁₅ · сдвиг на 8 = 1/5 + 1/3`,
  `τ(χ₁₅) = τ(χ₅)·τ(χ₃) = √5 · i√3 = i·√15` с использованием уже доказанных в проекте
  `GaussSignTheta2.signGoal_oneModFour 5` (τ(χ₅) = √5) и
  `GaussSignTheta2.signGoal_threeModFour 3` (τ(χ₃) = i√3).

0 sorry/axiom/admit/unsafe. См. `ath/docs/papers/OCTAL_SPIKE_RESULT.md`.
-/

noncomputable section

open scoped BigOperators
open Real

namespace OctalSpike

-- стандартные малые простые: экземпляры `Fact (Nat.Prime _)` для χ₅ и χ₃
instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## §1. Подъём мультипликативных характеров вдоль гомоморфизма моноидов -/

/-- `pull χ f` — характер `χ`, поднятый вдоль `f : R →* S` (композиция «по аргументу»):
значение `χ (f x)` на обратимых `x` и `0` на необратимых. -/
noncomputable def pull {R S : Type*} [CommMonoid R] [CommMonoid S] {R' : Type*}
    [CommMonoidWithZero R'] (χ : MulChar S R') (f : R →* S) : MulChar R R' := by
  classical
  exact
    { toFun := fun x => if IsUnit x then χ (f x) else 0
      map_one' := by rw [if_pos isUnit_one, map_one, map_one]
      map_mul' := by
        intro x y
        show (if IsUnit (x * y) then χ (f (x * y)) else 0) =
          (if IsUnit x then χ (f x) else 0) * (if IsUnit y then χ (f y) else 0)
        by_cases hx : IsUnit x
        · by_cases hy : IsUnit y
          · have hxy : IsUnit (x * y) := hx.mul hy
            rw [if_pos hx, if_pos hy, if_pos hxy, map_mul, map_mul]
          · have hxy : ¬ IsUnit (x * y) := fun hh => hy (IsUnit.mul_iff.mp hh).2
            rw [if_pos hx, if_neg hy, if_neg hxy, mul_zero]
        · have hxy : ¬ IsUnit (x * y) := fun hh => hx (IsUnit.mul_iff.mp hh).1
          rw [if_neg hx, if_neg hxy, zero_mul]
      map_nonunit' := by
        intro x hx
        rw [if_neg hx] }

lemma pull_apply_of_isUnit {R S : Type*} [CommMonoid R] [CommMonoid S] {R' : Type*}
    [CommMonoidWithZero R'] (χ : MulChar S R') (f : R →* S) {x : R} (hx : IsUnit x) :
    pull χ f x = χ (f x) := by
  classical
  show (if IsUnit x then χ (f x) else 0) = χ (f x)
  rw [if_pos hx]

lemma pull_apply_of_not_isUnit {R S : Type*} [CommMonoid R] [CommMonoid S] {R' : Type*}
    [CommMonoidWithZero R'] (χ : MulChar S R') (f : R →* S) {x : R} (hx : ¬ IsUnit x) :
    pull χ f x = 0 := by
  classical
  show (if IsUnit x then χ (f x) else 0) = 0
  rw [if_neg hx]

lemma pull_isQuadratic {R S : Type*} [CommMonoid R] [CommMonoid S] {R' : Type*}
    [CommRing R'] {χ : MulChar S R'} (hχ : χ.IsQuadratic) (f : R →* S) :
    (pull χ f).IsQuadratic := by
  classical
  intro x
  by_cases hx : IsUnit x
  · rw [pull_apply_of_isUnit _ _ hx]
    exact hχ (f x)
  · rw [pull_apply_of_not_isUnit _ _ hx]
    exact Or.inl rfl

/-- Произведение квадратичных характеров квадратично. -/
lemma IsQuadratic.mul' {R R' : Type*} [CommMonoid R] [CommRing R'] {χ φ : MulChar R R'}
    (hχ : χ.IsQuadratic) (hφ : φ.IsQuadratic) : (χ * φ).IsQuadratic := by
  intro x
  rw [MulChar.coeToFun_mul, Pi.mul_apply]
  rcases hχ x with h | h | h <;> rcases hφ x with h' | h' | h' <;> rw [h, h'] <;> simp

/-! ## §2. CRT-проекции и мультипликативность гауссовых сумм -/

/-- CRT-проекция `ZMod (m*n) →+* ZMod m` (первая координата `ZMod.chineseRemainder`). -/
def crtFst {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

/-- CRT-проекция `ZMod (m*n) →+* ZMod n` (вторая координата `ZMod.chineseRemainder`). -/
def crtSnd {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom

lemma crtFst_natCast {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    crtFst h ((k : ZMod (m * n))) = (k : ZMod m) := map_natCast (crtFst h) k

lemma crtSnd_natCast {m n : ℕ} (h : m.Coprime n) (k : ℕ) :
    crtSnd h ((k : ZMod (m * n))) = (k : ZMod n) := map_natCast (crtSnd h) k

/-- **Мультипликативность гауссовых сумм по CRT.** Для взаимно простых `m, n` гауссова
сумма CRT-произведения характеров `χ₁ ⊗ χ₂` и CRT-произведения аддитивных характеров
`ψ₁ ⊗ ψ₂` на `ZMod (m*n) ≅ ZMod m × ZMod n` равна `τ(χ₁, ψ₁)·τ(χ₂, ψ₂)`
(перекрёстный множитель равен 1 — он появляется только при сравнении со суммой по
стандартному характеру `ζ_{mn}^a`, см. `gaussSum_mulShift_eq`). -/
theorem gaussSum_crt {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)] (h : m.Coprime n)
    (χ₁ : MulChar (ZMod m) ℂ) (χ₂ : MulChar (ZMod n) ℂ)
    (ψ₁ : AddChar (ZMod m) ℂ) (ψ₂ : AddChar (ZMod n) ℂ) :
    gaussSum (pull χ₁ (crtFst h).toMonoidHom * pull χ₂ (crtSnd h).toMonoidHom)
        (ψ₁.compAddMonoidHom (crtFst h).toAddMonoidHom *
         ψ₂.compAddMonoidHom (crtSnd h).toAddMonoidHom)
      = gaussSum χ₁ ψ₁ * gaussSum χ₂ ψ₂ := by
  classical
  let e := (ZMod.chineseRemainder h).toEquiv
  let F : ZMod (m * n) → ℂ := fun a =>
    (pull χ₁ (crtFst h).toMonoidHom * pull χ₂ (crtSnd h).toMonoidHom) a *
    (ψ₁.compAddMonoidHom (crtFst h).toAddMonoidHom *
     ψ₂.compAddMonoidHom (crtSnd h).toAddMonoidHom) a
  have hfst : ∀ x : ZMod m × ZMod n, crtFst h (e.symm x) = x.1 := by
    intro x
    show RingHom.fst (ZMod m) (ZMod n) ((ZMod.chineseRemainder h) (e.symm x)) = x.1
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hsnd : ∀ x : ZMod m × ZMod n, crtSnd h (e.symm x) = x.2 := by
    intro x
    show RingHom.snd (ZMod m) (ZMod n) ((ZMod.chineseRemainder h) (e.symm x)) = x.2
    rw [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x]
    rfl
  have hunit : ∀ x : ZMod m × ZMod n, IsUnit (e.symm x) ↔ IsUnit x := by
    intro x
    constructor
    · intro hx
      have h2 : IsUnit ((ZMod.chineseRemainder h) (e.symm x)) :=
        hx.map (ZMod.chineseRemainder h).toRingHom.toMonoidHom
      rwa [show (ZMod.chineseRemainder h) (e.symm x) = x from Equiv.apply_symm_apply e x] at h2
    · intro hx
      exact hx.map (ZMod.chineseRemainder h).symm.toRingHom.toMonoidHom
  have hχ : ∀ x : ZMod m × ZMod n,
      (pull χ₁ (crtFst h).toMonoidHom * pull χ₂ (crtSnd h).toMonoidHom) (e.symm x)
        = χ₁ x.1 * χ₂ x.2 := by
    intro x
    rw [MulChar.coeToFun_mul, Pi.mul_apply]
    by_cases h1 : IsUnit x.1
    · by_cases h2 : IsUnit x.2
      · have hx : IsUnit x := Prod.isUnit_iff.mpr ⟨h1, h2⟩
        have hx' : IsUnit (e.symm x) := (hunit x).mpr hx
        rw [pull_apply_of_isUnit (χ := χ₁) (f := (crtFst h).toMonoidHom) (x := e.symm x) hx',
          pull_apply_of_isUnit (χ := χ₂) (f := (crtSnd h).toMonoidHom) (x := e.symm x) hx']
        change χ₁ (crtFst h (e.symm x)) * χ₂ (crtSnd h (e.symm x)) = χ₁ x.1 * χ₂ x.2
        rw [hfst x, hsnd x]
      · have hx : ¬ IsUnit x := fun hh => h2 (Prod.isUnit_iff.mp hh).2
        have hx' : ¬ IsUnit (e.symm x) := fun hh => hx ((hunit x).mp hh)
        rw [pull_apply_of_not_isUnit (χ := χ₁) (f := (crtFst h).toMonoidHom) (x := e.symm x) hx']
        rw [pull_apply_of_not_isUnit (χ := χ₂) (f := (crtSnd h).toMonoidHom) (x := e.symm x) hx']
        rw [MulChar.map_nonunit χ₂ h2]
        ring
    · have hx : ¬ IsUnit x := fun hh => h1 (Prod.isUnit_iff.mp hh).1
      have hx' : ¬ IsUnit (e.symm x) := fun hh => hx ((hunit x).mp hh)
      rw [pull_apply_of_not_isUnit (χ := χ₁) (f := (crtFst h).toMonoidHom) (x := e.symm x) hx']
      rw [MulChar.map_nonunit χ₁ h1]
      ring
  have hψ : ∀ x : ZMod m × ZMod n,
      (ψ₁.compAddMonoidHom (crtFst h).toAddMonoidHom *
       ψ₂.compAddMonoidHom (crtSnd h).toAddMonoidHom) (e.symm x) = ψ₁ x.1 * ψ₂ x.2 := by
    intro x
    rw [AddChar.mul_apply, AddChar.compAddMonoidHom_apply, AddChar.compAddMonoidHom_apply]
    change ψ₁ (crtFst h (e.symm x)) * ψ₂ (crtSnd h (e.symm x)) = ψ₁ x.1 * ψ₂ x.2
    rw [hfst x, hsnd x]
  have hsum : (∑ a : ZMod (m * n), F a) = ∑ x : ZMod m × ZMod n, F (e.symm x) := by
    have h := Equiv.sum_comp e (fun x : ZMod m × ZMod n => F (e.symm x))
    simpa only [Equiv.symm_apply_apply] using h
  rw [gaussSum, gaussSum, gaussSum]
  change (∑ a : ZMod (m * n), F a) =
    (∑ i : ZMod m, χ₁ i * ψ₁ i) * (∑ j : ZMod n, χ₂ j * ψ₂ j)
  rw [hsum, Fintype.sum_prod_type]
  trans (∑ i : ZMod m, ∑ j : ZMod n, (χ₁ i * ψ₁ i) * (χ₂ j * ψ₂ j))
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    show (pull χ₁ (crtFst h).toMonoidHom * pull χ₂ (crtSnd h).toMonoidHom) (e.symm (i, j)) *
        (ψ₁.compAddMonoidHom (crtFst h).toAddMonoidHom *
         ψ₂.compAddMonoidHom (crtSnd h).toAddMonoidHom) (e.symm (i, j)) =
      (χ₁ i * ψ₁ i) * (χ₂ j * ψ₂ j)
    rw [hχ (i, j), hψ (i, j)]
    ring
  · exact (Finset.sum_mul_sum (s := Finset.univ) (t := Finset.univ)
      (f := fun i : ZMod m => χ₁ i * ψ₁ i)
      (g := fun j : ZMod n => χ₂ j * ψ₂ j)).symm

/-! ## §3. Характеры χ₅, χ_p, χ₅ₚ и CRT-аддитивный характер -/

/-- χ_p — квадратичный (Лежандров) характер mod p со значениями в ℂ
(то же, что `AnalyticL.chi_p p`). -/
def chiP (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ := AnalyticL.chi_p p

/-- χ₅ₚ = χ₅ ⊗ χ_p на `ZMod (5*p)` (CRT-произведение, поднятое вдоль проекций). -/
def chi5p (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) : MulChar (ZMod (5 * p)) ℂ :=
  pull (chiP 5) (crtFst h).toMonoidHom * pull (chiP p) (crtSnd h).toMonoidHom

/-- CRT-произведение стандартных аддитивных характеров `ψ₅ ⊗ ψ_p` на `ZMod (5*p)`. -/
def psiCRT (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) : AddChar (ZMod (5 * p)) ℂ :=
  (ZMod.stdAddChar (N := 5)).compAddMonoidHom (crtFst h).toAddMonoidHom *
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (crtSnd h).toAddMonoidHom

lemma chiP_isQuadratic (p : ℕ) [Fact p.Prime] : (chiP p).IsQuadratic :=
  AnalyticL.chi_p_isQuadratic p

lemma chi5p_isQuadratic (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) :
    (chi5p p h).IsQuadratic :=
  IsQuadratic.mul' (pull_isQuadratic (chiP_isQuadratic 5) _)
    (pull_isQuadratic (chiP_isQuadratic p) _)

lemma chi5p_apply_of_isUnit {p : ℕ} [Fact p.Prime] (h : Nat.Coprime 5 p)
    (u : (ZMod (5 * p))ˣ) :
    chi5p p h (u : ZMod (5 * p)) = chiP 5 (crtFst h (u : ZMod (5 * p))) *
      chiP p (crtSnd h (u : ZMod (5 * p))) := by
  classical
  rw [chi5p, MulChar.coeToFun_mul, Pi.mul_apply,
    pull_apply_of_isUnit _ _ u.isUnit, pull_apply_of_isUnit _ _ u.isUnit]
  rfl

/-- **Мультипликативность в применении к χ₅ₚ**. -/
theorem gaussSum_chi5p_psiCRT (p : ℕ) [Fact p.Prime] [NeZero p] (h : Nat.Coprime 5 p) :
    gaussSum (chi5p p h) (psiCRT p h) =
      gaussSum (chiP 5) (ZMod.stdAddChar (N := 5)) *
        gaussSum (chiP p) (ZMod.stdAddChar (N := p)) :=
  gaussSum_crt h (chiP 5) (chiP p) (ZMod.stdAddChar (N := 5)) (ZMod.stdAddChar (N := p))

/-- `τ(χ₅) = √5` — уже доказанный в проекте знаковый результат (`p = 5 ≡ 1 mod 4`). -/
theorem tau_five : GaussSums.tau 5 = (Real.sqrt 5 : ℂ) :=
  GaussSignTheta2.signGoal_oneModFour 5 (by norm_num)

/-- `τ(χ₃) = i√3` — уже доказанный в проекте знаковый результат (`p = 3 ≡ 3 mod 4`). -/
theorem tau_three : GaussSums.tau 3 = Complex.I * (Real.sqrt 3 : ℂ) :=
  GaussSignTheta2.signGoal_threeModFour 3 (by norm_num)

lemma tau_eq_gaussSum (p : ℕ) [Fact p.Prime] :
    GaussSums.tau p = gaussSum (chiP p) (ZMod.stdAddChar (N := p)) := rfl

/-! ## §4. Случай p = 3: ψ_CRT = ψ₁₅ со сдвигом на 8, значения χ₁₅(8) = 1 -/

/-- Взаимная простота 5 и 3. -/
theorem coprimeFiveThree : Nat.Coprime 5 3 := by decide

/-- Аддитивный характер `ZMod n → ℂ` определяется значением в 1. -/
lemma addChar_ext_one {N : ℕ} [NeZero N] {ψ φ : AddChar (ZMod N) ℂ} (h : ψ 1 = φ 1) :
    ψ = φ := by
  have h1 : (ψ * φ⁻¹) 1 = 1 := by
    rw [AddChar.mul_apply, AddChar.inv_apply, h, ← AddChar.map_add_eq_mul,
      show (1 : ZMod N) + -1 = 0 by ring, AddChar.map_zero_eq_one]
  have hfin : ψ * φ⁻¹ = 1 := by
    by_contra hc
    exact (AddChar.zmod_char_ne_one_iff N (ψ * φ⁻¹)).mp hc h1
  have h2 := congrArg (fun t => t * φ) hfin
  simpa [mul_assoc] using h2

/-- Значение стандартного характера в 1. -/
lemma stdAddChar_one (N : ℕ) [NeZero N] :
    (ZMod.stdAddChar (N := N)) (1 : ZMod N) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) := by
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp,
    ZMod.stdAddChar_coe (N := N) (j := 1)]
  congr 1
  norm_num

/-- Значение `ψ₁₅(8) = e^{2πi·8/15}`. -/
lemma stdAddChar_eight_fifteen :
    (ZMod.stdAddChar (N := 15)) ((8 : ℕ) : ZMod 15) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 8 / 15) := by
  rw [show ((8 : ℕ) : ZMod 15) = ((8 : ℤ) : ZMod 15) by simp,
    ZMod.stdAddChar_coe (N := 15) (j := 8)]
  norm_num

/-- ψ_CRT при p = 3: `1/5 + 1/3 = 8/15`, т.е. это стандартный характер, сдвинутый на 8. -/
theorem psiCRT_three :
    psiCRT 3 coprimeFiveThree = (ZMod.stdAddChar (N := 15)).mulShift ((8 : ℕ) : ZMod 15) := by
  apply addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 5)) (crtFst coprimeFiveThree (1 : ZMod (5 * 3))) *
      (ZMod.stdAddChar (N := 3)) (crtSnd coprimeFiveThree (1 : ZMod (5 * 3))) =
    (ZMod.stdAddChar (N := 15)) ((8 : ℕ) : ZMod (5 * 3))
  rw [show (crtFst coprimeFiveThree) (1 : ZMod (5 * 3)) = (1 : ZMod 5) from map_one _,
    show (crtSnd coprimeFiveThree) (1 : ZMod (5 * 3)) = (1 : ZMod 3) from map_one _,
    stdAddChar_one 5, stdAddChar_one 3, stdAddChar_eight_fifteen]
  rw [← Complex.exp_add]
  congr 1
  ring_nf

/-- Значение (8 : ZMod 5) = 3. -/
lemma eight_zmod_five : ((8 : ℕ) : ZMod 5) = ((3 : ℕ) : ZMod 5) := by
  rw [ZMod.natCast_eq_natCast_iff]
  decide

/-- Значение (8 : ZMod 3) = 2. -/
lemma eight_zmod_three : ((8 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
  rw [ZMod.natCast_eq_natCast_iff]
  decide

/-- χ₅(3) = −1 (3 — не квадрат mod 5). -/
lemma chiP_five_three : chiP 5 ((3 : ℕ) : ZMod 5) = (-1 : ℂ) := by
  have h : quadraticChar (ZMod 5) ((3 : ℕ) : ZMod 5) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  show ((quadraticChar (ZMod 5) ((3 : ℕ) : ZMod 5) : ℤ) : ℂ) = (-1 : ℂ)
  rw [h]
  norm_num

/-- χ₃(2) = −1 (2 — не квадрат mod 3). -/
lemma chiP_three_two : chiP 3 ((2 : ℕ) : ZMod 3) = (-1 : ℂ) := by
  have h : quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by decide)
  show ((quadraticChar (ZMod 3) ((2 : ℕ) : ZMod 3) : ℤ) : ℂ) = (-1 : ℂ)
  rw [h]
  norm_num

/-- **Витрина p = 3**: τ(χ₁₅) = i·√15. -/
theorem tau_chi15 : gaussSum (chi5p 3 coprimeFiveThree) (ZMod.stdAddChar (N := 15)) =
    Complex.I * (Real.sqrt 15 : ℂ) := by
  -- шаг 1: мультипликативность даёт τ5·τ3 для ψ_CRT
  have hτ := gaussSum_chi5p_psiCRT 3 coprimeFiveThree
  rw [← tau_eq_gaussSum 5, ← tau_eq_gaussSum 3, tau_five, tau_three] at hτ
  -- шаг 2: ψ_CRT = ψ₁₅ со сдвигом на единицу u = 8; учёт сдвига через gaussSum_mulShift_eq
  let u : (ZMod 15)ˣ := ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 15)
  have hu : (u : ZMod 15) = ((8 : ℕ) : ZMod 15) := ZMod.coe_unitOfCoprime 8 _
  have hψu : psiCRT 3 coprimeFiveThree = (ZMod.stdAddChar (N := 15)).mulShift (u : ZMod 15) := by
    rw [psiCRT_three, hu]
  have hmul := gaussSum_mulShift_eq (chi5p 3 coprimeFiveThree) (ZMod.stdAddChar (N := 15)) u
  rw [← hψu, hτ] at hmul
  -- шаг 3: χ₁₅(u) = χ₅(3)·χ₃(2) = 1, χ₁₅ квадратичен ⟹ χ₁₅⁻¹(u) = 1
  have hval : chi5p 3 coprimeFiveThree (u : ZMod 15) = 1 := by
    rw [chi5p_apply_of_isUnit, hu, crtFst_natCast, crtSnd_natCast,
      eight_zmod_five, eight_zmod_three, chiP_five_three, chiP_three_two]
    norm_num
  have hquad : (chi5p 3 coprimeFiveThree)⁻¹ = chi5p 3 coprimeFiveThree :=
    MulChar.IsQuadratic.inv (chi5p_isQuadratic 3 coprimeFiveThree)
  rw [hquad, hval, one_mul] at hmul
  -- hmul : √5 · (i√3) = gaussSum χ₁₅ ψ₁₅
  rw [hmul.symm]
  have hsqrt : (Real.sqrt 15 : ℂ) = (Real.sqrt 5 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [show (15 : ℝ) = 5 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5),
      Complex.ofReal_mul]
  rw [hsqrt]
  ring


/-! ## §5. Общее p: psiCRT = psi_5p со сдвигом на (p+5); перекрёстный множитель 1 -/

/-- 5 взаимно просто с простым p != 5. -/
lemma coprime_five_of_ne_five {p : ℕ} [Fact p.Prime] (hp5 : p ≠ 5) : Nat.Coprime 5 p :=
  (Nat.Prime.coprime_iff_not_dvd (p := 5) (n := p) (by decide)).mpr fun hd =>
    hp5 ((Nat.Prime.dvd_iff_eq (Fact.out : p.Prime) (by norm_num : (5 : ℕ) ≠ 1)).mp hd)

/-- (p+5) взаимно просто с 5p, если 5 и p взаимно просты. -/
lemma coprime_add_five_mul {p : ℕ} (h : Nat.Coprime 5 p) :
    Nat.Coprime (p + 5) (5 * p) := by
  have h1 : (p + 5).Coprime 5 :=
    ((Nat.coprime_add_self_right (m := 5) (n := p)).mpr h).symm
  have h2 : (p + 5).Coprime p := by
    have hh : (5 + p).Coprime p := (Nat.coprime_add_self_left (m := 5) (n := p)).mpr h
    simpa only [show 5 + p = p + 5 from Nat.add_comm 5 p] using hh
  exact (Nat.coprime_mul_iff_right (k := p + 5) (m := 5) (n := p)).mpr ⟨h1, h2⟩

/-- Значение (p+5) по модулю 5 равно значению p. -/
lemma add_five_zmod_five (p : ℕ) : (((p + 5 : ℕ)) : ZMod 5) = ((p : ℕ) : ZMod 5) := by
  rw [Nat.cast_add, show (((5 : ℕ)) : ZMod 5) = 0 from ZMod.natCast_self 5, add_zero]

/-- Значение (p+5) по модулю p равно значению 5. -/
lemma add_five_zmod_p (p : ℕ) : (((p + 5 : ℕ)) : ZMod p) = (((5 : ℕ)) : ZMod p) := by
  rw [Nat.cast_add, show (((p : ℕ)) : ZMod p) = 0 from ZMod.natCast_self p, zero_add]

/-- Значение psi_5p в точке (p+5). -/
lemma stdAddChar_five_add_five (p : ℕ) [NeZero (5 * p)] :
    (ZMod.stdAddChar (N := 5 * p)) (((p + 5 : ℕ)) : ZMod (5 * p)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p : ℂ) + 5) / ((5 * p : ℕ) : ℂ)) := by
  rw [show (((p + 5 : ℕ)) : ZMod (5 * p)) = ((↑(p + 5) : ℤ) : ZMod (5 * p)) by simp,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- **Общее p**: psiCRT p = psi_5p, сдвинутый на (p+5), т.к. 1/5 + 1/p = (p+5)/(5p)
(обобщение psiCRT_three, где 8 = 3+5). -/
theorem psiCRT_general (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 p) :
    psiCRT p h = (ZMod.stdAddChar (N := 5 * p)).mulShift (((p + 5 : ℕ)) : ZMod (5 * p)) := by
  apply addChar_ext_one
  rw [AddChar.mulShift_apply, mul_one]
  show (ZMod.stdAddChar (N := 5)) (crtFst h (1 : ZMod (5 * p))) *
      (ZMod.stdAddChar (N := p)) (crtSnd h (1 : ZMod (5 * p))) =
    (ZMod.stdAddChar (N := 5 * p)) (((p + 5 : ℕ)) : ZMod (5 * p))
  rw [show (crtFst h) (1 : ZMod (5 * p)) = (1 : ZMod 5) from map_one (crtFst h),
    show (crtSnd h) (1 : ZMod (5 * p)) = (1 : ZMod p) from map_one (crtSnd h),
    stdAddChar_one 5, stdAddChar_one p, stdAddChar_five_add_five p, ← Complex.exp_add]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp [hp0]

/-- Мост: chi_p(a) = (a/p) (значение legendreSym), для a : ℕ. -/
lemma chiP_natCast_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℕ) :
    chiP p ((a : ℕ) : ZMod p) = ((legendreSym p (a : ℤ) : ℤ) : ℂ) := by
  rw [chiP, AnalyticL.chi_p_apply, legendreSym, Int.cast_natCast]

/-- Квадратичная взаимность для пары (5, p): (p/5) = (5/p) (5 = 1 mod 4). -/
lemma legendreSym_five_swap {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym 5 (p : ℤ) = legendreSym p (((5 : ℕ)) : ℤ) := by
  have hh := legendreSym.quadratic_reciprocity' (p := 5) (q := p) (by norm_num : (5 : ℕ) ≠ 2) hp2
  have hpow : ((-1 : ℤ)) ^ (5 / 2 * (p / 2)) = 1 := by
    rw [show 5 / 2 = 2 by norm_num, pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by norm_num, one_pow]
  rw [hpow, one_mul] at hh
  exact hh.symm

/-- **Перекрёстный множитель**: chi_5(p) * chi_p(5) = 1. -/
lemma chiP_five_mul_chiP_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    chiP 5 ((p : ℕ) : ZMod 5) * chiP p ((5 : ℕ) : ZMod p) = 1 := by
  have hsq : legendreSym p (((5 : ℕ)) : ℤ) ^ 2 = 1 := by
    refine legendreSym.sq_one p (a := ((5 : ℕ) : ℤ)) ?_
    intro hz
    have hd : (p : ℤ) ∣ (((5 : ℕ)) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (((5 : ℕ)) : ℤ) p).mp hz
    have hdn : p ∣ 5 := Int.natCast_dvd_natCast.mp hd
    have h5p : 5 = p :=
      (Nat.Prime.dvd_iff_eq (p := 5) (a := p) (by decide : Nat.Prime 5)
        (Fact.out : p.Prime).ne_one).mp hdn
    exact hp5 h5p.symm
  have hcq : (((legendreSym p (((5 : ℕ)) : ℤ)) : ℤ) : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) hsq
    simpa using h
  calc chiP 5 ((p : ℕ) : ZMod 5) * chiP p ((5 : ℕ) : ZMod p)
      = (((legendreSym p (((5 : ℕ)) : ℤ)) : ℤ) : ℂ) *
        (((legendreSym p (((5 : ℕ)) : ℤ)) : ℤ) : ℂ) := by
        rw [chiP_natCast_eq_legendreSym 5 p, chiP_natCast_eq_legendreSym p 5,
          legendreSym_five_swap hp2]
    _ = 1 := by
        rw [← hcq]
        ring

/-- Значение chi_5p(p+5) = 1. -/
lemma chi5p_apply_add_five {p : ℕ} [Fact p.Prime] (h : Nat.Coprime 5 p)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    chi5p p h (((p + 5 : ℕ)) : ZMod (5 * p)) = 1 := by
  have hcop : (p + 5).Coprime (5 * p) := coprime_add_five_mul h
  rw [← ZMod.coe_unitOfCoprime (p + 5) hcop]
  rw [chi5p_apply_of_isUnit h (ZMod.unitOfCoprime (p + 5) hcop)]
  simp only [ZMod.coe_unitOfCoprime, crtFst_natCast, crtSnd_natCast,
    add_five_zmod_five, add_five_zmod_p]
  exact chiP_five_mul_chiP_eq_one hp2 hp5

/-- tau(chi_p) = i*sqrt(p) при p = 3 mod 4 (обобщение tau_three). -/
lemma tau_p_three_mod_four {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    GaussSums.tau p = Complex.I * (Real.sqrt p : ℂ) :=
  GaussSignTheta2.signGoal_threeModFour p hp3

/-- **ГЛАВНАЯ ЦЕЛЬ**: tau(chi_5p) = i*sqrt(5p) для простого p = 3 mod 4, p != 5
(обобщение tau_chi15 с p = 3 на произвольное p). -/
theorem tau_chi5p_general (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) (hp5 : p ≠ 5) :
    gaussSum (chi5p p (coprime_five_of_ne_five hp5))
      (ZMod.stdAddChar (N := 5 * p)) = Complex.I * (Real.sqrt (5 * p) : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  have h : Nat.Coprime 5 p := coprime_five_of_ne_five hp5
  have hτ := gaussSum_chi5p_psiCRT p h
  rw [← tau_eq_gaussSum 5, ← tau_eq_gaussSum p, tau_five, tau_p_three_mod_four hp3] at hτ
  let u : (ZMod (5 * p))ˣ := ZMod.unitOfCoprime (p + 5) (coprime_add_five_mul h)
  have hu : ((u : ZMod (5 * p))) = (((p + 5 : ℕ)) : ZMod (5 * p)) :=
    ZMod.coe_unitOfCoprime (p + 5) _
  have hψu : psiCRT p h = (ZMod.stdAddChar (N := 5 * p)).mulShift (u : ZMod (5 * p)) := by
    rw [psiCRT_general p h, hu]
  have hmul := gaussSum_mulShift_eq (chi5p p h) (ZMod.stdAddChar (N := 5 * p)) u
  rw [← hψu, hτ] at hmul
  have hquad : (chi5p p h)⁻¹ = chi5p p h := MulChar.IsQuadratic.inv (chi5p_isQuadratic p h)
  have hval : chi5p p h (u : ZMod (5 * p)) = 1 := by
    rw [hu]
    exact chi5p_apply_add_five h hp2 hp5
  rw [hquad, hval, one_mul] at hmul
  rw [← hmul]
  have hsqrt : (Real.sqrt (5 * p) : ℂ) = (Real.sqrt 5 : ℂ) * (Real.sqrt p : ℂ) := by
    rw [Real.sqrt_mul (x := (5 : ℝ)) (by norm_num : (0 : ℝ) ≤ 5), Complex.ofReal_mul]
  rw [hsqrt]
  ring

end OctalSpike
