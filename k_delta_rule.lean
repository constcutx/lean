import Mathlib
import orbit_symmetry
import orbit_classes

/-!
# k_delta_rule.lean — δ-правило отражения n ↦ p−n на K-орбитах (LEANIFY, п.30)

**Источник:** `ath/research/k_orbits_research.md` §2(b)–§3 (численно: 428 простых
p < 3000, 0 нарушений; наборный обмен ×(−1) для всех p < 2000, 301 прайм, 0 нарушений;
теоремы A–G в `ath/docs/nth_reptend_orbits.tex`).

## Постановка

p — простое, b = 10 (база), T = ord_p(b), k = (p−1)/T («k-й рептенд»),
g — образующий (ZMod p)ˣ, O_j = g^j·⟨b⟩ (j = 0..k−1) — орбиты числителей
(классы эквивалентности дробей n/p по циклическому сдвигу периода, теорема B
в `orbit_classes.lean`). Правило:

    δ = δ(p,k) = ((p−1)/2) mod k,
    δ = 0   при чётном T   (орбиты самодополнимы: n ↦ p−n сохраняет каждую O_j),
    δ = k/2 при нечётном T (k чётно; n ↦ p−n обменивает O_j ↔ O_{j+k/2}).

Обоснование (§3 исследования): ⟨b⟩ — единственная подгруппа порядка T,
−1 = g^{(p−1)/2}, а (p−1)/2 = k·(T/2) (T чётно) или (k/2)·T (T нечётно),
так что −1 = g^δ·(g^k)^q, т.е. −1 ∈ O_δ.

## Что формализовано (0 заглушек, 0 аксиом, 0 нативных решателей)

Орбиты моделируются как подмножества **группы единиц** `(ZMod p)ˣ`:
`kd_coset γ β j T = {γ^j·β^s : s < T}` (это в точности g^j⟨b⟩, если γ = g, β = b).

* §2 — δ-арифметика (чистые натуральные числа): разложение
  (p−1)/2 = k·⌊((p−1)/2)/k⌋ + δ; δ = 0 при чётном T; δ = k/2 и k чётно при
  нечётном T; при k = 2 δ = T mod 2 (мост к Теореме G: δ = 0 ⟺ T чётно ⟺ p ≡ 1 (mod 4));
* §3 — алгебра орбит-смежных классов: ×γ: O_j → O_{j+1}; ×(γ^m): O_j → O_{j+m};
  ×m: O_j → O_{j+t} для m ∈ O_t; двукратное умножение u·(u·x) при u² = 1
  возвращает орбиту (инволюция отражения);
* §4 — «−1 = γ^{(p−1)/2}» в (ZMod p)ˣ (p ≠ 2), «β^{T/2} = −1» при чётном T,
  «ζ^{k/2} = −1» для примитивного корня ζ^k = 1 из единицы (в коммутативном
  кольце без делителей нуля);
* §5 — машинерия zpowers: порядок γ^k, извлечение натурального показателя из
  членства в zpowers, совпадение подгрупп ⟨β⟩ = ⟨γ^k⟩ по мощностям;
* §6 — ГЛАВНОЕ: −1 ∈ O_δ (δ = kd_delta p k) при ⟨β⟩ = ⟨γ^k⟩; безусловный
  вариант для чётного T (−1 ∈ O_0); правило δ (чётное/нечётное T);
  отражение действует как O_j → O_{j+δ};
* §7 — «характерная» форма обобщения Теоремы G: для характера
  χ: (ZMod p)ˣ →* R с χ(g) = ζ (ζ^k = 1, для нечётного T ζ^{k/2} = −1)
      χ((p−n)) = χ(−1)·χ(n) = (−1)^T·χ(n);
  ядро — чистая алгебра: ζ^{k/2·T} = (−1)^T;
* §8 — витрины: k=2 (p=13), k=3 (p=103), k=4 (p=53).

## Что НЕ формализовано (точные цели — §9, TODO)

См. §9: безусловный вывод ⟨b⟩ = ⟨g^k⟩ из цикличности (ZMod p)ˣ; цифровые
(периодные) формулировки орбит; мост к `oc_orbit` (orbit_classes.lean).
-/

namespace KDelta

-- ============================================================
-- §1. ОПРЕДЕЛЕНИЯ
-- ============================================================

/-- δ(p,k) = ((p−1)/2) mod k — сдвиг номера орбиты при отражении n ↦ p−n
(индекс орбиты O_δ, содержащей −1 = p−1). -/
def kd_delta (p k : ℕ) : ℕ := ((p - 1) / 2) % k

/-- K-орбита O_j = g^j·⟨b⟩ в группе (ZMod p)ˣ (экспоненты b: 0 ≤ s < T). -/
def kd_coset {p : ℕ} (γ β : (ZMod p)ˣ) (j T : ℕ) : Set (ZMod p)ˣ :=
  {x | ∃ s < T, x = γ ^ j * β ^ s}

/-- Характеризация членства в орбите. -/
theorem kd_mem_coset {p : ℕ} {γ β : (ZMod p)ˣ} {j T : ℕ} {x : (ZMod p)ˣ} :
    x ∈ kd_coset γ β j T ↔ ∃ s < T, x = γ ^ j * β ^ s := Iff.rfl

-- ============================================================
-- §2. δ-АРИФМЕТИКА
-- ============================================================

/-- T чётно ⟹ T = 2·(T/2). -/
theorem kd_two_mul_div_two {T : ℕ} (hT : T % 2 = 0) : 2 * (T / 2) = T := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hT)

/-- 2·m/2 = m. -/
theorem kd_half_two_mul (m : ℕ) : 2 * m / 2 = m := by
  rw [Nat.mul_comm]
  exact Nat.mul_div_left m (by norm_num : 0 < 2)

/-- Разложение: (p−1)/2 = k·⌊((p−1)/2)/k⌋ + δ(p,k). -/
theorem kd_delta_decomp (p k : ℕ) :
    (p - 1) / 2 = k * ((p - 1) / 2 / k) + kd_delta p k := by
  rw [kd_delta]
  exact (Nat.div_add_mod ((p - 1) / 2) k).symm

/-- δ = 0 при чётном T (орбиты самодополнимы). -/
theorem kd_delta_eq_zero_of_even {p k T : ℕ} (hkT : k * T = p - 1) (hT : T % 2 = 0) :
    kd_delta p k = 0 := by
  have h2T : 2 * (T / 2) = T := kd_two_mul_div_two hT
  have hpl : p - 1 = 2 * (k * (T / 2)) := by
    rw [← hkT]
    calc k * T = k * (2 * (T / 2)) := by rw [h2T]
      _ = 2 * (k * (T / 2)) := by ring
  have hm : (p - 1) / 2 = k * (T / 2) := by
    rw [hpl]
    exact kd_half_two_mul (k * (T / 2))
  rw [kd_delta, hm]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_right k (T / 2))

/-- δ = k/2 при нечётном T (k при этом чётно — обмен орбит). -/
theorem kd_delta_eq_half_of_odd {p k T : ℕ} (hp : p % 2 = 1) (hkT : k * T = p - 1)
    (hT : T % 2 = 1) : k % 2 = 0 ∧ kd_delta p k = k / 2 := by
  -- p нечётно ⟹ (p−1) чётно ⟹ (k·T) чётно; T нечётно ⟹ k чётно
  obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 := Nat.odd_iff.mpr hp
  have hp2 : (p - 1) % 2 = 0 := by
    rw [show p - 1 = 2 * c by omega]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 c)
  have hk2 : k % 2 = 0 := by
    have h1 : (k * T) % 2 = k % 2 := by
      rw [Nat.mul_mod, hT, mul_one, Nat.mod_mod]
    have h2 : (k * T) % 2 = 0 := by rw [hkT, hp2]
    omega
  have hk2' : 2 * (k / 2) = k := kd_two_mul_div_two hk2
  have hpl : p - 1 = 2 * ((k / 2) * T) := by
    rw [← hkT]
    calc k * T = (2 * (k / 2)) * T := by rw [hk2']
      _ = 2 * ((k / 2) * T) := by ring
  have hm : (p - 1) / 2 = (k / 2) * T := by
    rw [hpl, kd_half_two_mul]
  obtain ⟨d, hd⟩ : ∃ d, T = 2 * d + 1 := Nat.odd_iff.mpr hT
  constructor
  · exact hk2
  · rw [kd_delta, hm, hd]
    rcases Nat.eq_zero_or_pos (k / 2) with hc0 | hcpos
    · rw [hc0]
      simp
    · have hkey : k / 2 * (2 * d + 1) = k * d + k / 2 := by
        calc k / 2 * (2 * d + 1) = k / 2 * (2 * d) + k / 2 * 1 := by rw [mul_add]
          _ = k / 2 * 2 * d + k / 2 := by rw [mul_one, mul_assoc]
          _ = k * d + k / 2 := by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hk2)]
      rw [hkey, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]

/-- При k = 2: δ = T mod 2. -/
theorem kd_delta_two {p T : ℕ} (hkT : 2 * T = p - 1) : kd_delta p 2 = T % 2 := by
  have hm : (p - 1) / 2 = T := by
    rw [← hkT, Nat.mul_comm 2 T, Nat.mul_div_left T (by norm_num : 0 < 2)]
  rw [kd_delta, hm]

/-- При k = 2 (T = (p−1)/2): δ = 0 ⟺ T чётно ⟺ p ≡ 1 (mod 4) —
это в точности критерий Теоремы G (`orbit_symmetry.lean`: палиндром
при p ≡ 1 mod 4 и антисимметрия при p ≡ 3 mod 4). -/
theorem kd_delta_two_eq_zero_iff_mod_four {p T : ℕ} (hp : p % 2 = 1)
    (hkT : 2 * T = p - 1) : kd_delta p 2 = 0 ↔ p % 4 = 1 := by
  rw [kd_delta_two hkT]
  constructor <;> intro h <;> omega

-- ============================================================
-- §3. АЛГЕБРА ОРБИТ (СМЕЖНЫХ КЛАССОВ)
-- ============================================================

/-- Перестановка четырёх множителей в коммутативной полугруппе:
a·b·(c·d) = a·c·(b·d). -/
theorem kd_mul_four_comm {G : Type*} [CommSemigroup G] (a b c d : G) :
    a * b * (c * d) = a * c * (b * d) := mul_mul_mul_comm a b c d

/-- Периодичность степеней: β^e = β^(e % T) при β^T = 1. -/
theorem kd_beta_pow_mod {p : ℕ} (β : (ZMod p)ˣ) {T : ℕ} (hβT : β ^ T = 1) (e : ℕ) :
    β ^ e = β ^ (e % T) := by
  have h : e = e % T + T * (e / T) := (Nat.mod_add_div e T).symm
  conv_lhs => rw [h]
  rw [pow_add, pow_mul, hβT, one_pow, mul_one]

/-- ×γ: O_j → O_{j+1} (без гипотез — тождество g·(g^j·b^s) = g^{j+1}·b^s). -/
theorem kd_coset_mul_g {p : ℕ} (γ β : (ZMod p)ˣ) (j T : ℕ) :
    (fun x => γ * x) '' kd_coset γ β j T = kd_coset γ β (j + 1) T := by
  ext x
  constructor
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_⟩
    show γ * (γ ^ j * β ^ s) = γ ^ (j + 1) * β ^ s
    rw [← mul_assoc, ← pow_succ']
  · rintro ⟨s, hs, rfl⟩
    exact ⟨γ ^ j * β ^ s, ⟨s, hs, rfl⟩, by
      show γ * (γ ^ j * β ^ s) = γ ^ (j + 1) * β ^ s
      rw [← mul_assoc, ← pow_succ']⟩

/-- Действие множителя m = γ^t·β^u (u < T): m·O_j = O_{j+t}. -/
theorem kd_coset_mul_of_eq {p : ℕ} {γ β m : (ZMod p)ˣ} {t u T j : ℕ}
    (hm : m = γ ^ t * β ^ u) (hu : u < T) (hβT : β ^ T = 1) (hT : 0 < T) :
    (fun x => m * x) '' kd_coset γ β j T = kd_coset γ β (j + t) T := by
  ext x
  constructor
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨(u + s) % T, Nat.mod_lt _ hT, ?_⟩
    show m * (γ ^ j * β ^ s) = γ ^ (j + t) * β ^ ((u + s) % T)
    calc m * (γ ^ j * β ^ s) = γ ^ t * β ^ u * (γ ^ j * β ^ s) := by rw [hm]
      _ = γ ^ t * γ ^ j * (β ^ u * β ^ s) := kd_mul_four_comm _ _ _ _
      _ = γ ^ (j + t) * β ^ (u + s) := by
            rw [mul_comm (γ ^ t) (γ ^ j), ← pow_add, ← pow_add]
      _ = γ ^ (j + t) * β ^ ((u + s) % T) := by
            rw [kd_beta_pow_mod β hβT (u + s)]
  · rintro ⟨s, hs, rfl⟩
    by_cases hle : u ≤ s
    · refine ⟨γ ^ j * β ^ (s - u), ⟨s - u, by omega, rfl⟩, ?_⟩
      show m * (γ ^ j * β ^ (s - u)) = γ ^ (j + t) * β ^ s
      calc m * (γ ^ j * β ^ (s - u)) = γ ^ t * β ^ u * (γ ^ j * β ^ (s - u)) := by rw [hm]
        _ = γ ^ t * γ ^ j * (β ^ u * β ^ (s - u)) := kd_mul_four_comm _ _ _ _
        _ = γ ^ (j + t) * β ^ (u + (s - u)) := by
              rw [mul_comm (γ ^ t) (γ ^ j), ← pow_add, ← pow_add]
        _ = γ ^ (j + t) * β ^ s := by rw [Nat.add_sub_of_le hle]
    · refine ⟨γ ^ j * β ^ (s + T - u), ⟨s + T - u, by omega, rfl⟩, ?_⟩
      show m * (γ ^ j * β ^ (s + T - u)) = γ ^ (j + t) * β ^ s
      have hsu : u + (s + T - u) = s + T := by omega
      calc m * (γ ^ j * β ^ (s + T - u)) = γ ^ t * β ^ u * (γ ^ j * β ^ (s + T - u)) := by
            rw [hm]
        _ = γ ^ t * γ ^ j * (β ^ u * β ^ (s + T - u)) := kd_mul_four_comm _ _ _ _
        _ = γ ^ (j + t) * β ^ (u + (s + T - u)) := by
              rw [mul_comm (γ ^ t) (γ ^ j), ← pow_add, ← pow_add]
        _ = γ ^ (j + t) * β ^ (s + T) := by rw [hsu]
        _ = γ ^ (j + t) * β ^ s := by
              have h : β ^ (s + T) = β ^ s := by rw [pow_add β s T, hβT, mul_one]
              rw [h]

/-- Действие m ∈ O_t: m·O_j = O_{j+t}. -/
theorem kd_coset_mul_mem {p : ℕ} {γ β m : (ZMod p)ˣ} {t T j : ℕ}
    (hm : m ∈ kd_coset γ β t T) (hβT : β ^ T = 1) (hT : 0 < T) :
    (fun x => m * x) '' kd_coset γ β j T = kd_coset γ β (j + t) T := by
  obtain ⟨u, hu, rfl⟩ := hm
  exact kd_coset_mul_of_eq rfl hu hβT hT

/-- ×γ^m: O_j → O_{j+m} (γ^m ∈ O_m). -/
theorem kd_coset_gpow_mul {p : ℕ} {γ β : (ZMod p)ˣ} {T j m : ℕ}
    (hβT : β ^ T = 1) (hT : 0 < T) :
    (fun x => γ ^ m * x) '' kd_coset γ β j T = kd_coset γ β (j + m) T := by
  have hm : γ ^ m ∈ kd_coset γ β m T := ⟨0, hT, by rw [pow_zero, mul_one]⟩
  exact kd_coset_mul_mem hm hβT hT

/-- Двукратное умножение на u при u² = 1 возвращает орбиту:
O_{j+δ+δ} = O_j, если u ∈ O_δ, u·u = 1 (инволюция отражения ×(−1)). -/
theorem kd_mul_coset_twice {p : ℕ} {γ β u : (ZMod p)ˣ} {δ T j : ℕ}
    (hu : u ∈ kd_coset γ β δ T) (hu2 : u * u = 1) (hβT : β ^ T = 1) (hT : 0 < T) :
    kd_coset γ β (j + δ + δ) T = kd_coset γ β j T := by
  have h1 := kd_coset_mul_mem hu hβT hT (j := j)
  have h2 := kd_coset_mul_mem hu hβT hT (j := j + δ)
  have hcomp : (fun x => u * (u * x)) '' kd_coset γ β j T = kd_coset γ β (j + δ + δ) T := by
    rw [show (fun x => u * (u * x)) = (fun x => u * x) ∘ (fun x => u * x) from rfl,
      Set.image_comp]
    rw [h1, h2]
  have hid : (fun x => u * (u * x)) '' kd_coset γ β j T = kd_coset γ β j T := by
    have hfun : (fun x => u * (u * x)) = id := by
      funext x
      show u * (u * x) = x
      rw [← mul_assoc, hu2, one_mul]
    rw [hfun, Set.image_id]
  rw [← hcomp, hid]

-- ============================================================
-- §4. ОТРАЖЕНИЕ: −1 = γ^{(p−1)/2}, β^{T/2} = −1, ζ^{k/2} = −1
-- ============================================================

/-- В (ZMod p)ˣ (p простое) x² = 1 ⟹ x = 1 или x = −1. -/
theorem kd_sq_eq_one_units {p : ℕ} [Fact p.Prime] {x : (ZMod p)ˣ} (h : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have hz : ((x : ZMod p)) ^ 2 = 1 := by
    simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
  rcases sq_eq_one_iff.mp hz with h1 | h1
  · left; exact Units.ext h1
  · right; exact Units.ext h1

/-- В (ZMod p)ˣ (p ≠ 2, orderOf γ = p−1): −1 = γ^{(p−1)/2}. -/
theorem kd_neg_eq_pow_half {p : ℕ} [Fact p.Prime] {γ : (ZMod p)ˣ} (hp2 : p ≠ 2)
    (hγ : orderOf γ = p - 1) : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2) := by
  obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 :=
    Nat.odd_iff.mpr ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2)
  have hpc : p - 1 = 2 * c := by omega
  have hq : (p - 1) / 2 = c := by rw [hpc, kd_half_two_mul]
  have hx2 : (γ ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ← hγ, pow_orderOf_eq_one]
  have hxne : γ ^ ((p - 1) / 2) ≠ 1 := by
    intro h1
    have hd : orderOf γ ∣ (p - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hγ] at hd
    rw [hq] at hd
    rw [hpc] at hd
    have hcpos : 0 < c := by
      have h2 := (Fact.out : p.Prime).two_le
      omega
    have hle : 2 * c ≤ c := Nat.le_of_dvd hcpos hd
    omega
  rcases kd_sq_eq_one_units hx2 with h1 | h1
  · exact absurd h1 hxne
  · exact h1.symm

/-- При orderOf β = T = 2h (h > 0): β^h = −1 (полуход: b^{T/2} ≡ −1). -/
theorem kd_pow_half_eq_neg_one {p : ℕ} [Fact p.Prime] {β : (ZMod p)ˣ} {T h : ℕ}
    (hβT : orderOf β = T) (hT : T = 2 * h) (hh : 0 < h) : β ^ h = -1 := by
  have hsq : (β ^ h) ^ 2 = 1 := by
    rw [← pow_mul, show h * 2 = T by omega, ← hβT, pow_orderOf_eq_one]
  have hne : β ^ h ≠ 1 := by
    intro h1
    have hd : orderOf β ∣ h := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hβT, hT] at hd
    have hle : 2 * h ≤ h := Nat.le_of_dvd hh hd
    omega
  rcases kd_sq_eq_one_units hsq with h1 | h1
  · exact absurd h1 hne
  · exact h1

/-- В коммутативном кольце без делителей нуля: ζ^k = 1, k = 2c, ζ^c ≠ 1 ⟹ ζ^c = −1
(примитивный корень из единицы чётной степени). -/
theorem kd_zeta_half {R : Type*} [CommRing R] [NoZeroDivisors R] {ζ : R} {k c : ℕ}
    (hk : k = 2 * c) (hζk : ζ ^ k = 1) (hne : ζ ^ c ≠ 1) : ζ ^ c = -1 := by
  have hsq : (ζ ^ c) ^ 2 = 1 := by
    rw [← pow_mul, show c * 2 = k by omega, hζk]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact absurd h1 hne
  · exact h1

-- ============================================================
-- §5. МАШИНЕРИЯ zpowers: порядок γ^k, ⟨β⟩ = ⟨γ^k⟩
-- ============================================================

/-- Порядок γ^k равен T, если orderOf γ = k·T и k > 0. -/
theorem kd_orderOf_gpow {p : ℕ} {γ : (ZMod p)ˣ} {k T : ℕ} (hk : 0 < k)
    (hγ : orderOf γ = k * T) : orderOf (γ ^ k) = T := by
  rw [orderOf_pow, hγ, Nat.gcd_eq_right (dvd_mul_right k T), Nat.mul_comm k T,
    Nat.mul_div_left T hk]

/-- Из членства в zpowers β извлекается натуральный показатель с границей:
x ∈ ⟨β⟩ ⟹ ∃ s < T, x = β^s (при orderOf β = T > 0). -/
theorem kd_exists_pow_lt_of_mem_zpowers {p : ℕ} {β x : (ZMod p)ˣ} {T : ℕ}
    (hβT : orderOf β = T) (hx : x ∈ Subgroup.zpowers β) : ∃ s < T, x = β ^ s := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hTpos : 0 < T := by rw [← hβT]; exact orderOf_pos β
  have hge : 0 ≤ z % (T : ℤ) := Int.emod_nonneg z (by exact_mod_cast hTpos.ne')
  refine ⟨(z % (T : ℤ)).toNat, ?_, ?_⟩
  · rw [Int.toNat_lt hge]
    exact Int.emod_lt_of_pos z (by exact_mod_cast hTpos)
  · have h1 : β ^ (z % (T : ℤ)) = β ^ z := by
      simpa [hβT] using zpow_mod_orderOf β z
    have hcast : (((z % (T : ℤ)).toNat : ℕ) : ℤ) = z % (T : ℤ) := Int.toNat_of_nonneg hge
    calc x = β ^ z := hz.symm
      _ = β ^ (z % (T : ℤ)) := h1.symm
      _ = β ^ (((z % (T : ℤ)).toNat : ℕ) : ℤ) := by rw [hcast]
      _ = β ^ (z % (T : ℤ)).toNat := by rw [zpow_natCast]

/-- Совпадение подгрупп ⟨β⟩ = ⟨γ^k⟩: β ∈ ⟨γ^k⟩ и порядки равны T. -/
theorem kd_zpowers_eq_of_orderOf {p : ℕ} {γ β : (ZMod p)ˣ} {k T s : ℕ}
    (hγk : orderOf (γ ^ k) = T) (hβ : β = (γ ^ k) ^ s) (hβT : orderOf β = T) :
    Subgroup.zpowers β = Subgroup.zpowers (γ ^ k) := by
  refine Subgroup.eq_of_le_of_card_ge (H := Subgroup.zpowers β)
    (K := Subgroup.zpowers (γ ^ k)) ?_ ?_
  · rw [Subgroup.zpowers_le, Subgroup.mem_zpowers_iff]
    exact ⟨(s : ℤ), by rw [zpow_natCast, hβ]⟩
  · rw [Nat.card_zpowers, Nat.card_zpowers, hγk, hβT]

/-- Вариант через порядок γ: orderOf γ = k·T, β = (γ^k)^s, orderOf β = T. -/
theorem kd_zpowers_eq_of_pow {p : ℕ} {γ β : (ZMod p)ˣ} {k T s : ℕ} (hk : 0 < k)
    (hγ : orderOf γ = k * T) (hβ : β = (γ ^ k) ^ s) (hβT : orderOf β = T) :
    Subgroup.zpowers β = Subgroup.zpowers (γ ^ k) :=
  kd_zpowers_eq_of_orderOf (kd_orderOf_gpow hk hγ) hβ hβT

-- ============================================================
-- §6. δ-ПРАВИЛО: −1 ∈ O_δ, отражение O_j → O_{j+δ}
-- ============================================================

/-- ГЛАВНАЯ ЛЕММА (δ-правило, общая форма): −1 ∈ O_δ, δ = ((p−1)/2) mod k.
Достаточно ⟨β⟩ = ⟨γ^k⟩ (т.е. ⟨10⟩ = ⟨g^k⟩) и представления
−1 = γ^{(p−1)/2}. -/
theorem kd_neg_mem_coset {p : ℕ} {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hzp : Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)) (hβT : orderOf β = T)
    (hnegpow : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) :
    (-1 : (ZMod p)ˣ) ∈ kd_coset γ β (kd_delta p k) T := by
  obtain ⟨s, hs, hspow⟩ :
      ∃ s < T, (γ ^ k) ^ ((p - 1) / 2 / k) = β ^ s := by
    apply kd_exists_pow_lt_of_mem_zpowers hβT
    rw [hzp]
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨(((p - 1) / 2 / k : ℕ) : ℤ), by rw [zpow_natCast]⟩
  refine ⟨s, hs, ?_⟩
  rw [hnegpow, kd_delta_decomp p k, pow_add, ← hspow, ← pow_mul, mul_comm]

/-- Безусловный случай чётного T: −1 = β^{T/2} ∈ O_0 (δ = 0). -/
theorem kd_neg_mem_coset_zero_of_even {p : ℕ} [Fact p.Prime] (γ β : (ZMod p)ˣ)
    {T : ℕ} (hβT : orderOf β = T) (hT : T % 2 = 0) :
    (-1 : (ZMod p)ˣ) ∈ kd_coset γ β 0 T := by
  obtain ⟨h, hTh⟩ : ∃ h, T = 2 * h :=
    ⟨T / 2, (kd_two_mul_div_two hT).symm⟩
  have hTpos : 0 < T := by rw [← hβT]; exact orderOf_pos β
  have hh : 0 < h := by omega
  refine ⟨h, by omega, ?_⟩
  show (-1 : (ZMod p)ˣ) = γ ^ 0 * β ^ h
  rw [pow_zero, one_mul]
  exact (kd_pow_half_eq_neg_one hβT hTh hh).symm

/-- δ-правило с гипотезой β = (γ^k)^s: −1 ∈ O_δ. -/
theorem kd_neg_mem_coset_of_pow {p : ℕ} {γ β : (ZMod p)ˣ} {k T s : ℕ}
    (hγk : orderOf (γ ^ k) = T) (hβ : β = (γ ^ k) ^ s) (hβT : orderOf β = T)
    (hnegpow : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) :
    (-1 : (ZMod p)ˣ) ∈ kd_coset γ β (kd_delta p k) T :=
  kd_neg_mem_coset (kd_zpowers_eq_of_orderOf hγk hβ hβT) hβT hnegpow

/-- Отражение ×(−1) (или ×u для любого u ∈ O_δ): O_j → O_{j+δ}. -/
theorem kd_reflect_coset {p : ℕ} {γ β u : (ZMod p)ˣ} {δ T : ℕ}
    (hu : u ∈ kd_coset γ β δ T) (hβT : β ^ T = 1) (hT : 0 < T) (j : ℕ) :
    (fun x => u * x) '' kd_coset γ β j T = kd_coset γ β (j + δ) T := by
  obtain ⟨u₀, hu₀, hue⟩ := hu
  exact kd_coset_mul_of_eq hue hu₀ hβT hT

/-- ДВОЙНОЕ ОТРАЖЕНИЕ: (×(−1))² возвращает O_j (при δ = k/2: O_{j+k} = O_j). -/
theorem kd_reflect_twice {p : ℕ} {γ β : (ZMod p)ˣ} {δ T j : ℕ}
    (hneg : (-1 : (ZMod p)ˣ) ∈ kd_coset γ β δ T) (hβT : β ^ T = 1) (hT : 0 < T) :
    kd_coset γ β (j + δ + δ) T = kd_coset γ β j T := by
  have hu2 : (-1 : (ZMod p)ˣ) * (-1) = 1 := by
    rw [neg_mul_neg, one_mul]
  exact kd_mul_coset_twice hneg hu2 hβT hT

/-- δ-ПРАВИЛО, ЧЁТНЫЙ T: δ = 0, отражение сохраняет каждую орбиту
(самодополнение орбит). -/
theorem kd_delta_rule_even {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T : ℕ}
    (hkT : k * T = p - 1) (hβT : orderOf β = T) (hT : T % 2 = 0) (j : ℕ) :
    kd_delta p k = 0 ∧
      (fun x => (-1 : (ZMod p)ˣ) * x) '' kd_coset γ β j T = kd_coset γ β j T := by
  have hTpos : 0 < T := by rw [← hβT]; exact orderOf_pos β
  refine ⟨kd_delta_eq_zero_of_even hkT hT, ?_⟩
  have := kd_reflect_coset (kd_neg_mem_coset_zero_of_even γ β hβT hT)
    (by rw [← hβT, pow_orderOf_eq_one]) hTpos j
  simpa using this

/-- δ-ПРАВИЛО, НЕЧЁТНЫЙ T: δ = k/2, отражение обменивает O_j ↔ O_{j+k/2}
(и двукратное отражение возвращает O_j). -/
theorem kd_delta_rule_odd {p : ℕ} [Fact p.Prime] {γ β : (ZMod p)ˣ} {k T s : ℕ}
    (hp : p % 2 = 1) (hkT : k * T = p - 1) (hγk : orderOf (γ ^ k) = T)
    (hβ : β = (γ ^ k) ^ s) (hβT : orderOf β = T)
    (hnegpow : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2)) (hT : T % 2 = 1) (j : ℕ) :
    kd_delta p k = k / 2 ∧
      (fun x => (-1 : (ZMod p)ˣ) * x) '' kd_coset γ β j T = kd_coset γ β (j + k / 2) T := by
  have hTpos : 0 < T := by rw [← hβT]; exact orderOf_pos β
  have hδ : kd_delta p k = k / 2 := (kd_delta_eq_half_of_odd hp hkT hT).2
  have hmem : (-1 : (ZMod p)ˣ) ∈ kd_coset γ β (k / 2) T := by
    have := kd_neg_mem_coset_of_pow hγk hβ hβT hnegpow
    simpa [hδ] using this
  exact ⟨hδ, kd_reflect_coset hmem (by rw [← hβT, pow_orderOf_eq_one]) hTpos j⟩

-- ============================================================
-- §7. ХАРАКТЕРНАЯ ФОРМА (обобщение Теоремы G): χ(p−n) = (−1)^T·χ(n)
-- ============================================================

/-- Ядро характерной формы (чистая алгебра): ζ^((p−1)/2) = (−1)^T,
если ζ^k = 1 и (при нечётном T) ζ^{k/2} = −1. -/
theorem kd_zeta_pow_half {R : Type*} [CommRing R] {ζ : R} {k T p : ℕ}
    (hkT : k * T = p - 1) (hp : p % 2 = 1) (hζk : ζ ^ k = 1)
    (hζhalf : T % 2 = 1 → ζ ^ (k / 2) = -1) :
    ζ ^ ((p - 1) / 2) = (-1 : R) ^ T := by
  have hp2 : (p - 1) % 2 = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, p = 2 * c + 1 := Nat.odd_iff.mpr hp
    rw [show p - 1 = 2 * c by omega]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right 2 c)
  rcases Nat.even_or_odd T with hev | hodd
  · -- T чётно
    have hT : T % 2 = 0 := Nat.even_iff.mp hev
    have h2T : 2 * (T / 2) = T := kd_two_mul_div_two hT
    have hpl : p - 1 = 2 * (k * (T / 2)) := by
      rw [← hkT]
      calc k * T = k * (2 * (T / 2)) := by rw [h2T]
        _ = 2 * (k * (T / 2)) := by ring
    have hm : (p - 1) / 2 = k * (T / 2) := by
      rw [hpl]
      exact kd_half_two_mul (k * (T / 2))
    rw [hm, pow_mul, hζk, one_pow, hev.neg_one_pow]
  · -- T нечётно; тогда k чётно
    have hT : T % 2 = 1 := Nat.odd_iff.mp hodd
    have hk2 : k % 2 = 0 := by
      have h1 : (k * T) % 2 = k % 2 := by
        rw [Nat.mul_mod, hT, mul_one, Nat.mod_mod]
      have h2 : (k * T) % 2 = 0 := by rw [hkT, hp2]
      omega
    have hk2' : 2 * (k / 2) = k := kd_two_mul_div_two hk2
    have hpl : p - 1 = 2 * ((k / 2) * T) := by
      rw [← hkT]
      calc k * T = (2 * (k / 2)) * T := by rw [hk2']
        _ = 2 * ((k / 2) * T) := by ring
    have hm : (p - 1) / 2 = (k / 2) * T := by
      rw [hpl]
      exact kd_half_two_mul ((k / 2) * T)
    rw [hm, pow_mul, hζhalf hT]

/-- ОБОБЩЕНИЕ ТЕОРЕМЫ G (характерная форма). Пусть χ: (ZMod p)ˣ →* R —
характер с χ(g) = ζ, где ζ^k = 1 (и ζ^{k/2} = −1 при нечётном T, т.е. ζ —
примитивный корень порядка k). Тогда для всех n:

    χ(−n) = χ(p−n) = (−1)^T·χ(n),

т.е. «знак отражения» равен (−1)^T (чётности периода T), а не p mod 4;
при k = 2 это Теорема G (`os_ls_reflect_pow`: χ(−1) = (−1)^{(p−1)/2} = (−1)^T). -/
theorem kd_chi_reflect {p : ℕ} [Fact p.Prime] {γ : (ZMod p)ˣ} {k T : ℕ} {R : Type*}
    [CommRing R] {ζ : R} (hp2 : p ≠ 2) (hγ : orderOf γ = p - 1)
    (hkT : k * T = p - 1) (hp : p % 2 = 1) (hζk : ζ ^ k = 1)
    (hζhalf : T % 2 = 1 → ζ ^ (k / 2) = -1)
    (χ : (ZMod p)ˣ →* R) (hχγ : χ γ = ζ) (n : (ZMod p)ˣ) :
    χ ((-1 : (ZMod p)ˣ) * n) = (-1 : R) ^ T * χ n := by
  have hneg : (-1 : (ZMod p)ˣ) = γ ^ ((p - 1) / 2) := kd_neg_eq_pow_half hp2 hγ
  calc χ ((-1 : (ZMod p)ˣ) * n) = χ (-1) * χ n := map_mul χ _ _
    _ = χ (γ ^ ((p - 1) / 2)) * χ n := by rw [← hneg]
    _ = (χ γ) ^ ((p - 1) / 2) * χ n := by rw [map_pow]
    _ = ζ ^ ((p - 1) / 2) * χ n := by rw [hχγ]
    _ = (-1 : R) ^ T * χ n := by rw [kd_zeta_pow_half hkT hp hζk hζhalf]

-- ============================================================
-- §8. ВИТРИНЫ: k=2 (p=13), k=3 (p=103), k=4 (p=53)
-- ============================================================

namespace KDeltaWitness

open KDelta

/-- ord_13(10) = 6 (период 1/13 = 0.(076923)). -/
theorem w13_T : orderOf (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) = 6 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 6)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- p = 13 — k=2: δ = 0 (чётное T = 6). -/
theorem w13_delta : kd_delta 13 2 = 0 := by decide

/-- p = 13: −1 ∈ O_0 (к = 2, T = 6): 10^3 = 12 = −1 (mod 13). -/
theorem w13_neg_mem :
    (-1 : (ZMod 13)ˣ) ∈ kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
      (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) 0 6 := by
  refine ⟨3, by norm_num, ?_⟩
  decide

/-- p = 13: отражение сохраняет орбиту O_0 (δ = 0). -/
theorem w13_reflect (j : ℕ) :
    (fun x => (-1 : (ZMod 13)ˣ) * x) ''
        kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
          (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) j 6 =
      kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 13))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 13)) j 6 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact (kd_delta_rule_even (p := 13) (γ := ZMod.unitOfCoprime 2 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 2) (T := 6)
    (by norm_num) w13_T (by norm_num) j).2

/-- ord_103(10) = 34 (период 1/103; k = 3). -/
theorem w103_T : orderOf (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 103)) = 34 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 34)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- p = 103 — k=3: δ = 0 (чётное T = 34; следствие: при нечётном k всегда δ = 0). -/
theorem w103_delta : kd_delta 103 3 = 0 := by decide

/-- p = 103: −1 ∈ O_0: 10^17 = 102 = −1 (mod 103). -/
theorem w103_neg_mem :
    (-1 : (ZMod 103)ˣ) ∈ kd_coset (ZMod.unitOfCoprime 5 (by norm_num : Nat.Coprime 5 103))
      (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 103)) 0 34 := by
  refine ⟨17, by norm_num, ?_⟩
  decide

/-- p = 103: отражение сохраняет орбиту (δ = 0). -/
theorem w103_reflect (j : ℕ) :
    (fun x => (-1 : (ZMod 103)ˣ) * x) ''
        kd_coset (ZMod.unitOfCoprime 5 (by norm_num : Nat.Coprime 5 103))
          (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 103)) j 34 =
      kd_coset (ZMod.unitOfCoprime 5 (by norm_num : Nat.Coprime 5 103))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 103)) j 34 := by
  haveI : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  exact (kd_delta_rule_even (p := 103) (γ := ZMod.unitOfCoprime 5 (by norm_num))
    (β := ZMod.unitOfCoprime 10 (by norm_num)) (k := 3) (T := 34)
    (by norm_num) w103_T (by norm_num) j).2

/-- ord_53(10) = 13 (период 1/53; k = 4). -/
theorem w53_T : orderOf (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) = 13 := by
  refine (orderOf_eq_iff (by norm_num : 0 < 13)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- Порядок γ^4 = 16 в (ZMod 53)ˣ равен 13 (= T). -/
theorem w53_gk : orderOf ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) ^ 4) = 13 := by
  have h : ((ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53)) ^ 4) =
      ZMod.unitOfCoprime 16 (by norm_num : Nat.Coprime 16 53) := by decide
  rw [h]
  refine (orderOf_eq_iff (by norm_num : 0 < 13)).mpr ⟨by decide, ?_⟩
  intro m hm1 hm2
  interval_cases m <;> decide

/-- p = 53 — k=4: δ = 2 = k/2 (нечётное T = 13; обмен O_j ↔ O_{j+2}). -/
theorem w53_delta : kd_delta 53 4 = 2 := by decide

/-- p = 53: −1 = 2^2·10^7 ∈ O_2 (обмен: −1 лежит в O_{k/2}). -/
theorem w53_neg_mem :
    (-1 : (ZMod 53)ˣ) ∈ kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
      (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) 2 13 := by
  refine ⟨7, by norm_num, ?_⟩
  decide

/-- p = 53: отражение обменивает O_j ↔ O_{j+2} (δ = k/2 = 2). -/
theorem w53_reflect (j : ℕ) :
    (fun x => (-1 : (ZMod 53)ˣ) * x) ''
        kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
          (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) j 13 =
      kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) (j + 2) 13 := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact kd_reflect_coset w53_neg_mem (by decide) (by norm_num) j

/-- p = 53: двукратное отражение возвращает орбиту: O_{j+4} = O_j. -/
theorem w53_reflect_twice (j : ℕ) :
    kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) (j + 2 + 2) 13 =
      kd_coset (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 53))
        (ZMod.unitOfCoprime 10 (by norm_num : Nat.Coprime 10 53)) j 13 := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  exact kd_reflect_twice w53_neg_mem (by decide) (by norm_num)

end KDeltaWitness

-- ============================================================
-- §9. TODO: ТОЧНЫЕ ЦЕЛИ, НЕ ФОРМАЛИЗОВАННЫЕ ЗДЕСЬ (без заглушек)
-- ============================================================

/-!
### TODO-1 (цикличность: безусловное ⟨10⟩ = ⟨g^k⟩)

В §5–§6 совпадение подгрупп ⟨β⟩ = ⟨γ^k⟩ берётся готовым (теорема
`kd_zpowers_eq_of_orderOf`: β = (γ^k)^s, порядки равны T). Математически
это автоматично: (ZMod p)ˣ циклическая (`IsCyclic (ZMod p)ˣ`,
`RingTheory/ZMod/UnitsCyclic.lean`), γ примитивен (orderOf γ = p−1), а
orderOf (γ^k) = (p−1)/gcd(p−1,k) = T, поэтому 10 ∈ ⟨γ⟩ и его порядок T даёт
⟨10⟩ = ⟨γ^k⟩ (единственность подгруппы порядка T). Схема формализации:

  `kd_zpowers_eq_unconditional (hp : p ≠ 2) (hγ : orderOf γ = p - 1)
      (hβT : orderOf β = T) (hk : 0 < k) (hkT : k * T = p - 1) :
      Subgroup.zpowers β = Subgroup.zpowers (γ ^ k)`

Шаги: (i) `Nat.card (ZMod p)ˣ = p − 1` (`ZMod.card_units`);
(ii) `Subgroup.card_eq_iff_eq_top` + `Nat.card_zpowers` ⟹ zpowers γ = ⊤;
(iii) `Subgroup.mem_zpowers_iff` ⟹ β = γ^e (e : ℤ);
(iv) β^T = 1 ⟹ (kT) ∣ eT в ℤ ⟹ k ∣ e ⟹ β ∈ ⟨γ^k⟩;
(v) заключение — `kd_zpowers_eq_of_orderOf`.

### TODO-2 (композиция с Максимумом T-периода: Finset-уровень и oc_orbit)

Орбиты §3 — множества в (ZMod p)ˣ. Прямой мост к `oc_orbit` из
`orbit_classes.lean` (множество представителей {n·b^s mod p : s < T} в ℕ):

  `kd_coset_nat (p b g k j T : ℕ) : Finset ℕ :=
      (Finset.range T).image (fun s => (g^j * b^s) % p)`

и цели: `kd_coset_nat_mul_g`, `kd_coset_nat_card` (card = T при p ∤ n, n ≠ 0),
`kd_coset_nat_neg` (n ↦ p−n переводит O_j в O_{j+δ}). Требуется биекция
«остаток ↔ единица ZMod p» (инъективность каста при < p) — ср. `oc_card_orbit`.

### TODO-3 (цифровая сторона: 9-комплемент и Миди)

При чётном T: −1 = b^{T/2} ∈ O_0, значит 9-комплемент периода (n ↦ p−n)
переводит орбиту в себя сдвигом на T/2 внутри орбиты (Миди, ср. `os_nine_sym`
и `os_dn_comp` в `orbit_symmetry.lean`). При нечётном T 9-комплемент переводит
период O_j в период O_{j+k/2}. Цель:

  `kd_digits_comp_nine (hT : T % 2 = 0) (n) (i) :
      oc_d p b (p - n) i = b - 1 - oc_d p b n i`  (уже `os_dn_comp`);
  `kd_nine_orbit (hT : T % 2 = 0) : oc_orbit p b (p - n) T = oc_orbit p b n T`
  (т.е. 9-комплемент периода остаётся в своей орбите) — формализация требует
  связки Леммы A (`oc_shift_multi`) с покомпонентным комплементом.

### TODO-4 (k = 2 ⟹ Теорема G, точная связка)

Формально `kd_delta_two_eq_zero_iff_mod_four` даёт δ = 0 ⟺ p ≡ 1 (mod 4).
Связка с `os_ls_palindrome` / `os_ls_antisym` (символ Лежандра = характер
порядка 2, χ(g) = −1, hζhalf выполняется) — прямое следствие
`kd_chi_reflect` при k = 2, T = (p−1)/2 и χ = символа Лежандра (в
`MulChar`-терминах); выписано в §7.

### TODO-5 (X-инварианты, пункт 32 плана — отдельный файл)

X(p−n) = −X(n) (T чётно) / 9 − X(n) (T нечётно); X(n·10^s) = (−1)^s X(n)
при чётном T — требует знакопеременных сумм цифр по периоду (машинерия
`osy_X`/DFT-3), в этот файл не входит.
-/

end KDelta
