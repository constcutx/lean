/-
  costas.lean — Costas-массивы малых порядков и де Брёйн-циклы (LEANIFY §112, P3).

  ИСТОЧНИКИ:
  * ath/research/gz1_costas_proof.tex — теорема GZ1 (T23): цифры unfolded-периода
    1/P в базе b (ord_P(b) = P−1) образуют массив Костаса при b ≥ 2P; при
    P < b < 2P кратность вектора сдвига ≤ 2. Численно: 4173 базы с b ≥ 2P
    (0 нарушений), 1256 баз с P < b < 2P (максимум кратности ровно 2),
    Welch W1 (остатки r_n = b^n mod P) — Костас при любой базе (840 баз,
    0 нарушений).
  * ath/research/m16_debruijn_fkm.py, m16_fkm_results.txt — период 1/P в базе 2
    совпадает с де Брёйновским циклом B(2,k) ⟺ P ∈ {3,5}: 1/3 = 0.(01) = B(2,1),
    1/5 = 0.(0011) = B(2,2); B(2,3) = 00010111 — точный префикс периода 1/11
    (длина 10 ≠ 8: 1/11 НЕ де Брёйн); P = 2^k+1 ⟹ период = 0^k 1^k (длина 2k),
    полный reptend ⟺ 2k = 2^k ⟺ k ∈ {1,2}. Классификация S56/S49.6, M16/T54.
  * ath/docs/LEANIFY_PLAN.md §112 (P3, агент A9) — постановка: витрины
    Costas/де Брёйна малых размеров по остаточному принципу.

  ЧТО ЗДЕСЬ:
  §1 определение Costas-массива (перестановка без повторяющихся векторов сдвига);
  §2 витрины Костаса: перебор decide — порядок 4: 12 массивов и 2 класса
     симметрии, порядок 5: 40 массивов и 6 классов; явные примеры Welch W1
     (p = 5, g = 2), Welch W2 (p = 7, g = 3) и Lempel G2(7);
  §3 де Брёйн: B(2,1) = 01, B(2,2) = 0011, B(2,3) = 00010111; бинарные периоды
     1/3, 1/5, 1/7, 1/11, 1/17; единственность класса цикла порядка 2;
     арифметическое ядро классификации «только P ∈ {3,5}»;
  §4 замечание о связи с Welch/DDC (RDS ⟺ FR, T38/M23) и нашими стыковочными
     парами (LEANIFY §82/§84/§85) — только комментарий, без деклараций.

  Компиляция: python3 ath/lean/m2_compile.py costas.lean --olean
  Ограничения соблюдены: 0 sorry / 0 axiom / 0 native_decide; все витрины —
  kernel-`decide` (никаких внешних решателей). Реестры не трогались.
-/

import Mathlib

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.style.haveILetI false

namespace Costas

/-! ## §1. Определение Costas-массива -/

/-- Значение π(i) как целое число; вне диапазона [0, n) возвращает −1. -/
def getv {n : ℕ} (π : Fin n → Fin n) (i : ℕ) : ℤ :=
  if h : i < n then (π ⟨i, h⟩).val else -1

/-- Перестановочность: сюръективность функции `Fin n → Fin n` (что на конечном
типе равносильно биективности). -/
abbrev IsPerm {n : ℕ} (π : Fin n → Fin n) : Prop := ∀ y, ∃ x, π x = y

/-- Условие «различных векторов сдвига»: для каждого h ≥ 1 отображение
`i ↦ π(i+h) − π(i)` инъективно (на индексах, где i+h < n). Вместе с попарной
различностью горизонталей (разные h дают разные первые координаты) это в
точности классическое определение Costas-массива (Golomb–Taylor 1984;
Drakakis, «An introduction to Costas arrays»). -/
abbrev ShiftInj {n : ℕ} (π : Fin n → Fin n) : Prop :=
  ∀ h : Fin n, 1 ≤ h.val → ∀ i : Fin n, i.val + h.val < n →
    ∀ j : Fin n, j.val + h.val < n →
      getv π (i.val + h.val) - getv π i.val = getv π (j.val + h.val) - getv π j.val →
        i = j

/-- Costas-массив порядка n: перестановка n точек (по одной в каждой строке и
столбце) без повторяющихся векторов сдвига (идеальная функция неопределённости
по дальности/скорости). `abbrev` — чтобы typeclass-поиск `Decidable` видел
структуру предиката (иначе `decide` не сработает). -/
abbrev IsCostas {n : ℕ} (π : Fin n → Fin n) : Prop := IsPerm π ∧ ShiftInj π

/-! ## §2. Витрины: Costas-массивы порядков 4 и 5 -/

/-- Перебор всех 4^4 = 256 функций `Fin 4 → Fin 4` (в т.ч. 24 перестановок):
Costas-массивов ровно 12 (ср. OEIS A008404: 1, 2, 4, 12, 40, …). -/
theorem costas_count4 :
    ((Finset.univ : Finset (Fin 4 → Fin 4)).filter (fun f => IsCostas f)).card = 12 := by
  decide

/-- Все 12 Costas-массивов порядка 4 — явный список (витрина «перебор 4!
перестановок»): это в точности пары, дающие два класса симметрии. -/
theorem costas4_explicit :
    (Finset.univ.filter (fun π : Fin 4 → Fin 4 => IsCostas π)) =
      {![0, 1, 3, 2], ![0, 2, 3, 1], ![0, 3, 1, 2], ![1, 0, 2, 3], ![1, 2, 0, 3],
       ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 1, 3, 0], ![2, 3, 1, 0], ![3, 0, 2, 1],
       ![3, 1, 0, 2], ![3, 2, 0, 1]} := by
  decide

/-- Перебор всех 5^5 = 3125 функций `Fin 5 → Fin 5`: Costas-массивов ровно 40
(OEIS A008404: 40). -/
theorem costas_count5 :
    ((Finset.univ : Finset (Fin 5 → Fin 5)).filter (fun f => IsCostas f)).card = 40 := by
  decide

-- ============================================================
-- Симметрии квадрата и классы эквивалентности.
-- Действия (операции над массивом-перестановкой π): транспозиция tr = π⁻¹
-- (отражение в главной диагонали), fv: i ↦ n−1−π(i) (вертикальное отражение),
-- fh: i ↦ π(n−1−i) (горизонтальное отражение). Вместе они порождают группу
-- симметрий квадрата D4 из 8 элементов; ниже выписаны все 8 как композиции.
-- Канонический вид canon = min кода среди 8 симметричных копий.
-- ============================================================

/-- Первый прообраз (для транспозиции): если π — перестановка, это π⁻¹.
Вычислимая функция (foldl, без Classical.choose), дружественная `decide`. -/
def findPre {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n :=
  fun y =>
    ((List.range n).foldl
      (fun acc i =>
        match acc with
        | some _ => acc
        | none => if h : i < n then (if π ⟨i, h⟩ = y then some ⟨i, h⟩ else none) else none)
      none).getD y

/-- Транспозиция массива: π ↦ π⁻¹ (отражение в главной диагонали). -/
def tr {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n := findPre π

/-- Вертикальное отражение: i ↦ n−1−π(i). -/
def fv {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n := fun i => Fin.rev (π i)

/-- Горизонтальное отражение: i ↦ π(n−1−i). -/
def fh {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n := fun i => π (Fin.rev i)

/-- Значение π(i) в виде ℕ (вне диапазона — 0). -/
def getn {n : ℕ} (π : Fin n → Fin n) (i : ℕ) : ℕ :=
  if h : i < n then (π ⟨i, h⟩).val else 0

/-- Кодирование массива порядковым числом в системе счисления n+1. -/
def enc {n : ℕ} (π : Fin n → Fin n) : ℕ :=
  (List.range n).foldl (fun a i => a * (n + 1) + getn π i) 0

/-- Все 8 симметрий квадрата, применённые к π (id, tr, fv, fh, rot180, rot90,
rot270, анти-транспозиция) — замкнутое множество композиций D4. -/
def ops {n : ℕ} (π : Fin n → Fin n) : List (Fin n → Fin n) :=
  [π, tr π, fv π, fh π, fv (fh π), fv (tr π), tr (fv π), fv (fh (tr π))]

/-- Минимум непустого списка натуральных (0 на пустом — заглушка). -/
def minL : List ℕ → ℕ
  | [] => 0
  | a :: t => t.foldl min a

/-- Канонический вид массива: минимум кодов по 8 симметриям. -/
def canon {n : ℕ} (π : Fin n → Fin n) : ℕ := minL ((ops π).map (fun f => enc f))

/-- Классов симметрии у Costas-массивов порядка 4 ровно 2 (12/8 не целое:
орбиты размеров 4 и 8; внешняя проверка Питоном — 2). -/
theorem costas_classes4 :
    ((Finset.univ.filter (fun π : Fin 4 → Fin 4 => IsCostas π)).image
      (fun π => canon π)).card = 2 := by
  decide

/-- Классов симметрии у Costas-массивов порядка 5 ровно 6 (орбиты 4+4+8+8+8+8). -/
theorem costas_classes5 :
    ((Finset.univ.filter (fun π : Fin 5 → Fin 5 => IsCostas π)).image
      (fun π => canon π)).card = 6 := by
  decide

/-- Классы порядка 4 представляют (0,1,3,2) и (0,2,3,1): канонические виды
различны. -/
theorem costas_classes4_reps :
    canon ![0, 1, 3, 2] ≠ canon (![0, 2, 3, 1] : Fin 4 → Fin 4) := by
  decide

/-- Welch W1 (p = 5, g = 2): π(i) = 2^i mod 5 = (1,2,4,3) ∼ (0,1,3,2) — Costas. -/
def welchW1_5 : Fin 4 → Fin 4 := ![0, 1, 3, 2]

/-- Welch W1 на p = 5 даёт Costas-массив порядка 4 (классика; в числах GZ1 —
«остатки r_n = b^n mod P — массив Костаса при любой первообразной базе»). -/
theorem welchW1_5_costas : IsCostas welchW1_5 := by
  decide

/-- Welch W2 (p = 7, g = 3): W1(7) = (1,3,2,6,4,5) минус угловая точка (i=1,
значение 1), перенумерация (0..4) → (1,0,4,2,3) — Costas порядка p−2 = 5.
(W1 даёт порядок p−1; порядок 5 — именно W2-вариант семейства Уэлча.) -/
def welchW2_7 : Fin 5 → Fin 5 := ![1, 0, 4, 2, 3]

/-- Welch W2 при p = 7 — Costas-массив порядка 5. -/
theorem welchW2_7_costas : IsCostas welchW2_7 := by
  decide

/-- Lempel G2(7) (a = b = 3, α^i + α^j = 1, i,j = 1..5 → j = (5,3,2,4,1)) —
Costas порядка q−2 = 5 (та же конструкция Голомба, что и W2). -/
def lempel7 : Fin 5 → Fin 5 := ![4, 2, 1, 3, 0]

/-- Lempel G2(7) — Costas-массив порядка 5. -/
theorem lempel7_costas : IsCostas lempel7 := by
  decide

/-! ## §3. де Брёйн: цикл B(2,k) и бинарные периоды 1/P -/

/-- Циклическое окно длины k с позиции i списка l (индексы по модулю длины):
j ↦ l[(i+j) mod |l|]. -/
def window {k : ℕ} (l : List Bool) (i : ℕ) : Fin k → Bool :=
  fun j => l.getD ((i + j.val) % l.length) false

/-- Де Брёйновский цикл порядка k (бинарный, длина 2^k): все 2^k слов длины k
встречаются ровно по одному разу. Формально: длина = 2^k и число различных
циклических окон = 2^k; окон ровно 2^k штук, поэтому «не более 2^k различных
значений» превращается в «ровно по разу». -/
abbrev IsDeBruijn (k : ℕ) (l : List Bool) : Prop :=
  l.length = 2 ^ k ∧
    ((Finset.univ : Finset (Fin l.length)).image
      (fun i => window (k := k) l i.val)).card = 2 ^ k

/-- Лексикографически наименьший (FKM, prefer-0) де Брёйновский цикл B(2,1). -/
def b21 : List Bool := [false, true]

/-- B(2,2) — лексикографически наименьший цикл порядка 2 (единственный класс). -/
def b22 : List Bool := [false, false, true, true]

/-- B(2,3) = 00010111 — лексикографически наименьший цикл порядка 3. -/
def b23 : List Bool := [false, false, false, true, false, true, true, true]

/-- B(2,1) = 01 — де Брёйновский цикл порядка 1 (единственный). -/
theorem b21_debruijn : IsDeBruijn 1 b21 := by
  decide

/-- B(2,2) = 0011 — де Брёйновский цикл порядка 2 (единственный). -/
theorem b22_debruijn : IsDeBruijn 2 b22 := by
  decide

/-- B(2,3) = 00010111 — де Брёйновский цикл порядка 3 (классов два, B — минимальный). -/
theorem b23_debruijn : IsDeBruijn 3 b23 := by
  decide

/-- Все двоичные списки длины 4 (в лексикографическом порядке, MSB первым). -/
def allBits (L : ℕ) : List (List Bool) :=
  (List.range (2 ^ L)).map
    (fun m => (List.range L).map (fun i => ((m / 2 ^ (L - 1 - i)) % 2 == 1)))

/-- Циклические ротации списка l. -/
def rotationsOf {α : Type} (l : List α) : List (List α) :=
  (List.range l.length).map (fun r => l.drop r ++ l.take r)

/-- Единственность класса цикла порядка 2: все де Брёйновские списки длины 4 —
ровно ротации 0011 (0011, 0110, 1001, 1100). -/
theorem debruijn2_unique_class :
    ((allBits 4).filter (fun l => decide (IsDeBruijn 2 l))).toFinset =
      (rotationsOf b22).toFinset := by
  decide

/-- Аналогично для порядка 1: де Брёйновские списки длины 2 — ротации 01. -/
theorem debruijn1_unique_class :
    ((allBits 2).filter (fun l => decide (IsDeBruijn 1 l))).toFinset =
      (rotationsOf b21).toFinset := by
  decide

/-- Период 1/P в базе 2 (цифры после запятой), длинным делением с началом
r = 1; останавливается, когда остаток снова 1. Топлива P шагов достаточно
(остатков P−1). -/
def binPeriodAux (P : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, r =>
      let r2 := (2 * r) % P
      let b := decide (P ≤ 2 * r)
      if r2 = 1 then [b] else b :: binPeriodAux P fuel r2

/-- Период дроби 1/P в базе 2. -/
def binPeriod (P : ℕ) : List Bool := binPeriodAux P P 1

/-- 1/3 = 0.(01)₂: период совпадает с B(2,1). -/
theorem period3_eq_B21 : binPeriod 3 = b21 := by
  decide

/-- 1/5 = 0.(0011)₂: период совпадает с B(2,2). -/
theorem period5_eq_B22 : binPeriod 5 = b22 := by
  decide

/-- 1/7 = 0.(001)₂ — не де Брёйн (длина 3 ≠ 2^k; контрпример для «малых P»). -/
theorem period7 : binPeriod 7 = [false, false, true] := by
  decide

/-- 1/17 = 0.(00001111)₂: длина 8 = 2·4 = ord₁₇(2), но 8 ≠ 16 = 2^4 —
    Ферма-простое 17 не даёт совпадения с B(2,4). -/
theorem period17 : binPeriod 17 = [false, false, false, false, true, true, true, true] := by
  decide

/-- 1/11 = 0.(0001011101)₂, длина 10. -/
theorem period11 :
    binPeriod 11 = [false, false, false, true, false, true, true, true, false, true] := by
  decide

/-- B(2,3) = 00010111 — точный префикс периода 1/11 (факт M16/T54). -/
theorem period11_prefix_B23 : (binPeriod 11).take 8 = b23 := by
  decide

/-- При этом весь период 1/11 НЕ де Брёйновский (длина 10 ≠ 8 = 2^3). -/
theorem period11_not_debruijn : ¬ IsDeBruijn 3 (binPeriod 11) := by
  decide

/-- Витрина совпадения: у 1/3 и 1/5 период — де Брёйновский цикл. -/
theorem period3_5_debruijn : IsDeBruijn 1 (binPeriod 3) ∧ IsDeBruijn 2 (binPeriod 5) := by
  decide

/-- Конечная витрина классификации (строго в пределах P < 32): период 1/P в
базе 2 совпадает с B(2,1) или B(2,2) только при P ∈ {3,5}. Общий факт
«⟺ P ∈ {3,5}» для всех простых P — M16/S56 (численный/структурный отчёт),
в Lean доказано его арифметическое ядро ниже. -/
theorem small_P_classification :
    ((Finset.range 32).filter (fun P => binPeriod P = b21 ∨ binPeriod P = b22)) =
      {3, 5} := by
  decide

/-! ### Арифметическое ядро классификации -/

/-- Для k ≥ 3 показательная функция перегоняет удвоение: 2k < 2^k. -/
theorem two_mul_lt_two_pow (k : ℕ) (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
  have hpow : (2 : ℕ) ^ (j + 3) = 2 ^ j * 8 := by rw [pow_add]; norm_num
  rw [hpow]
  nlinarith [hj, hpos]

/-- 2k = 2^k влечёт k ∈ {1,2}. -/
theorem two_mul_eq_two_pow_class (k : ℕ) (h : 2 * k = 2 ^ k) : k = 1 ∨ k = 2 := by
  by_cases hk : k ≤ 2
  · interval_cases k
    · norm_num at h
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exfalso
    have hk3 : 3 ≤ k := by omega
    have hlt := two_mul_lt_two_pow k hk3
    omega

/-- Ядро классификации M16/S56: P = 2^k + 1 и условие полного reptend
2k = 2^k (период = 0^k 1^k длины 2k, а B(2,k) имеет длину 2^k) дают P ∈ {3,5}.
Итог: 1/3 = B(2,1) = 01, 1/5 = B(2,2) = 0011, и (при цепочке условий отчёта
M16: P−1 = 2^k ⟹ период совпадает с B(2,k) ⟹ P ∈ {3,5}) других P нет. -/
theorem debruijn_ferma_classification (k P : ℕ) (hP : P = 2 ^ k + 1)
    (hk : 2 * k = 2 ^ k) : P = 3 ∨ P = 5 := by
  rcases two_mul_eq_two_pow_class k hk with rfl | rfl
  · left; norm_num at hP ⊢; omega
  · right; norm_num at hP ⊢; omega

/-! ## §4. Замечание: связь с Welch/DDC и нашими парами (без деклараций)

1. Welch W1: остатки r_n = b^n mod P при любой первообразной базе b образуют
   Costas-массив порядка P−1 (классика Golomb–Welch; замечание в
   gz1_costas_proof.tex, 840 баз — 0 нарушений). Витрины этого файла:
   welchW1_5 при P = 5 и welchW2_7 / lempel7 при P = 7.

2. Теорема GZ1 (T23, наш результат): ЦИФРЫ unfolded-периода 1/P дают Costas
   при b ≥ 2P и кратность вектора сдвига ≤ 2 при P < b < 2P; порог резкий
   (4173 + 1256 баз, структура 233 коллизий u₀ = ±1, u₁ = b·u₀). В этом файле
   формализовано определение, но сама GZ1 (остатки/цифры длинного деления)
   не доказывается — это отдельная цель L2/L3 (нужна машинерия ord/цифр).

3. DDC/RDS (T38/M23): для S = {(i, b^i mod P)} эквивалентны full reptend,
   разностное свойство λ = 1, DDC (Blackburn–Etzion–Martin–Paterson 2010) =
   Welch W1/Костас и плоскость 2D-DFT (4181 пара, 0 расхождений). Это мост
   «Costas ↔ делимость P−1», родственный определениям §1.

4. Наши стыковочные пары (weld, LEANIFY §82/§84/§85: pairs_criterion,
   pairs_16form, pairs_shifts) — независимая конечная комбинаторика пар
   (P, Q = 2P−1) той же природы (перестановки/разности/сдвиги); пересечений
   с витринами §2–§3 нет, но обе линии — «малая комбинаторика периода».
-/

end Costas
