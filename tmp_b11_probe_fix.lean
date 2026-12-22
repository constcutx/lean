import berndt_pilot10
import k2p_th3_close2
import delta_adv3
import octal_adv2

/-! tmp_b11_probe_fix.lean — проба идиомы «факт об OctalClose.h1 в цели с K2pTh3.h1».

**Грабли (кирпич 11).** `K2pTh3.h1`/`K2pTh3.h2` (и `BerndtPilot2.h1/h2`) — это `abbrev`
поверх `OctalClose.h1`/`OctalUltimate.h2K2`. `rw [факт]` с фактом, записанным через
`OctalClose.h1 p`, в цели, где напечатано `K2pTh3.h1 p`, ПАДАЕТ:
«Did not find an occurrence of the pattern OctalClose.h1 p».

**Что работает** (все примеры ниже — только рабочие идиомы):
* термин-доказательство напрямую (defeq) — T1;
* `simp only [факт]` — T3 (simp разворачивает abbrev);
* `simpa using (факт : OctalClose.h1 p = c)` — T4.

**Что НЕ работает** (оставлено комментарием, чтобы не ломать rc):
* `rw [BerndtPilot10.h1_val_fortythree_cl]` — падает;
* `rw [BerndtPilot10.h2_val_fortythree]` — падает.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 120000

noncomputable section
open scoped BigOperators

namespace ProbeFix

open GiriFreq

section S43
local instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
local instance : Fact (43 % 4 = 3) := ⟨by norm_num⟩

-- T1: типы просто defeq (термин-доказательство)
example : (K2pTh3.h1 43 : ℚ) = 1 := BerndtPilot10.h1_val_fortythree_cl

-- T2 (ПАДАЕТ — оставлено комментарием):
-- example : (K2pTh3.h1 43 : ℚ) = 1 := by rw [BerndtPilot10.h1_val_fortythree_cl]

-- T3: simp only — abbrev разворачивается
example : (K2pTh3.h1 43 : ℚ) = 1 := by
  simp only [BerndtPilot10.h1_val_fortythree_cl]

-- T4: simpa using
example : (K2pTh3.h1 43 : ℚ) = 1 := by
  simpa using (BerndtPilot10.h1_val_fortythree_cl : OctalClose.h1 43 = 1)

-- T5: h2 — та же картина (BerndtPilot2.h2 / K2pTh3.h2 — общий abbrev OctalUltimate.h2K2)
example : BerndtPilot2.h2 43 = 10 := BerndtPilot10.h2_val_fortythree

example : (K2pTh3.h2 43 : ℚ) = 10 := BerndtPilot10.h2_val_fortythree

-- T6 (ПАДАЕТ — оставлено комментарием):
-- example : (K2pTh3.h2 43 : ℚ) = 10 := by rw [BerndtPilot10.h2_val_fortythree]

-- T7: рабочая идиома внутри выражения: simp only + norm_num
example : (K2pTh3.h1 43 : ℚ) + 5 = 6 := by
  simp only [BerndtPilot10.h1_val_fortythree_cl]
  norm_num

end S43

end ProbeFix
