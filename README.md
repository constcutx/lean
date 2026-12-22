# Lean 4 formalization: reptend primes, cyclic numbers, and the digit structure of `1/p`

A research-grade, machine-checked **Lean 4 library** on decimal periods of `1/p`, cyclic numbers
`C = (b^T − 1)/p`, sums over residue systems, digit Fourier analysis, class-number pipelines,
Ramanujan graphs, Ramanujan–Nagell arithmetic, Dedekind sums, and adjacent topics — together
with the Python protocols used for the numerical certificates quoted in the accompanying paper.

**Part of the artefact for the paper** *“Ramanujan sums, cyclic numbers, and the digit structure
of `1/p`: a machine-checked account”* (K. Kutsenko, 2026, in preparation).

| | |
|---|---|
| **License** | **Apache-2.0** (`LICENSE`, раздел 11) |
| **Toolchain** | Lean `leanprover/lean4:v4.34.0-rc2` (pinned in `lean-toolchain`) |
| **mathlib4** | commit `5aedf732b6987e8c26ab3c9ebc855314f82b045f` (pinned; not bundled, Apache-2.0) |
| **Counts** | snapshot 2026-09-14 — see §1 (the tree is alive; re-verify at the freeze) |

**No priority claims.** Where a statement is classical, we say so; the contribution of this
library is formalization, extension and certification of the listed statements. The word
“first” is deliberately not used.

---

## 1. Counts at the snapshot (2026-12-21, re-sync)

Declarations are counted by a comment-stripped scanner that accounts for the prefixes
`private`/`protected`/`noncomputable`/`unsafe` (`../research/wave_stats_count.py` → `wave_stats.json`).
“§1” is the canonical registry of **significant files** (`LEAN_STATUS.md` §1, entries with
`rc = 0`); the rest of the tree consists of probes, scratch files, and past-wave files awaiting
reconciliation.

| metric | whole tree (all `*.lean`) | canonical registry §1 |
|---|---:|---:|
| files | **493** | **291** |
| lines | **222,924** | **184,816** |
| declarations, total | **16,435** | **13,993** |
| — `theorem` / `lemma` | 7,921 / 5,507 | 7,012 / 4,674 |
| — `def` / `abbrev` / `instance` / `structure` | 1,520 / 204 / 203 / 2 | 1,293 / 168 / 180 / 2 |
| — `example` | 1,078 | 664 |
| `sorry` / `admit` / `axiom` | 5 / 0 / 0 (service probes only) | **0 / 0 / 0** |
| kernel certificates | 44 `probe_ax_*` files, 1609 `#print axioms` | — |

*Re-sync 2026-12-21 (from `../docs/CONSOL_REPORT_10.md` + `nosorry_audit_wave12.md`): the tree
grew to 493 `.lean` (222 924 lines, 16 435 declarations); §1 registry 291 files (184 816 lines,
13 993 declarations). `sorry` in the whole tree = 5, all in service probes (`lps_probe.lean` 1,
`tmp_lps5_dbg.lean` 2, `tmp_bang12_probe*.lean` 2), none in §1. `native_decide`: 14 legacy files
outside §1 (not kernel-checked; project policy bans it in new code). Audits
`nosorry_audit_wave9..12` — clean. Numbers are snapshot-dependent; re-verify at the freeze.*

Notes:

* Numbers are from the consolidated full scan (2026-09-14, ~15:54; `../docs/CONSOL_REPORT_5.md`,
  task LEANSTATUS-5 = 239 → 244 registry files), as materialised in `wave_stats.json`:
  whole tree 361 files / 184,620 lines / 13,825 declarations; §1 registry 244 files /
  155,586 lines / 11,889 declarations. The **tree is a living research tree**: a read-only
  recount on the same day (~16:05) already showed 367 files / 190,842 lines / 14,269
  declarations; the late files (`mersenne61`, `cq_limit`, `k2p_th3_close`, `realq_l3`,
  `b24_bridges`, `berndt_pilot6/7`, `cyclo_bridge`, `k3p_power`, `zsigmondy_bang4/5` …)
  await the next consolidation (LEANSTATUS-6, `../docs/ROADMAP_NEXT.md` §1 A6).
* Recount from the project root: `python3 ath/research/wave_stats_count.py`
  (prints the tables, rewrites `wave_stats.json`). Re-verify counts at the freeze commit.
* The single `sorry` of the whole tree is in the service probe `lps_probe.lean`
  (an open PGL(2,𝔽₁₃) goal), outside the registry; the registry itself is `sorry`-free.

## 2. Layout of the artefact

The public snapshot is assembled from four trees (they sit side by side in the packaged
artefact; this README lives in the Lean library):

| path | what it is |
|---|---|
| `lean/` — **this directory** | the Lean 4 library: flat source tree (`*.lean`), build/audit tooling (`*.py`), per-file registry and reports (`*.md`), machine-readable statuses (`*.json`), `lean-toolchain`, `lakefile.lean`, `lake-manifest.json` |
| `lean/mathlib_pr/` | standalone, PR-oriented files (Gauss-sum CRT multiplicativity, Dedekind reciprocity, BKH, Midy telescope, cyclic-shift rotations) with their own index `README.md` and submission runbooks |
| `research/` | Python verification scripts for the paper (exact integer arithmetic) with result logs and reports |
| `docs/` | selected project reports used by the paper (registries, novelty checks, wave consolidations) |
| `paper/` | LaTeX sources (`main.tex`, `sections/`) and the compiled paper PDF |
| `README.md`, `LICENSE`, `CITATION.cff` | this file, the Apache-2.0 license, citation stub |

Packaging notes (snapshot 2026-09-14 ~07:57, see `../docs/RAM_FINAL_B_FILELIST.txt`):
`lean/` 413 files ≈ 10.94 MiB; `research/` + `docs/` 52 files ≈ 0.92 MiB; `paper/` 10 files
≈ 0.84 MiB; total ≈ 475 files / 12.70 MiB. The build cache (`.lake/`, ≈ 14 GiB) and compiled
`*.olean` files (≈ 400 MiB) are **not** redistributed; they are regenerated from the pinned
toolchain (Section 3).

## 3. Toolchain, build, and importing

### 3.1 Pins

* **Lean:** `leanprover/lean4:v4.34.0-rc2` (pinned by `lean-toolchain`);
* **mathlib4:** commit `5aedf732b6987e8c26ab3c9ebc855314f82b045f` (`lakefile.lean`,
  `lake-manifest.json`). mathlib is Apache-2.0 and is **not** bundled — it is fetched by Lake
  from the pinned revision.

### 3.2 Bootstrap

```bash
# elan + the pinned toolchain (once)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
cd lean
lake update            # only if the manifest needs restoring
lake exe cache get     # prebuilt mathlib cache for the pinned commit
```

A mathlib build needs roughly 20 GiB of free disk; with `lake exe cache get` the build is
minutes, not hours.

### 3.3 Single-file check: `m2_compile.py`

The project entry point for checking one file:

```bash
python3 m2_compile.py ramanujan_sums.lean             # check-only, writes no .olean
python3 m2_compile.py ramanujan_sums.lean --olean     # write .olean (needed by importers)
python3 m2_compile.py x_alt_convolve.lean --timeout 900
```

Exit codes: `0` ok, `1` Lean error, `2` timeout, `3` infrastructure error.

Honest infrastructure remarks:

* on the development machine the `~/.elan/bin/{lean,lake}` shims **hang**, so `m2_compile.py`
  calls the toolchain binaries directly and auto-detects the toolchain directory
  (two known directory names under `~/.elan/toolchains`);
* `m2_compile.py` is tuned for that machine (it sets `LEAN_TEST` to this directory and exports
  `LEAN_BIN`/`LAKE_BIN`). On other machines, adjust the paths at the top of the file — or use the
  underlying `compile_one.py`, which reads `LEAN_BIN`, `LAKE_BIN`, `LEAN_TEST` from the
  environment.

### 3.4 Imports and `LEAN_PATH`

`import` in Lean 4 resolves modules **through `LEAN_PATH` only**: a compiled `.olean` lying next
to its source is invisible to `lake env lean` unless its directory is on `LEAN_PATH`. The
wrapper handles this: it obtains the Lake environment (`lake env`), **prepends the library
directory to `LEAN_PATH`**, and then checks the file. Write `.olean` artifacts for importers
with `--olean`; sibling imports in this library then resolve locally.

### 3.5 Cascade builds

A full dependency-ordered cascade over the tree is available as
`compile_all_postmerge.py` (exact sibling imports, leaves first; report →
`../docs/COMPILE_POSTMERGE.md`). The script contains machine-specific paths — adjust for your
setup. Historical full runs: **83/83 files rc = 0** (2026-09-08), **119/119** (2026-09-09,
PARAM pipeline), plus consolidation spot-checks (6/6 on 2026-09-14 morning; 10/10 for the
LEANSTATUS-3 wave; 5/5 for each of LEANSTATUS-4/5).

## 4. What is inside: a tour of the clusters

Indicative grouping — not exhaustive; the canonical per-file list is `LEAN_STATUS.md` §1.
Numbers in brackets are file counts of the group at the snapshot.

### K-pipelines (class numbers of imaginary quadratic fields)

The “main lines” of the library, each a ground → QR → KD → basis → power → identity → final
cascade proving a class-number formula unconditionally:

* **h(−p)** — `param_*.lean` [9]: 🏆 `ParamFullClose.main_theorem` —
  `classNumber K_p = h₋(p)` for **all** `p ≡ 3 (mod 4)`, `p ≥ 7`, plus units, torsion = 2,
  regulator = 1, discr = −p;
* **h(−2p)** — `k2p_*.lean` [8]: 🏆 `K2pFinal.main_theorem_K2p` — `h(−2p) = h(−8p)`;
  showcases h(−24) = 2, h(−56) = 4, h(−152) = 6;
* **h(−5p)** — `k5p_*.lean` [7]: 🏆 `K5pFinal.main_theorem_K5p` — `h(−5p) = −S5/(5p)`
  for all `p ≡ 3 (mod 4)` (including p = 3); showcases h(−15) = 2, h(−35) = 2, h(−95) = 8;
* **h(−6p) = h(−24p)** — `k6p_*.lean` [7]: 🏆 `K6pFinal.main_theorem_K6p` —
  `h(−6p) = h(−24p) = classNumber ℚ(√−6p)` for all `p ≡ 3 (mod 4)`, `p ≠ 3`;
  showcases h(−168) = 4, h(−264) = 8, h(−456) = 8 (kernel-checked);
* **h(−3p)** — `k3p_ground.lean` (successors under construction): the
  `h(−3p) = h(−12p)` pipeline is **being built** — grounding and the first bricks
  (`k3p_qr`, `k3p_kd`) have landed on disk but are not yet consolidated.

### DFT-3 and the digit-Fourier machinery

* Convolution bricks `conv_batch0/1`, `conv_s3(+_real)`, `conv_s4`, `conv_witness`;
  DFT-1 (`dft1_sum`), DFT-2 (`dft_symmetry`), the half-period bridge
  (`x_alt_hminus`, `x_alt_convolve` — `xac_main`), and the “cherry” assembly
  (`x_alt_class_number`, witnesses `xcn_X7`, `xcn_X19`);
* numerator extension `x_alt_numerator`, `x_alt_master(+_all/_cn)` — `xam_master`:
  `X(n/P) = −(n/p)·(b+1)·h₋(p)`;
* general Fourier order `k` and the law (★): `x_alt_half(+_n)`, `x_alt_k3`, `x_alt_k4`,
  `x_alt_kn`, `x_alt_kn_final`, `x_alt_kn_n` (`xkn_n_main`, `xkn_n_exists` — unconditioned,
  with numerators and witnesses k = 1..5);
* Midy tools: `midy_telescope`, `midy_general`, `midy3`, `midy_zmod`;
* digit-invariant layer: `x_invariants`, `rank_complement`, `px6_lean`, `px_motions`,
  `unfolded_reverse`, `first_full_digit`, `free_digits`, `half_period`, `sym13`,
  `digits_rests`, `diagonals`, `binary_basic`, `sumpsi_x` (new, ΣψX telescoping identity).

### Orbits and digit symmetries

`orbit_symmetry` (theorems G/H), `orbit_classes`, `orbit_legendre`, `orbit_canonical`
(theorem C complete: `canon(n) = canon(n′) ⟺ n′ ∈ orbit(n)`), `orbit_min_nqr` (theorem 4:
`n₂` = minimal quadratic non-residue), `orbit_cyclic_numbers`, `orbit_sums`, `k_delta_rule`,
`k_orbits` (K-orbits `O_j = g^j·⟨b⟩`), `sum_digits_orbits`, `px_motions`
(`Δ_{i+m} = −Δ_i`).

### Analytic layer: Dirichlet’s formula (W-E5) and the character world

`analytic_ground/L/primitive/special/special7/43_67/merge/factor/coeff/coeff23/ed11/ed23/ed7_11_19`,
`lfunction_bridge` (🏆 `glueGoal_chi_p_closed` — the bridge is closed unconditionally for all
`p ≡ 3 (mod 4)`), `dirichlet_formula`, `dirichlet_l1_final`, `dirichlet_vis11`,
`ed_final_bridge`, `qr_bridge`, `coeff_identity7_final`, `coeff_identity_final`,
`coeff_identity19_final`, `coeff_identity23_final` (four unconditional ζ_K = ζ·L(χ) pipelines);
Gauss sums and their sign: `gauss_sums_probe`, `gauss_sign_steps/cyclotomic/real/theta2/theta3/theta4`
(🏆 machine-checked sign), `h2a_series`, `h2b_psi`, `h2d_limit`, `h2e_assembly`, `h2e_final`,
`hurwitz_s1`, `hl1_convergence`, `fourier_series`, `fourier_bridge`, `glue_l1_assembly`,
`glue_m`, `realq_l`.

### Dedekind sums, BHK, Girstmair, and the octal line

* `dedekind_start` — Dedekind reciprocity (a mathlib gap filled);
* `bkh_formula` — 🏆 the Barkan–Hickerson–Knuth formula (full proof, strong induction);
* `giri_division`, `maillet_small`, `alt2015_conditional` — Girstmair/Sylvester/Maye layer,
  quantitatively about digit sums via class numbers;
* Girstmair block: `giri_mean`, `giri_survey`, `giri_survey2/3`, `giri_coord`, `giri_freq`,
  `giri_linked`;
* octal line: `giri_octal`, `octal_spike`, `octal_close`, `octal_quarter`, `octal_quarter2`,
  `octal_adv2`, `octal_ultimate`, `octal_gamma_bridge` (γ-identities with `h(−p)`, `h(−8p)`);
* `quad_generic` — generic bricks of imaginary quadratic fields used by all pipelines.

### The Berndt series (interval sums)

`berndt_pilot` … `berndt_pilot4` [4]: the formalization bricks for Berndt’s *Classical theorems
on quadratic residues* (1976), ch. 7–8 — interval sums `γ_{b,k}` over `k/8` and `h/10`:

* named hypothesis inputs `BerndtTh71_b8` (Th 7.1) and `BerndtTh81_b10` (Th 8.1) — the theorems
  themselves are inputs, honestly flagged;
* unconditional δ-vector computations in all branches, minimality of the input (only γ₁, γ₃ need
  it), consequences (`th3_consequences`, `sum7_of_b8`), reduction B4;
* class-number bridges `B_{χψ₈} = −h(−2p)` and `B_{χψ₅} = −h(−5p)` via the closed K2p/K5p
  pipelines;
* witnesses p = 7, 11, 19, 23, 31, 67.

### The Zsigmondy / Bang series

* `zsigmondy_lean` — primitive-divisor criterion + Sophie Germain pairs;
* `zsigmondy_full` — the base-10 branch: `orderOf_eq_T_of_dvd_cyclotomic10`
  (`q | Φ_T(10) ∧ q ∤ T ⟹ ord_q(10) = T`), BV witnesses for all composite `T ≤ 100`
  (including the seven previously unreachable `T = {38,39,48,62,76,82,93}`; q up to 60 digits),
  `prime_of_pocklington_cert`;
* `zsigmondy_ab_pilot` — general (a,b) case n = 2 **completely**:
  `zsigmondy_n2_iff` (a primitive prime divisor of `a²−b²` exists ⟺ `a+b` is not a power of two);
* `zsigmondy_bang_pilot`, `zsigmondy_bang2` — Bang’s theorem (b = 1): primitive-divisor API,
  bridge to `orderOf`, full cases n = 2, 3, 4, the exception `(a,n) = (2,6)`, and in component 2
  infinite families **n = 2^k (k ≥ 2)** and **n = p (prime ≠ 2)**, for all `a ≥ 2`;
  the full theorem remains an honest remainder (`BangStatement`);
* mathlib-PR candidate (PR5), coordinated with draft PR #28895.

### Ramanujan–Nagell

`rnagell_lean` (even-case classification, `rn_even_classification`,
`rn_ideal_reduction_proved`, `rn_lucas_solve_odd_large_mod8`), `rn_gap_step`, `rn_gap_step2`
(2-adic and Mersenne bricks; `rn_gap_mersenne`, `rn_gap_root_91`, `rn_gap_root_8283`,
`rn_gap_no_slack`). The companion numerical layer (`../research/rn_gap2_report.md`) proves the
exact 2-adic isometry `e_k = 13 + v₂(U − κ)` over ≈ 4 million checks; the Lean side currently
contains the input bricks.

### Ramanujan sums, spectra, windows

`ramanujan_sums` (c₉ showcase), `ramanujan_sums2` (general `c_q(n)`: Kluyver, von Sterneck,
δ-identity), `ramanujan_dft` (DFT duality), `ramanujan_misc` (691/B₁₂, 9801);
`gauss_period_13` (η₁(13)), `dlog_table` (discrete log);
spectral/window line: `paley` (RDS), `cayley_spectrum` (abelian Cayley graph spectrum = DFT),
`rds_ramanujan` (spectral part of the RDS → Ramanujan proposition), `lps_pilot` (LPS graphs),
`costas` (Costas arrays / de Bruijn), `macmillan_minmax`, `legendre_window`, `mseq_window`,
`flat_perm`, `flat_windows_*`, `wn_ensemble`, `wn_f4_structure`, `variance_*`
(digit variance, Th.1 unconditional for q = 2), `lc_*` (linear complexity of the base-2 digit
stream, δ-quantization).

### Classical showcases (as machine-checked statements)

`fermat_mersenne` (F₅ composite, Pépin), `weiferich_*` / `wieferich_*` (Wieferich pairs bases
2 and 10), `repunit_prime` / `pseudoprime_repunit` (R₁₉, R₂₃ primes; `n | R_k ⟺ ord_{9n}(10) | k`),
`carmichael_periods` (561/1729/2821), `kaprekar_lean` + `kaprekar_wieferich_bridge`,
`pell_witnesses`, `nth_minimal_bases`, `cf_vitrs` (convergents of log₂(3/2)), `misc_verify`
(SI and GPS constants), `nine_sym_class` (V13 classification), `nest` / `companion_nest`,
`folding_61`, `padic_recip` (−1/p = Σ C·b^{Tn} in ℚ₁₀).

### Adjacent formalization threads

* **Legendre transform / convex conjugate** [7]: `legendre_transform`, `legendre_extra`,
  `legendre_quadratic`, `legendre_moreau`, `legendre_fenchel`, `legendre_window`,
  `legendre_quad_involution` — an object that does not exist in the pinned mathlib snapshot;
* **wavelets** [6]: `wavelet_transform`, `wavelet_cwt(+_phi/_psi)`, `wavelet_haar_invert`
  (exact pyramid inversion), `wavelet_2d` (2D separable Haar, Parseval).

### mathlib PR staging

`mathlib_pr/` holds standalone PR candidates with a detailed index (`mathlib_pr/README.md`):
PR1 `gaussSum_crt`, PR2 `dedekind_reciprocity`, PR3 `bkh_formula`, PR4 `rotate_shift`,
PR5 Zsigmondy/Bang, PR6 `midy_telescope`, PR7 Ramanujan sums `c_q`. All are locally `rc = 0`,
`#lint`-clean where run; none has been submitted upstream yet.

## 5. Verification and audits

```bash
cd lean
python3 sorry_audit.py        # stub scan (sorry/admit/axiom), writes sorry_audit.json
python3 lean_stats.py         # declaration statistics, writes wave6_stats.json
python3 m2_compile.py probe_ax_wave60.lean      # axiom certificate for a theorem wave
# expected: "... depends on axioms: [propext, Classical.choice, Quot.sound]"
python3 lean_catalog.py       # declaration catalogue (lean_declarations_full.md)
```

Honest status at the snapshot (re-run at the freeze — the tree is a living research tree):

* the §1 registry is **`sorry` = 0, `admit` = 0, custom `axiom` = 0** (comment-stripped scan);
  the only `sorry` of the whole tree is the auxiliary probe `lps_probe.lean`;
* **kernel certificates:** 22 dedicated `probe_ax_*` files, 606 `#print axioms` assertions;
  dependencies of the named core theorems are confined to `[propext, Classical.choice, Quot.sound]`,
  with several results “cleaner than the standard” — seven depend only on `[propext]`
  (e.g. `F_5_not_prime`, `ljunggren_239_13`), two on `[propext, Quot.sound]` (`ww_1093`, `ww_3511`),
  and `Costas.period3_eq_B21` / `period5_eq_B22` on **no axioms at all**;
* **`native_decide`** occurs in 23 files of the older waves (numerical witness instances,
  `Lean.ofReduceBool`; those declarations are not purely kernel-checked). Project policy since
  2026-09-13 bans it in new code; re-proving those instances is on the roadmap. The named core
  theorems quoted in the paper are certified by `#print axioms` as above;
* **compile coverage:** the last full-tree cascade was 83/83 (08.09) and a 119-file registry run
  (09.09); later waves are covered by consolidation spot-checks (6/6 on 14.09 morning,
  10/10 for the LEANSTATUS-3 wave, 5/5 for each of LEANSTATUS-4 and LEANSTATUS-5;
  `../docs/CONSOL_REPORT_5.md`). A quiet full re-run is recommended at the freeze;
* file/declaration counts depend on the snapshot and on the counting method — both are reported
  as measured; this is a research tree, not a curated release.

## 6. Fifteen machine-checked highlights

A curated selection across the library’s themes (not a ranking; the full catalogue of **31**
showcases with sources is in `../docs/FORMALIZATION_REPORT.md` §4).

1. **Class number = Dirichlet class number, unconditionally.**
   `ParamFullClose.main_theorem`: `classNumber (K_p) = h₋(p)` for **all** primes
   `p ≡ 3 (mod 4)`, `p ≥ 7` — together with `𝓞 = ℤ[ω]`, regulator 1, torsion 2, discr −p.
2. **DFT-3: the digit Fourier theorem.** `xam_master` (`x_alt_master.lean`):
   for full-reptend `p ≡ 3 (mod 4)` the alternating digit sum of `n/p` is
   `X(n/p) = −(n/p)·(b+1)·h₋(p)`; the general-order law (★) with numerators is
   `XAltKnN.xkn_n_exists`.
3. **Four unconditional zeta factorizations.** `coeffIdentityK7_proved` (and
   `coeffIdentityK11_proved`, `coeffIdentityK19_proved`, `coeffIdentityK23_proved`):
   `ζ_K = ζ·L(χ_K)` for K = ℚ(√−7), ℚ(√−11), ℚ(√−19), ℚ(√−23); consequently
   `L(1,χ₇) = π/√7`, `L(1,χ₁₁) = π/√11`, `L(1,χ₁₉) = π/√19`, `L(1,χ₂₃) = 3π/√23`.
4. **Dirichlet’s class-number formula, closed for all p ≡ 3 (mod 4).**
   `LFunctionBridge.glueGoal_chi_p_closed` + `DirichletL1Final.dirichlet_l1_formula`:
   `Σ χ_p(n)/n = −πS/(p√p) = π·h₋/√p` (Abel-summation ε/3 assembly).
5. **The sign of the Gauss sum, machine-checked.** `GaussSignTheta4.signGoalG_oneModFour`
   and `signGoalG_threeModFour`: `G = √p` for `p ≡ 1 (mod 4)`, `G = i√p` for `p ≡ 3 (mod 4)`,
   via the Jacobi theta functional equation.
6. **The Barkan–Hickerson–Knuth formula.** `BKH.BHKClaim_all`:
   `12·s(a,b) = T(a,b) + (a+a*)/b − 3` for all `0 < a < b`, `gcd(a,b) = 1` — full proof.
7. **Dedekind reciprocity** (a mathlib gap filled).
   `DedekindStart.dedekindSum_reciprocity`:
   `s(m,n) + s(n,m) = −1/4 + (m²+n²+1)/(12mn)`.
8. **Ramanujan’s sum c₉ and the digits of 142857.** `RamanujanSums.c9_eq_zero_iff`:
   `c₉(n) = 6·[9|n] − 3·[3|n]`; its zero set is exactly `(ℤ/9)^×` — the digits of `1/7`.
9. **The 142857 folklore (and a musical comma).** `RotaMusic.rot_six_142857` +
   `Kaprekar.witness_kaprekar_142857`: ×2…×6 are the cyclic shifts, ×7 = 999999,
   `142857² = 20408‖122449`; the same file pins the Pythagorean comma
   `3¹²/2¹⁹ = 531441/524288 ∈ (1,2)`.
10. **A Gauss period.** `GaussPeriod13.eta1_eq`: `η₁(13) = (−1+√13)/2`.
11. **K-pipelines in action.** `K2pFinal.main_theorem_K2p`, `K5pFinal.main_theorem_K5p`,
    `K6pFinal.main_theorem_K6p`: `h(−2p) = h(−8p)`, `h(−5p) = −S5/(5p)`,
    `h(−6p) = h(−24p) = classNumber ℚ(√−6p)`; showcases h(−15) = 2, h(−35) = 2, h(−95) = 8,
    h(−168) = 4, h(−264) = 8, h(−456) = 8.
12. **Ramanujan–Nagell, attacked.** `rn_even_classification`, `rn_ideal_reduction_proved`,
    `rn_gap_mersenne`, `rn_gap_no_slack`: the even case and the k ≢ 5 (mod 8) classes are closed;
    the RN-GAP-2 paper layer (not yet in Lean) pins the 2-adic mechanism exactly.
13. **Classical certificates.** `FermatMersenne.F_5_not_prime` (F₅ = 641·6700417),
    `F_4_pepin`, `WeiferichWitnesses.ww_1093` / `ww_3511`
    (2¹⁰⁹² ≡ 1 mod 1093², 2³⁵¹⁰ ≡ 1 mod 3511²) — Wieferich pairs base 2; base-10 witnesses
    487 and 56598313 in `weiferich_more`.
14. **V13: a nine-symmetry classification.** `NineSymClass.nine_sym_classification`:
    for divisors D | 999999 all digit orbits are 9-symmetric ⟺ D | 1001
    (64 divisors: 8 good / 56 bad with explicit witnesses).
15. **Ramanujan spectra of difference sets.** `RdsRamanujan.adjOp2_char2` +
    `Paley.paley_rds_*`: the adjacency operator of the symmetrized RDS Cayley graph is diagonal
    in the character basis with explicit eigenvalues `λ_χ = Ŝ + conj Ŝ − Σ_ov χ`; the Paley
    family (p = 7/11/19/23) is certified as an RDS, and the numerical protocol
    (`../research/t4_rds_scan.py`) checks the Ramanujan bound for P < 2000.

## 7. Mapping to the paper

| paper item | library files |
|---|---|
| §2, Ramanujan sums `c_q`, `c₉`/142857, DFT duality | `ramanujan_sums.lean`, `ramanujan_sums2.lean`, `ramanujan_dft.lean`, `ramanujan_misc.lean` |
| §3, half-period bridge + extensions | `x_alt_*.lean` (21 files), `midy_telescope.lean`, `midy_general.lean`; witnesses `witness_*.lean` |
| §4, Ramanujan–Nagell | `rnagell_lean.lean`, `rn_gap_step.lean`, `rn_gap_step2.lean`; `../research/rn_*.md` |
| §5, Ramanujan graphs / RDS | `rds_ramanujan.lean`, `paley.lean`, `cayley_spectrum.lean`, `lps_pilot.lean` |
| §6, Dedekind sums / BHK tools | `dedekind_start.lean`, `bkh_formula.lean`, `giri_*.lean` |
| analytic appendix (Dirichlet/W-E5, Gauss sign) | `analytic_*.lean`, `lfunction_bridge.lean`, `gauss_sign_*.lean`, `dirichlet_*.lean` |
| numerical protocols | `../research/`, `../docs/` (see §8) |

## 8. Reproducing the numerical protocols

The protocols are deterministic Python scripts (Python 3 standard library; one script needs
`gmpy2`), using exact integer arithmetic; each prints its environment and writes a log.
Examples (from the project root):

```bash
python3 ath/research/ramanujan_sums.py            # c_q identities — 34/34 checks PASS
python3 ath/research/rn_dft_bridge.py             # bridge certificates: X = −(b+1)h(−p)
                                                  # for all k=1 primes p < 30000 (614, 0 mismatches);
                                                  # general DFT-3 on 147 pairs, 0 mismatches
python3 ath/research/rn_deep_verify.py            # R–N class k = 8j+5 up to k ≤ 16,000,005:
                                                  # ~2·10^6 checks per class, v2-invariants 0 violations
python3 ath/research/ramanujan_graphs.py          # Paley/LPS/RDS spectra (Ramanujan bounds)
python3 ath/research/t4_rds_scan.py               # RDS→Ramanujan scans: P < 2000 base 10; all bases P ≤ 300
python3 ath/research/ramanujan_tau_vs_gauss.py    # negative-result protocol — 35/35 checks
```

Result logs shipped alongside (`*_results.txt`, `*_run.txt`) are the ones quoted in the paper;
scripts and reports live in `../research/`.

## 9. Reports, registries, and further reading

**Registries** (start here for a per-file tour):

* `LEAN_STATUS.md` — per-file registry; §1 = 244 significant files `rc = 0`;
* `../docs/theorems.md` (§XI) — “theorem ↔ Lean file” reconciliation;
* `../docs/FINAL_THEOREMS_M3G.md`, `TASK_POOL.md` — consolidated theorem registries and the
  task pool;
* `../docs/FORMALIZATION_REPORT.md` — publication-level report (methodology, showcases,
  honest notes);
* `../docs/WAVE_STATS_REPORT.md`, `../docs/CONSOL_REPORT_5.md`, `../docs/CONSOL_REPORT_4.md`,
  `../docs/CONSOL_REPORT_3.md`, `../docs/CONSOL_REPORT_2.md`, `../docs/CONSOL_REPORT.md` —
  statistics and wave consolidations;
* `../docs/COMPILE_POSTMERGE.md`, `../docs/COMPILE_CHECK_MAIN_20260909.md` — compile runs;
* `../docs/GIRI_BLOCK_VERIFICATION.md`, `../docs/RESTORE_VERIFICATION_20260912.md`,
  `../docs/WAVES59_60_STATUS.md` — focused verifications;
* `../docs/LEANIFY_PLAN.md` — inventory of “numerical → Lean” items;
* `../docs/final/lean_report.md` — collected Lean report;
* `mathlib_pr/README.md` (+ `PR1_SUBMISSION.md`, `../docs/PR2_SUBMISSION.md`,
  `../docs/PR3_SUBMISSION.md`, `../docs/PR4_CANDIDATES.md`, `../docs/MATHLIB_PR_PLAN.md`) —
  mathlib PR pipeline;
* per-file notes: `x_alt_map.md` (DFT chain map), `conv_plan.md` (NL1–NL15 convolution plan),
  `IMPORT_B.md`, `IMPORT_OPT.md`, `LINTER_CLEAN.md`, `COMPILE_STATUS.md`,
  `FINAL_STATUS.md`;
* machine-readable: `wave_stats.json`, `wave6_stats.json`, `sorry_audit.json`,
  `compile_final.json`.

**Audit reports:** `../research/nosorry_audit_wave.md` (AUDIT-NOSORRY: 75 files, 0 violations),
`../research/AUDIT_SCRIPTS.md` (independent reproduction), `../research/rn_lean_audit.py`,
`../research/zsigmondy_pr_report.md` (Bang pilot + full-formalisation plan),
`../research/berndt_lean1_report.md` … `../research/berndt_lean4_report.md`,
`../research/k6p_final_report.md`,
`../research/realq_l_pilot.md`, `../research/rn_gap2_report.md`.

## 10. Provenance and method

The library was built in a semi-automated pipeline: subagent waves each write one `.lean` file
“turnkey” (namespace, docstrings, proofs) → `m2_compile.py` `rc = 0` → forbidden-token audit →
registers updated per wave; commits are made by the maintainer after verification. Details:
`../docs/FORMALIZATION_REPORT.md` §3. Registers are updated wave by wave; numbers in this
README are snapshot-dependent by construction — re-verify at the freeze.

## 11. License — Apache-2.0

The Lean 4 library, the scripts and the accompanying material are licensed under the
**Apache License, Version 2.0** — see [`LICENSE`](LICENSE). This is the same license as
mathlib4 (which is referenced by a pinned commit only, never bundled).

The texts of the papers are released under **CC BY 4.0** (chosen at arXiv submission).

## 12. Citation

```text
Kutsenko, K. (2026). Ramanujan sums, cyclic numbers, and the digit structure of 1/p:
a machine-checked account. Preprint. arXiv:⟨XXXX.XXXXX⟩.
Artifact: ⟨DOI 10.5281/zenodo.NNNNNNN⟩ (Zenodo), repository ⟨URL⟩.
```

---

*Finalised 2026-09-14 from the project registries (`LEAN_STATUS.md`, `FORMALIZATION_REPORT.md`,
`wave_stats.json`, `../docs/CONSOL_REPORT_5.md`) and the RAM-FINAL-B draft; counts re-synced
the same evening to the LEANSTATUS-5 snapshot (task README-SYNC). Counts are snapshot-dependent;
re-verify them at the release tag. Placeholders `⟨…⟩` mark the two author decisions (license,
bibliographic identifiers).*
