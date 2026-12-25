# M6c — proving Matveev's Theorem 2.1 ([M] §§6–20): plan

Plan written 2026-11-26 from a reading of [M] §§6–20 (Izv. Math. 64:6, pp. 1230–1262). Goal:
replace the cited `matveev_thm21` (`Matveev/Cited/MatveevThm21.lean`) with a proof, so that only
results from *other* papers remain cited (📌). Theorem 2.2 is already proved from Theorem 2.1 and
the cited (21.5) (M6b2).

## 0. Shape of Matveev's proof

The proof is by induction on `n`, with two reductions followed by one long argument by
contradiction.

* **§6 Liouville.** For `Λ ∉ 2πiℤ`, Lemma 6.1 gives `|e^Λ − 1| ≥ 2^{1−D} e^{−nBAₙ}`. So we may
  assume `|Λ| < 0.001` (Lemma 6.2) and
  `B ≥ 0.99 (1/n) C(n) D² A₁⋯A_{n−1} C₀ W₀` (6.1), which implies (6.2)–(6.4). The case `n = 1`
  is Lemma 6.3.
* **§7 Reduction** (Lemma 7.1). Suppose there are `r < n` independent vectors `Z_i ∈ ℤⁿ` with
  `m₀ b = Σ m_i Z_i` and `∏‖Z_i‖_A ≤ ½ (4e²)^{n−r} A₁⋯Aₙ` (7.2)–(7.3). Then Theorem 2.1 for
  the `r` numbers `β_i = α^{Z_i}` (induction) gives the bound for `n`. Otherwise we are in the
  **irreducible case**.
* **§§8–20, the irreducible case.** Assume
  `ln|Λ| < −2^{n+1} ϑ (…) D C₀ W₀ Ω` (12.2) and derive a contradiction:
  1. Siegel's lemma builds the auxiliary functions
     `F_s(Y) = Σ_l P_s(Y₀, l) Y^l` (§§9, 13–15). These use generalized binomial polynomials
     `Δ(z, l, H)` (§8) and *fractional* multipowers `l ∈ L_s ⊂ (1/N)ℤⁿ` (§10, where
     `N = [M̄ₙ : Mₙ]`).
  2. For fixed `s`, the zeros are extrapolated in `n` steps `τ = 0, …, n` (§§16–17). Each step
     uses interpolation and the product formula.
  3. The argument is divided by 2 (§18), using Kummer theory with `p = 2` (Lemma 18.1). This is
     repeated `S` times.
  4. The zero estimate (§19, Prop. 19.2, from Wüstholz) is applied to `F_S`. It yields vectors
     `Z_i` with (7.3) (§20), contradicting irreducibility. Separately, `C₀ < e^{−3}n²c₁/3`
     ("small `Ω`") is the case where `F_S` is a polynomial in `Y₀` with too many zeros.

## 1. Sub-steps

Each sub-step ends with `lake build` green. `sorry`s are allowed only where listed (planned 🔶,
or cited 📌).

### M6c1 — the skeleton: Theorem 2.1 from the irreducible case ✅ (2026-11-26)

**Done.** `matveev_thm21` is proved in `Matveev/Thm21.lean`, and the cited
`Matveev/Cited/MatveevThm21.lean` is retired.

* **Remaining gaps.** The planned `sorry` `matveev_irreducible` (`Matveev/Thm21Irreducible.lean`,
  with the definition `Reducible` of (7.2)–(7.3)), and the new citation 📌 `matveev_prop51`
  ((5.2), `Matveev/Cited/MatveevProp51.lean`).
* **Differences from [M]:**
  * Lemma 6.1 is not used. Our `liouville_form` bounds `|Λ|` directly, so the reduction gives
    `C(n) C₀ W₀ D² Ω ≤ 2n B A_{j₀}` (`T21_ge`).
  * Lemma 4.4 becomes `cramer_coeffs` (`Matveev/CramerCoeffs.lean`). It uses column-sum norms,
    so there is no factorial loss.
  * The constants of Lemma 7.1 (`lemma71_numeric`) use the sharper ratio
    `C(k+1) ≥ 4e² (k+1)/k · C(k)` (`four_e_sq_mul_Cn_le`).
* **Not done yet** (left to the irreducible case): the reduction to primitive `b` and to
  `|Λ| < 0.001`.

The original plan for this step:

Uses only §§6–7, whose formulas are already transcribed.

* `liouville_exp` (Lemma 6.1, = [1] Lemma 13.1): `|e^Λ − 1| ≥ 2^{1−D} e^{−nBAₙ}`.
  * Proof: Liouville (`Matveev/Liouville.lean`) for `γ − 1` with `γ = ∏ α_j^{b_j} ≠ 1`, and
    `D h(γ) ≤ Σ|b_j| A_j ≤ nBAₙ`.
  * The easy proof gives `2^{−D}`. The audit (M6c0) decides whether the factor 2 matters; if it
    does, cite [1].
* Lemmas 6.2 and 6.3, and (6.1)–(6.4) (numerics). They use (5.1) and (5.2), which come from
  📌 Prop. 5.1 = [5] Thm 6.2. In our concrete form: for `ℤ`-independent logarithms,
  `A₁⋯A_ν ξ₀(ν) D ln(e^{4+ν} D) > 1` (and with `N` for (5.1)).
* Lemma 7.1 (prove).
  * Heights: `D h(α^Z) ≤ Σ|z_j| A_j` (Mathlib's `logHeight₁` of products and powers), and
    `|Z·ln α| ≤ ‖Z‖_A`.
  * The bounds on `B'` and `m₀`: Cramer and Hadamard as in Lemma 4.4. Reuse
    `abs_det_mul_prod_le` and `cramer_reduction` (`Matveev/Cramer.lean`), plus (5.2) and (6.4).
* 🔶 `irreducible_case` (planned `sorry`). Hypotheses: `n ≥ 2`, independent logarithms,
  primitive `b`, `bₙ ≠ 0`, `|Λ| < 0.001`, (6.1), and no `Z_i` with (7.2)–(7.3). Conclusion:
  (2.3).
* `matveev_thm21` is then proved by strong induction on `n`, and the cited file is retired (as
  was done for Theorem 2.2).

Outcome: the `sorry` moves into the irreducible case.

### M6c0 — transcription and numeric audit of §§8–20 ✅ (2026-11-26)

**Done.** The formulas of §§3, 8–18 and 20 are transcribed from the page images in
`pdf-transcriptions.md`. §§4–7, 19 and 21 were already there. The audit script is
`docs/blueprint/m6c0_audit.py`; it checks `2 ≤ n ≤ 600` and `κ = 1, 2` in floating point.

**Hold with margin:**

| Inequality | Smallest margin |
|---|---|
| (12.1a) | 11% |
| (12.2) ⇒ ¬(2.3) | 12% |
| (17.7) | 0.005 (exact: `0.525 < 0.53`) |
| (18.5) | 0.02 |
| (19.1), `ν < n` | `f ≥ 5.2` |
| (19.1), `ν = n` | log 0.62 |
| (15.7) | log 0.92 |
| (6.3) | 0.015, at `n = 6` |
| the bounds on `ε₀, ε₁, ε₂, ξ` | — |
| Lemma 15.2 | coefficient `< n` |

**Thin:**
* (12.1b): the relative margin tends to 0 like `0.1/n`; it is `1.6·10⁻⁴` at `n = 600`. It still
  holds, since `ε₀, ε₁` decay exponentially.
* `C(n)/C(n−1) > 4e(1 + 1/n)^{n+2}`: margin `0.003` at `n = 600`. Proved in Lean anyway
  (`four_e_sq_Cn_le`).

**Departures from [M] found by the audit:**
1. **(20.3):** `g(ν) ≤ ½(4e²)^{n−ν}` is false at `n = ν = 2`, so it does not hold "for
   `1 ≤ ν ≤ n`" as printed. But Prop. 19.2 only produces `1 ≤ ν < n`, and there the log margin
   is `≥ 3.06`. Use `ν < n` in Lean.
2. **The `Δ₂` estimate in §18:** it does **not** follow from (12.2) as printed (it fails for every
   `n`, by a factor of about `1 + 2ε₂`). It does follow from the negation of (2.3),
   `ln|Λ| ≤ −C(n) C₀ W₀ D² Ω`, with margin `0.52`. The Lean proof should assume this negation
   directly. That is what `matveev_irreducible`'s contradiction hypothesis is anyway.
3. **The size claims of §12:** `2ξ/ξ₀(n) > 1.3·10⁴` and `2ξ/(2(n+1)ξ₀(n−1)) > 2.8·10⁴` fail
   slightly at `n = 2`, `κ = 1` (by `e^{−0.03}`). [M] states them only "as `n` grows".
   **Checked in M6c2c:** they enter only as "large": `M₀` from below, and `NL/A_j` through the
   tiny term `1/(NL/A_j)` in the §15 estimate of `‖x‖ + ‖y‖`. Lean has `2ξ/ξ₀(n) ≥ 10⁴`
   (`eps1_le_1e4`) for every `n ≥ 2`; the `NL/A_j` bound needs (5.2) for `n − 1` logarithms and
   comes with §15 (M6c3).
4. **(5.2), the citation of M6c1:** confirmed on p. 1228 (`1 ≤ ν ≤ n`).

**Not covered by the audit** (they depend on the data, not just on `n`; they are checked when
formalized): Lemma 14.2, the `e^{ε₁G}` bounds in §12, and (15.4).

The text extraction garbles every formula of §§8–20.

* **M6c0a — transcription.** Read the page images (pp. 1233–1262) section by section and add
  the formulas to `pdf-transcriptions.md`. Reading the whole PDF costs a lot of context, so do
  it in pieces.
* **M6c0b — audit, in Python before any Lean.** Check every inequality that [M] says is
  "verified directly for small `n` and asymptotically for large `n`":
  * (6.3), (12.1), and the ratio `≤ 1` in Lemma 15.2;
  * (17.7) and (18.5);
  * the checks of (19.1) and (19.4) in §20;
  * `g(ϱ) ≤ ½ (4e²)^{n−ϱ}` (20.3);
  * `C(n)/C(n−1) > 4e(1 + 1/n)^{n+2}` (already proved: `four_e_sq_Cn_le`).

  Check `n ≤ 10⁴` plus the asymptotics, record the margins, and flag anything false or tight,
  as was done for (21.7) and `mid_numeric`. Lean needs proofs that are uniform in `n`.

### M6c2 — parameters and basic objects (§§8–12) 🔶

Split into three sub-steps:

* ✅ **M6c2a — §8** (2026-11-26):
  * `mBinom`, `genBinom` (`Δ(z, k)`, `Δ(z, l, H)`) in `Matveev/GenBinom.lean`.
  * Lemma 8.1 (`matveev_lemma81`, `Matveev/Cited/MatveevLemma81.lean`; (8.2) only): cited then, since
    2026-11-30 proved (`Matveev/LcmHasse.lean`, and the Rosser–Schoenfeld bound).
  * **Lemma 8.2** is proved: `sum_genBinom_hasse_le`, with the pairs `(m, τ)` merged into
    weights `(1 + |c|)^k`.
  * **Lemma 8.3** is proved: `lemma83_D_le` and `lemma83` in `Matveev/Lemma83.lean`, for every
    real `μ > 0`; [M] assumed `μ ≥ 1`.
  * (8.5) is `pow_div_factorial_le`. Its proof uses a tangent bound, Stirling for `M ≥ 3`, and
    numerics for `M ≤ 2`.
* ✅ **M6c2b — §10** (2026-11-26):
  * `fracMult` (`Matveev/FracMult.lean`) is `𝓜ₙ`: the multipowers `l` such that some `γ ∈ K`
    has `ln v(γ) = Σ l_j ln v(α_j)` for **every** absolute value `v`, and `Σ l_j ln α_j` is a
    logarithm of `σγ`. By Ostrowski this is [M]'s condition at every place.
  * `intLattice ≤ fracMult`, and `N = (intLattice ι).relIndex (fracMult σ α ℓ)`.
  * The citation of (5.2) is replaced by **(5.1)**, including `N < ∞` (`matveev_prop51_index`);
    (5.2) is now derived from it (`matveev_prop51`).
  * Blichfeldt, counting form (`blichfeldt_count`, `Matveev/Cited/Blichfeldt.lean`): first
    cited, **proved 2026-11-28** in `Matveev/BlichfeldtProof.lean` from Mathlib's `ZSpan`
    fundamental domain and `ZLattice.covolume_div_covolume_eq_relIndex`.
  * ✅ (cited, **proved 2026-11-30** in `Matveev/SectionVolume.lean`) [1] Lemma 5.1 (`matveev1_lemma51`): `Vol 𝒲₀ ≥ (½nη)^{−κ}Lⁿ/Ω`, with the hypothesis
    "real logarithms if `κ = 1`".
  * `exists_L0` gives (10.4) with `|L₀| = ⌈X⌉` instead of `[X] + 1`; both satisfy
    `X ≤ |L₀| ≤ X + 1`.
  * `Ls`, `vs_mem_Ls` and `two_smul_mem_Ls` give (10.5) and (9.2) (`Matveev/Multipowers.lean`).
* ✅ **M6c2c — §§11–12** (2026-11-26):
  * `Matveev/ParamNumerics.lean`: `η, ξ, ε₀, ε₁, ε₂` (`etaP`, `xiP`, `eps0`, `eps1`, `eps2`), as
    functions of `n, κ`. For **all** `n ≥ 2` (where [M] says "directly for small `n`,
    asymptotically for large `n`"):
    * **(12.1)** (`eq121a`, `eq121b`);
    * `ξ ≥ 10⁵`, `ε₀ ≤ 3·10⁻⁴`, `ε₁ ≤ 10⁻⁴`, `ε₂ ≤ 5·10⁻³`;
    * the decay `(n + 1)(n + 3)ε₀ ≤ 0.004`, `n(n + 1)(n + 3)ε₁ ≤ 0.012`. This decay is what
      makes (12.1b), with its thin margin, hold uniformly.
    * `C(n)κ(n + 2.1)e^{0.53} = 2^{n+2}(2n + 1 + 2κ)(n + 2)ξ` (`Cn_mul_eq`) and the `Δ₂` bound
      (`delta2_numeric`), which settles audit departure 2.

    The proofs use the `κ`-free part `ξ̃(n)` of `ξ`, which grows by `≥ 2e²` per step
    (`xiCore_succ`, from `(1 + 1/(n+1))^{n+2} ≥ e`).
  * `Matveev/Params.lean`: `MData` (`n, κ, D, N, B, Ω`) and `MData.Valid`. `Valid` assumes (5.1)
    and (6.3); the derivation of (6.3) from the Liouville reduction and (5.2) is left for M6c7.
    The parameters: `C₀(N), W₀(N), γ, ω, G, C₀ξω, c₁, S, M₀, T_s, M_s, M_{s,ν}, X_s, 𝒳_{s,ν}, L,
    L₀, H, R_{s,ν}`. Proved:
    * `G = C₀(1)W₀(1)ξDΩ` and `1 ≤ γ ≤ N`;
    * `ε₁ξω min{C₀, W₀} ≥ 1`, `W₀ > C₀/2`, `2c₁W₀ε₂ ≥ 1` and `c₁ ≤ C₀ξω`;
    * (11.1), **(11.2)** for every `s` (via `Σ_{t≤s}[m/2^t] ≤ 2m − 1`), **(11.5)**;
    * `0.5e^{−3}n²ξND ln(eD) ≤ 2^S < e^{−3}n²ξND ln(eD)`.
  * Left for the steps that use them (M6c3): the `e^{ε₁G}` bounds for `M₀ + n, L₀, L, L/A_j, G,
    X₀, 2^S`.

Original plan for M6c2:

* §8: generalized binomial polynomials `Δ(z, l, H) = Δ(z, H)^λ Δ(z, h)`, compared with
  `BinomialPoly.lean`.
  * Lemma 8.1: 📌 cite [13] for the denominator bound `d₀(m₀) ≤ exp(1.03883 H m₀)`. Our
    `BinomialDenom` and `BinomialLcm` give only `exp(O(k))`-type bounds, which are too weak.
  * Lemmas 8.2 and 8.3: prove. They are elementary; 8.3 uses Stirling, as in
    `Cor23Numerics.lean`.
* §10: the lattice of fractional multipowers, in a concrete model:
  `M̄ₙ = {l ∈ ℚⁿ : ∃ γ ∈ K, exp(Σ l_j ℓ_j) = σ γ}`, with `N = [M̄ₙ : ℤⁿ]` bounded by (5.1).
  * The set `L₀` needs a *counting* Blichfeldt theorem:
    `|W₀ ∩ (M̄ₙ + v₀)| ≥ Vol W₀ / covol` ([7] Ch. 3 Thm 1). Mathlib has only the two-point
    version (`MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd`), so prove the counting
    version (medium difficulty).
  * The volume bound for `W₀`: 📌 cite [1] Lemma 5.1 (Brunn–Minkowski).
* §§11–12: the parameters (`ϑ, μ, ε₀, ε₁, ε₂, C₀(N), W₀(N), S, G, M₀, T_s, X_s, L₀, L, H`) as
  Lean definitions, with their estimates. Uses the M6c0 audit.

### M6c3 — the initial auxiliary function (§§9, 13–15) ✅ for `s = 0` (2026-11-26)

**Result:** `Valid.initial_aux` (`Matveev/InitialAux.lean`). It gives a nonzero solution `p` of
(9.9) for `s = 0` with `‖p‖_𝒬 ≤ e^{nε₁G}`, from Lemmas 15.1 and 15.2. Its inputs are:
* the hypotheses of `MData.Valid` ((5.1), (6.2), (6.3));
* (5.3), `NL/A_j ≥ 600` and `A_j ≤ Ωξ₀(n−1)D ln(e^{n+3}D)` (both from (5.2));
* `K = ℚ(α)`, and `𝓛₀ ⊆ 𝒲` with `X ≤ |𝓛₀| ≤ X + 1` (from `exists_L0`).

Cited below it: Lemmas 8.1, 13.1 and 14.1. The cases `s > 0` (the values of the auxiliary
functions at `x ∈ 2^{s−S}ℤ`) come in M6c4–M6c5.

Split into three sub-steps (2026-11-26):

* ✅ **M6c3a — §§13–14** (2026-11-26). Done as planned below: `Matveev/WeightedLength.lean`
  (`wArch`, `wLen`, (13.3) `abv_dot_le_wArch` / `abv_dot_le_iSup`, Lemma 13.2 `wLen_mul_le`),
  📌 `matveev_lemma131` (`Matveev/Cited/MatveevSiegel.lean`), 📌 `masser_discr`
  (`Matveev/Cited/Masser.lean`), and Lemma 14.2 (`lemma142_numeric`, `lemma142`,
  `Matveev/Lemma142.lean`). The plan:
  * Weighted lengths `‖a‖_𝒬` over Mathlib's admissible absolute values
    (`Height.AdmissibleAbsValues`): weighted Euclidean at the archimedean places, max at the
    finite ones. In [M]'s use (15.1) the weights are trivial at the finite places, so only
    archimedean weights are modelled. We work with the `D`-th power (a product over places, like
    Mathlib's `mulHeight`).
  * Lemma 13.1: 📌 cite [8] Thm 3 in the form (13.2), `γ = √J |Δ(K)|^{1/(2D)}`, valid for any
    rank. `Matveev/Siegel.lean` (constant `C_K`, not explicit) is **not** reusable.
  * Lemma 13.2 and (13.3): prove. With Mathlib's `mulHeight`, Lemma 13.2 reads
    `‖δε‖ ≤ H(δ)‖ε‖`.
  * Lemma 14.1 (`ln|Δ(K)| ≤ D ln D + 2D(D−1) max h(α_j)` for `K = ℚ(α)`): 📌 cite ([1] Lemma
    6.2). ✅ Proved 2026-11-30 (`Matveev/DiscHeight.lean`).
  * Lemma 14.2: prove, from (5.1) and (5.2) for the `n − 1` other logarithms
    (`A_j ≤ Ωξ₀(n−1)D ln(e^{n+3}D)`). [M]'s split `(0.25 + 0.05)` does not literally cover
    `½ ln D` when `D` is large, but the total `0.3ε₁G` does: in `ln² D` it compares `0.6` with
    `0.5`.
* ✅ **M6c3b — §15 numerics** (2026-11-26, `Matveev/Params15.lean`). `MData.Valid` now also
  assumes (6.2). Proved:
  * `W = BN·1.5D ln(eD) ≥ 7` (`Wq_ge`, from (6.2) via `nξ₀(n−1) ≤ C(n)`), and
    `NL/A_j ≥ 600` for `A_j ≤ Ωξ₀(n−1)D ln(e^{n+3}D)` (`NL_ge`).
  * **`M₀ + ‖x‖ + ‖y‖ ≤ γ₀`** (`gam0_bound`), given the §15 coordinate bounds.
  * **(15.4)**: `e^{1.04H} ≤ γ₀/μ` (`exp_H_le`) and `(1.1/√(2πμ))(eγ₀/μ)^μ ≤ 0.01e^G` (`eq154`),
    since `(eγ₀/μ)^μ = e^{μW₀} = e^G` exactly; `H/e ≤ 0.4ε₁G` (`H_div_e_le`).
  * The pieces of `I`: `M₀ + n ≤ (1 + nε₁)C₀ξω`, `2X₀ + 1 ≤ 4c₁DW₀ + 3`,
    `3/(4c₁DW₀) ≤ 1.5ε₂`.
  * **The ratio of Lemma 15.2** (`pi_ratio_le`), from (12.1b) and `γ ≥ 1`.
  * **(15.7)** as `J ≤ e^{(2n−1)ε₁G}` (`J_le`), for any `|𝓛₀| ≤ X + 1`.

  Departures from [M] (also in the module docstring):
  * (15.8) as transcribed, `I ≤ 4c₁DW₀(1 + ¼ε₂)(…)`, is false when `c₁DW₀ε₂` is near `½`. The
    factor is really `1 + 3/(4c₁DW₀) ≤ 1 + 1.5ε₂`. The ratio of Lemma 15.2 still comes out `≤ 1`
    by (12.1b): (12.1b) has `(1 + 2ε₂)` and `3nε₁`, which absorb it.
  * (15.7): [M]'s `e^{(n−0.5)ε₁G}` has margin `0.9` at `n = 2`, `κ = 2` (`0.2` along our route).
    Lemmas 15.1 and 15.2 only need the coefficient `c` of `ε₁G` to satisfy `c/2 + 0.4 ≤ n` and
    `c/2 + 0.3 ≤ n`, so we prove `c = 2n − 1`.
* 🔶 **M6c3c — §9 and Lemmas 15.1–15.2.** Split into (plan written 2026-11-26):
  * ✅ **M6c3c1 — Lemma 15.2 from the bound (15.5)** (`Matveev/Lemma152.lean`, 2026-11-26:
    `lemma152_numeric`, `lemma152`; only the cited Lemmas 13.1 and 14.1 remain below it). An
    abstract system:
    * unknowns `Fin (L₀ + 1) × T`, with `X ≤ |T| ≤ X + 1` (`T` plays `𝓛₀`) and weights
      `q(l₀, l) = e^{C₀(L₀−l₀)}`, so `q = e^{C₀L₀/2}`;
    * equations `𝒳₀ × Mi`, with `|Mi| ≤ ((1 + nε₁)C₀ξω)ⁿ/n!` (`Mi` plays `{‖m̃'‖ ≤ M₀}`);
    * the hypothesis (15.5) for `s = 0`: `‖a_{x,m}‖_{𝒬'} ≤ 0.02 exp((1/D)Ln|x| + 2G + nε₁G)`.

    Proof: `ln Π ≤ Σ(…) = |Mi|(Ln/D)X₀(X₀+1) + I(2 + nε₁)G ≤ IG(n + 1.5nε₂ + 2 + nε₁)`, then
    `≤ J ln q` by `pi_ratio_le`, so `I < J` and the Siegel bracket is `≤ 1`. Finally
    `√J ≤ e^{(n−½)ε₁G}` (`J_le`) and `|Δ|^{1/(2D)} ≤ e^{0.3ε₁G}` (`lemma142`) give
    `‖p‖_𝒬 ≤ e^{nε₁G}`.
  * ✅ **M6c3c2 — the §9 objects, for `s = 0`** (design decided and done 2026-11-26). Lemma 15.2 needs
    only `s = 0` and `x ∈ 𝒳₀ ⊂ ℤ`. The cases `s > 0` and `x ∈ 2^{s−S}ℤ` are needed only in
    M6c4–M6c5, where the values leave `K` (Kummer extensions). Extend them there.
    1. ✅ (`Matveev/Coeffs9.lean`) The multi-indices `Mset n M = {m ∈ ℕⁿ : Σ m ≤ M}`, `|Mset| = C(M + n, n) ≤ (M + n)ⁿ/n!`.
    2. ✅ (`Coeffs9.lean`: `nsmul_mem_intLattice`, `shift`) `N·𝓜ₙ ⊆ ℤⁿ` (index `N`), and the shift `w₀` with `l − w₀ ∈ N^{−1}ℤⁿ` for `l ∈ 𝓛₀` and
       `|w₀,j| ≤ 1/(2N)` (9.7).
    3. ✅ (`Matveev/PlaceSum.lean`: `placeSum`, the product formula, `Σ_v |ln v(α)| =
       2 logHeight₁ α`, `logHeight_le_of_log_eq`; `Matveev/ExpPart.lean`: `expPart`, `expVec`,
       `logHeight_expVec_le`) The exponential part `ᾱ^{λx} ∈ K` for `λ = l − v₀ ∈ 𝓜ₙ`, `x ∈ ℤ`: the `fracMult`
       witness of `xλ` (`Classical.choose`). Its height (15.6):
       `ln H((ᾱ^{λx})_l) ≤ n|x|L`. This follows from `𝓛₀ ⊆ 𝒲₀`, the product formula, and
       `Σ_v |ln v(α)| = 2 logHeight₁ α`. It also needs Mathlib's `mulHeight` over places.
    4. ✅ (`Matveev/AuxSystem.lean`: `coeff`, with `polyPart_isInt` and `binomPart_isInt`; for the
       binomial part `Δ(y, k) = multichoose y k ∈ ℤ`) The coefficients (9.8) for `s = 0`:
       `a(x, m̃')(l₀, l) = d₀(m₀) · hasse_{m₀}(Δ(·, l₀, H))(2^S x) · Δ(Nχ̃(l − w₀), m̃) · ᾱ^{λx}`.
       [M]'s `2^{−(S−s)m₀}(1/m₀!)Δ^{(m₀)}(2^{S−s}x)` is read as the `m₀`-th Hasse derivative of
       `z ↦ Δ(2^{S−s}z)` divided by `2^{(S−s)m₀}`, which is `hasse_{m₀}Δ(2^{S−s}x)`. So
       `d₀(m₀)` makes it an integer (Lemma 8.1).
  * ✅ **M6c3c3 — Lemma 15.1 for `s = 0`** (2026-11-26: `Valid.lemma151`, `Matveev/Lemma151.lean`;
    it needs the extra hypotheses (5.3) and `NL/A_j ≥ 600`, which `NL_ge` gives from (5.2)). The goal is exactly the hypothesis
    `ha` of `lemma152`: `‖a(x, m)‖_{𝒬'} ≤ 0.02 exp(Ln|x|/D + 2G + nε₁G)` for `x ∈ 𝒳₀`,
    `m ∈ Mset`. Pieces:
    1. ✅ (`Matveev/Lemma151.lean`, `wLen_int_mul_le`) **Algebra.** For integer-valued `ε` and
       any `δ`:
       `‖ε δ‖^{1/D} ≤ H(δ)^{1/D} √J max_u |ε_u| q_u` (Lemma 13.2). At the archimedean places
       `v(r) = |r|` for `r ∈ ℚ`; at the finite places `v(k) ≤ 1` for `k ∈ ℤ`. With
       `H(expVec) ≤ e^{n|x|L}` (`logHeight_expVec_le`).
       **Use `√J · max`, not the plain sum.** With `J ≤ e^{(2n−1)ε₁G}`, only `√J` keeps the
       coefficient at `(2n−1)/2 + 0.4 = n − 0.1 ≤ n`.
    2. ✅ (`Valid.binom_bound`; directly via `prod_pow_div_le` and `pow_div_factorial_le`)
       **Binomial part**, `d₀(m₀)|Δ(Nχ̃(l − w₀), m̃)| ≤ 0.01e^G`. Use `lemma83_D_le` (only the
       `t = 0` term), `d0_le` with `m₀ ≤ M₀ − ‖m̃‖`, `exp_H_le`, `gam0_bound`, `eq154`, and the
       bounds `|y_j| ≤ BNL·1.5D ln(eD)(1 + 1/600)` (from `|l_j| ≤ L/(2A_j)`, `|w₀,j| ≤ 1/(2N)`,
       (5.3) `1/A_j ≤ 1.5D ln(eD)` and `B ≥ |b_j|A_j/A_{j₀}`).
    3. ✅ (`Valid.poly_point_le`, `Valid.H_ge`, `Valid.poly_bound`) **Polynomial part**,
       `max_{l₀} |hasse_{m₀}Δ_{l₀}(2^S x)| e^{C₀(L₀−l₀)} ≤ 1.6e^{0.4ε₁G}e^G`. Use Lemma 8.2
       (`sum_genBinom_hasse_le`), `H/e ≤ 0.4ε₁G`, and the numeric fact
       `e(1 + (2^S|x| + 1)/H) ≤ e^{C₀}` for `|x| ≤ X₀` (from `2^S < e^{−3}n²ξND ln(eD)`,
       `X₀ ≤ 2c₁DW₀ + 1`, `H ≥ 0.96 ln W − 1` and the size of `C₀`). Also `H ≥ 1`.
    4. ✅ (`Valid.y_bound`, `Valid.lemma151`) Assemble: `0.01 · 1.6 ≤ 0.02`, `√J ≤ e^{(n−½)ε₁G}`.

### M6c4 — extrapolation of zeros (§§16–17) ✅

**Key constraint (found 2026-11-26).** (17.7) closes with margin only
`(n + 0.53) − (n + ¼·2.1) = 0.005` times `|𝒳_{s,ν}|(T_s + 1)/κ`. So the interpolation step must not
lose a constant factor per zero:
* Jensen centred at `z` loses `(R/(R − z₀))^N ≈ e^{0.11N}`. Enlarging the circle to `R + z₀` costs
  `e^{N/η}`. Both break (17.7).
* The approximate Schwarz lemma of M5 (`ApproxSchwarz*.lean`) is also too lossy here.
* What works is [M]'s own bound: `G` has exact zeros of order `T + 1` on `𝒳` (`J₂ = 0`), so
  `G/Q` is entire, and the maximum modulus principle gives
  `|G(z)| ≤ max_{|ζ|=R} |Q(z)/Q(ζ)| |G(ζ)|`. That is even slightly better than (16.1), which
  has a factor `R/(R − |z|)`. Combine it with Lemma 16.1 (16.2).

Sub-steps:
* ✅ **M6c4a — Lemma 16.1 (16.2)** (`Matveev/Lemma161.lean`, `norm_apP_le`), elementary. For a symmetric arithmetic progression `𝒳` with
  difference `δ`, `P(z) = ∏_{x∈𝒳}(z − x)`, `z` real, `z₀ = max(|z|, ½δ|𝒳|)` and `|ζ| = t > z₀`:
  `|P(z)| ≤ P(z₀) ≤ (z₀/t)^{|𝒳|} P(t) ≤ (z₀/t)^{|𝒳|} |P(ζ)|`. The three steps are:
  1. `|P(w + δ)| ≥ |P(w)|` for `w ≥ −δ/2` (shift by one step). On the last step use
     `|P(w)| ≤ P(x_max + δ/2)` termwise, and `P` is increasing beyond `x_max`.
  2. `t ↦ ∏(1 − x/t)` is nondecreasing for `t ≥ z₀`: pair `±x`, each pair gives
     `2x²/(t² − x²) ≥ 0`.
  3. `|ζ² − x²| ≥ t² − x²` (pairing again).
  (16.3) is not needed: `J₂ = 0`.
* ✅ **M6c4b — exact-zero interpolation** (`Matveev/ExactInterp.lean`, `norm_le_of_exact_zeros`).
  **Correction (2026-11-26, from re-reading §§9, 17).** [M]'s "`J₂ = 0`" refers to the jets
  written with the *true* exponentials `ᾱ^{lx}`. Those are the `Φ_s(x, m̃')`, which vanish by
  induction. The function that is interpolated is the *substituted* one, `Ψ_s` / `𝒢_s`, with
  `e^{xβ_l} = ᾱ^{lx}e^{−xl_nΛ/b_n}`. Its jets at `x ∈ 𝒳` are only small (`∝ |Λ|`; this is
  `Δ₂`), not zero. So exact zeros do not apply directly. We need (16.1) with the term `f₂` and
  its bound through (16.3). The Hermite interpolant of M5 (`ApproxSchwarz*.lean`) is too lossy
  for `Δ₂`, since `ln(8R) ≫ ln(2e)` per zero. Plan:
  * 📌 cite the bound that (16.1) gives (classical Hermite/residue formula):
    `|f(z)| ≤ (R/(R − |z|)) max_{|ζ|=R}|Q(z)/Q(ζ)||f(ζ)| + Σ_{x,τ} (|f^{(τ)}(x)|/τ!) r^τ max_{Γ(x,r)}|Q(z)/Q(ζ)|`;
  * 📌 cite (16.3) ([1] Lemma 9.1).

  Done: `Matveev/Cited/Interpolation.lean` (`interp_bound`, `lemma161_small_circle`; (16.3) was
  checked numerically first).
  Both are external results; they are candidates to prove later, through the Hermite
  construction of `ApproxSchwarz.lean` plus Cauchy estimates on the small circles.
  `norm_le_of_exact_zeros` stays as a tool for that proof. If `G` is entire with analytic order `≥ T + 1` at
  each `x ∈ 𝒳`, then `G = Q·g` with `g` entire (factor one point at a time: `dslope`/analytic
  order, `analyticOrderAt_mul`). The maximum modulus principle for `g` on `closedBall 0 R`
  then gives the bound above.
* ⬜ **M6c4c — the auxiliary functions for general `s`.** `F_s`, `Φ_s`, `Ψ_s` as functions of
  `z ∈ ℂ`. Note `L_s − v_s ⊆ 𝓜ₙ`, so `Φ_s(x, m̃') ∈ K` for `x ∈ ℤ`: the factor `ᾱ^{v_s z}`
  is pulled out as in (17.3). Then:
  * the substitution (9.4) and its error (17.4);
  * Lemma 3.1 / (17.6): the derivatives `Ψ_s^{(τ)}(x)/τ!` are linear combinations of the
    `Φ_s(x, m̃')`, so by induction `J₂ = 0`;
  * the bound `d₀ Σ |…| ≤ 0.01e^G`.

  This is the largest modelling step of M6c4. Sub-plan (2026-11-26):
  1. ✅ (`Matveev/Lemma31.lean`, `lemma31_vanish`) **Lemma 3.1** (basis change). For `c ≠ 0` and a shift `w`, each monomial `∏_j y_j^{τ_j}` is
     a combination `Σ_{‖m‖ ≤ ‖τ‖} a_m ∏_j Δ(c(y_j − w_j), m_j)` with coefficients independent of
     `y`, by triangularity (`Δ(c(X − w), m)` has degree `m` and leading coefficient `c^m/m!`).
     So the equations with binomials, (9.9), and with powers, (9.5), are equivalent.
  2. 🔶 (`Matveev/AuxFunctions.lean`: `AuxSetup`, `lam`, `inLs`, `beta`, `coeffS`, `phiS`, and
     `phiS_zero`, which links to `initial_aux`; the complex side: `term`, `strue`, `psi`, and
     `sigma_phiS : σ(Φ_s(x, m)) = strue s m x`)
     **Definitions for general `s`.** The coefficient of `l ∈ L_s` is `p(l₀, 2^s l)`, since
     `2^s L_s ⊆ 𝓛₀` ([M]: "this enables us to avoid renumbering the `p(l')`"). Define:
     * the true function `F_s(z, m̃') = Σ_{l∈L_s} P_s^{(m₀)}(z, l) χ̃(l)^{m̃} e^{z l·ℓ}`, with
       `P_s(z, l) = Σ_{l₀} p(l₀, 2^s l) Δ(2^{S−s}z, l₀, H)`;
     * its algebraic version `Φ_s(x, m̃') ∈ K` (9.8), via `expPart` for `λ = l − v_s ∈ 𝓜ₙ`;
     * the substituted entire function `Ψ_s(z, m̃')`, (9.10), with `e^{zβ_l}`,
       `β_l = χ̃(l)·ℓ̃/b_n = l·ℓ − l_nΛ/b_n`.
  3. ✅ (`JetCalc.lean`: `jet_poly_exp`; `AuxFunctions.lean`: `jet_psi`, `beta_eq`,
     `binomPart_eq`, and `core_vanish`, i.e. `J₂ = 0`: the true-exponential jet combinations
     vanish once the `Φ_s` do, via Lemma 3.1 in product form) **The relations.**
     * `σ(Φ_s(x, m̃'))` is `F_s(x, m̃')` up to the factor `e^{−x v_s·ℓ}` and `d₀ 2^{…}`.
     * `(1/τ!)Ψ_s^{(τ)}(x)` is a combination of the `F_s(x, m̃')` with `‖m̃'‖ ≤ m₀ + τ`, but
       with `e^{xβ_l}` in place of `e^{x l·ℓ}` (17.6).
     * `|e^{zβ_l} − e^{z l·ℓ}| ≤ |e^{z l·ℓ}| · 1.1|zl_nΛ/b_n|` (17.4).
  4. 🔶 (`jet_psi_eq_diff`: the jets of `Ψ_s` at `x` equal the sum with
     `e^{β_u x} − e^{x λ_u·ℓ}` in place of `e^{β_u x}`; the quantitative bound via (17.4) and
     Lemma 8.3 goes with M6c4e) **Small jets.** If `Φ_s(x, m̃') = 0` for `x ∈ 𝒳_{s,ν}`, `‖m̃'‖ ≤ M_{s,ν}`, then the jets of
     `Ψ_s` at `x` up to order `T_s` are at most the `Δ₂` errors (∝ `|Λ|`). This is the input to
     `interp_bound`.
* ✅ **M6c4d — (17.2)** `γ ∈ K` with `∏_v |γ|_v < 1` is `0` (product formula, `placeSum_log`). (First proved in `ZeroTest.lean`, since removed; superseded by `ZeroTestS.lean` and `ZeroTestGen.lean`.)
  The bound at `σ > κ` is (13.3), (15.5) and Lemma 15.2.
* ✅ **M6c4e — the bounds of §17 and (17.7).** Done 2026-11-27: `Matveev/Eq177.lean`, `Hyp.phiS_eq_zero_177`
  (the extrapolation step: nodes of `𝒳_{s,ν}` ⇒ `Φ_s(z, m̃) = 0`, under `LamSmall`, `κ_σ = κ`, `‖p‖ ≤ e^{Dnε₁G}`). Sub-plan (2026-11-27):
  1. ✅ **(17.4)**, `Matveev/SubstError.lean` (`norm_exp_beta_sub_le`, `_of_small`): `‖e^w − 1‖ ≤ ‖w‖e^{‖w‖}` (Mathlib
     `norm_exp_sub_sum_le_norm_mul_exp`), so `≤ 1.1‖w‖` for `‖w‖ ≤ 0.09`. Then
     `|e^{xβ(λ)} − e^{xλ·ℓ}| ≤ |e^{xλ·ℓ}|·‖xλ_{j₀}Λ/b‖e^{‖xλ_{j₀}Λ/b‖}`.
  2. ✅ **Interpolation wrapper**, `Matveev/Extrap.lean` (`extrap_bound`): `interp_bound` with
     (16.2) for `B₁` and (16.3) for `B₂`, `r = ½ min(δ, dist(z, 𝒳))`, `δ ≤ 2` (so `r ≤ 1`). For `f`
     entire, `z` real off the nodes, `|z|, ½δX ≤ z₀ < R`, `|f| ≤ B` on `|ζ| = R` and jets
     `≤ E` at the nodes up to order `T`:
     `|f(z)| ≤ R/(R − z₀)(z₀/R)^{X(T+1)}B + X(T+1)(2ez₀/(δX))^{X(T+1)}E`.
     The point sets: `𝒳_{s,ν}` (`ν ≥ 1`) is `X = 2^{ν+1}X_s + 1`, `δ = 1`; `𝒳_{s,0}` (`s > 0`) is
     `X = 2X_s`, `δ = 2`.
  **Which function is interpolated (found 2026-11-27).** [M] (17.3) multiplies `Ψ_s` by
  `ᾱ^{v_s z}`. Read with `z` as the variable, this is `f(ζ) = e^{ζ v_s·ℓ}Ψ_s(ζ)` (entire), with
  exponents `β(λ) + v_s·ℓ = l·ℓ − λ_{j₀}Λ/b`, `l ∈ L_s ⊆ 2^{−s}𝒲₀`. So
  `|f| ≤ … e^{2^{−s}η^{−1}L|ζ|}` on the circle: this is [M]'s factor `exp(η^{−1}2^{−s}L|ζ|)`.
  Interpolating `Ψ_s` alone would give `2^{−s}·2η^{−1}L|ζ|` (since `λ ∈ 𝒲₀ − 𝒲₀`), doubling the
  term `η^{−1}2^{−s}LR = |𝒳|(T+1)` of (17.7), which has only 0.005 of margin. Consequences:
  * the jets of `f` at the nodes follow from those of `Ψ_s` by Leibniz with `e^{ζ v_s·ℓ}`:
    `(1/τ!)f^{(τ)}(x) = Σ_{i≤τ} (v_s·ℓ)^{τ−i}/(τ−i)! e^{x v_s·ℓ} (1/i!)Ψ_s^{(i)}(x)`;
  * at `z`, `|e^{z v_s·ℓ}| = e^{z Σ_j v_{s,j} ln|σα_j|}` cancels against the `−v_s` part of the
    exponential bounds at the other places, by the product formula `Σ_v ln|α_j|_v = 0` (valid
    for real exponents: it is a real-linear combination of the `ln|α_j|_v`).
  3. ✅ (`Matveev/AuxHyp.lean`: `AuxSetup.Hyp`, with `kInt_le` and `binom_jet` for every `s`)
     **Setup data for the bounds.** Extend `AuxSetup` (or a `Bounds` structure on top) with
     the facts the estimates use: `𝓛₀ ⊆ 𝒲₀` ((10.2), (10.3): `|l_j| ≤ L/(2A_j)`,
     `|l·ℓ| ≤ η^{−1}L`), the bound `‖p‖ ≤ e^{nε₁G}` and the field `σ` real or complex (`κ`).
  4. ⬜ **Values on the circle** `|ζ| = R_{s,ν}`: Lemma 15.1 for complex `z` and general `s`,
     with the extra factor `e^{η^{−1}2^{−s}L|ζ|}` and `|e^{ζβ}| ≤ e^{|ζ||β|}`.
     * ✅ **The numerical crux** (`Matveev/CircleNumerics.lean`, `Valid.poly_circle_le`, via
       `circle_core` and `xiP_stirling`, Mathlib's `le_factorial_stirling`): `e(1 + 2^{S−s}(R_{s,ν} + 1)/H) ≤ e^{C₀(N)}` for
       `ν ≤ n − 1` (so `Q^{l₀}e^{C₀(L₀−l₀)} ≤ e^G` as in `poly_bound`). With
       `|𝒳_{s,ν}|(T_s+1) ≤ 2^ν(4DG + 3T_s + 3)`, `G/L = c₁W₀`, `H ≥ 0.85W₀`, `2^S ≤ 2·Sarg`, the
       `D`, `N` terms cancel exactly and the check is in `n, κ` only. Checked numerically
       (2026-11-27, `n ≤ 3000`): the log-margin `C₀ − ln Q` is `≥ 0.62` (κ = 1, n = 2), and
       grows. It is tight in the `n`-coefficient: `ln ξ + (n+0.53)/κ + (n−1)ln 2 ≈ 4.386n` against
       `4.4n` (κ = 1). So it needs a sharp bound `ln ξ ≤ (ln 2 + 2)n + O(ln n)` (Stirling,
       `n! ≥ (n/e)^n√(2πn)`); `xiP_le` loses `eⁿ` and is too weak here.
     * ✅ (`Matveev/JetBound.lean`: `gam0_bound2`, `binom_jet_bound`) `d₀|Δ(y, m̃)|·|β|^t/t!` by Lemma 8.3 with `x_j = χ̃_j(λ)ℓ_j/b`, `|x_j| ≤ L(1+B)` (needs
       `|ℓ_j| ≤ A_j`, from the contract's `‖log σα_j‖ ≤ A_j`): `gam0_bound` has room
       `L(1+B)/2` per `j`; a variant with `L(1+B)` holds since `B ≥ 31` (needs `B ≥ 6.1`).
     * ✅ `PolyBoundC.lean` (`poly_bound_C`, `poly_bound_R`: the polynomial part for `|z| ≤ R_{s,ν}`),
       `ExpBounds.lean` (`|λ_j| ≤ L/a_j`, `|β| ≤ (n−1)L(1+B)`, `|β + v_s·ℓ| ≤ 2^{−s}L/η + (L/a_{j₀})|Λ|`).
     * ✅ `CircleBound.lean` (`norm_Kc_qpol_le`, `norm_fS_le`, `sum_le_sqrt_card_mul`): per term
       `‖Kc s m u‖‖qpol(cζ)‖ ≤ ‖σp_u‖ qw_u⁻¹ · 0.01e^G · 1.6e^{0.4ε₁G}e^G` (`binom_jet` with `t = 0`,
       `poly_bound_R` with `k = m₀`), then `‖f_s(ζ)‖ ≤ Σ_u ‖σp_u‖qw_u⁻¹ · C · e^{‖ζ‖ρ}` with `ρ` from
       `norm_expo_le`, and `Σ_u ‖σp_u‖qw_u⁻¹ ≤ √J · wArch` at `σ` (Cauchy–Schwarz).
  5. ✅ (`Matveev/JetNodes.lean`: `norm_jet_psi_le`, with `errX` = `e^{2|x|2^{−s}L/η}We^W`, `W = |x|(L/a_{j₀})|Λ|`; the jets of `f_s` then follow by `norm_jet_fS_le`) **Jets at the nodes**: `jet_psi_eq_diff`, (17.4) and Lemma 8.3 (`d₀Σ… ≤ 0.01e^G`) give
     `E ≤ e^{c·ε₁G}|Λ|` times the polynomial-part bound.
  6. ⬜ **Places `σ > κ`** for general `s`: (13.3), Lemma 15.1 for integer `z`, `‖p‖`.
     Plan (2026-11-27). Write `coeffS s z m u = k_u δ_u`, with `k_u ∈ ℤ` and `δ_u = ᾱ^{zλ_u}`.
     * ✅ (`Matveev/PlaceBounds.lean`: `ratPart_le`, `abv_phiS_arch_le`, `abv_phiS_nonarch_le`, `log_expPart_le`, `placeSum_expB_le`) 6a–6c done.
     * 6a: `|k_u|q_u ≤ c` for `|z| ≤ R_{s,ν}` (the integer-point form of `norm_Kc_qpol_le`).
     * 6b: per place `v`: arch `v(Φ) ≤ max_u v(δ_u) · c · √J · wArch(q⁻¹, v, p)`
       (`sum_le_sqrt_card_mul`); nonarch `v(Φ) ≤ max_u v(δ_u) · max_u v(p_u)` (`v(k_u) ≤ 1`).
     * 6c: **the exponential part per place**, exactly as in (15.6):
       `log v(δ_u) = Σ_j zλ_{u,j} log v(α_j) ≤ Σ_j R_j|log v(α_j)| − Σ_j z v_{s,j} log v(α_j)`, with
       `R_j = |z|2^{−s}L/(2a_j)`. Summed over all places this is `≤ n|z|2^{−s}L` (product formula
       for the `v_s` part, `placeSum_abs_log` for the rest). At `σ` the `−v_s` term is
       `−Re(z v_s·ℓ)` and cancels the factor `e^{z v_s·ℓ}` of `f_s`. Do **not** go through
       `logHeight` here: dropping the cancellation costs `½n|z|2^{−s}L`, and (17.7) has no room.
     * `max_u v(δ_u) ≥ 1` at every place (the term `l = v₀` has `λ = 0`), so the `σ` copies of
       the general bound can be dropped.
  7. Plan (2026-11-27) for the assembly at `σ`:
     * ✅ 7a (`Matveev/SigmaPlace.lean`: `norm_sigma_phiS_le`, `norm_delta0_le`) and 7b (`Matveev/ZeroTestS.lean`:
       `Hyp.phiS_eq_zero`, the zero test over all places with `κ_σ = kapSigma`). Left: 7c, the numerics.
     * 7a: `σ(Φ_s(z)) = strue(z)` and `e^{z v_s·ℓ}strue(z) = f_s(z) + Δ₀`, with
       `Δ₀ = Σ_u term_u e^{z v_s·ℓ}(e^{zλ·ℓ} − e^{zβ})`. So
       `|σΦ| ≤ |e^{−z v_s·ℓ}|(|f_s(z)| + |Δ₀|)`, and `ln|e^{−z v_s·ℓ}| = −z Σ_j v_{s,j} ln|σα_j| ≤ expB(v_σ)`.
     * 7b: put `b(v) = expB(v) + g(v)`, with `g(v_σ) = ln(|f_s(z)| + |Δ₀|)`, `g = ln(c√J wArch_v(p))` at the
       other archimedean places and `g = ln max_u v(p_u)` at the finite ones. Then
       `Σ_v b ≤ n|z|2^{−s}L + D ln(c√J) + ln‖p‖ + κ_σ ln Y`, where `|f_s(z)| + |Δ₀| ≤ S_σ c Y` and
       `S_σ = Σ_u |σp_u|q_u⁻¹ ≤ √J wArch_σ(p)`. This needs `|archAbsVal| = D` and the
       multiplicity `κ_σ` of `v_σ` in `archAbsVal`.
     * **`P.κ` must be `κ_σ`** (found 2026-11-27): `ln Y ≈ −N(n + 0.53)/P.κ`, `N = |𝒳_{s,ν}|(T_s+1)`, and it
       enters multiplied by `κ_σ`. With `κ_σ = 1`, `P.κ = 2` the gain is only `−N(n+0.53)/2`, which does not
       beat `N(n + 0.525)`. So M6c7 must use `P.κ = κ_σ` (1 for real `σ`, also when some `σα_j < 0`). The
       κ = 1 requirement is weaker than the κ = 2 constant for `n ≥ 2`, so this is harmless.
     * 7c: the numerics (17.7) and `Δ₂` below. Plan (2026-11-27), with `N = |𝒳_{s,ν}|(T_s+1)`:
       * `Y = Y₁ + Y₂ + Y₃` from `extrap_bound`: `Y₁ = R/(R−z₀)(z₀/R)^N e^{Rρ}` (circle, `norm_fS_le`),
         `Y₂ = N(T+1)·(jet factors)·errX·(2ez₀/(δX))^N` (nodes, `norm_jet_psi_le` + `norm_jet_fS_le`),
         `Y₃ = |e^{z v_s·ℓ}| errX(z)` (`norm_delta0_le`).
       * `R·2^{−s}L/η = N` exactly, `z₀ ≤ |𝒳_{s,ν}|` and `2^s(T_s+1) > L` give `z₀/R ≤ 1/η`, so
         `ln Y₁ ≤ ln 2 − N(n+0.53)/κ + R(L/a)|Λ|`.
       * **Evaluate the error terms with `|x| ≤ z₀ ≤ R/η`, not `|x| ≤ R`** (found 2026-11-27):
         with `|x| ≤ R` the factor `e^{2|x|2^{−s}L/η} = e^{2N}` makes the `Δ₂` condition fail (n = 2, κ = 1:
         `7.22 > 7` in units of `2^{n+1}DG`). With `|x| ≤ R/η` the requirement is
         `ln|Λ| < −N(2 + (n+0.53)/κ) − O(ln N)`, implied by (12.2)
         `ln|Λ| < −2^{n+1}((2n+1)/κ + 2 + 1/η + nε₁)DG` with margin `≈ (n+0.47)/κ·2^{n+1}DG`.
       * The total: `n|z|2^{−s}L ≤ nN`, `D(ln c + ½ln J + nε₁G) ≤ 2.1DG ≤ 0.525N`, against
         `κ ln Y ≤ −N(n+0.53) + O(1)`. Margin `0.005N − O(1)`, with `N ≥ 4DG`.
       * Also needed: the node sets as `apPt X δ` (`ν ≥ 1`: `X = 2^{ν+1}X_s+1, δ = 1`; `(0,0)`:
         `X = 2X₀+1, δ = 1`; `ν = 0, s > 0`: `X = 2X_s, δ = 2`), and `z ∈ 𝒳_{s,ν+1} ∖ 𝒳_{s,ν}` off the nodes.
  7. ⬜ **(17.7) and `Δ₂`** numerics: `ln(8|J₁|) < 0` and the `Δ₂` term small by the negation of
     (2.3) (`delta2_numeric`). Output: `∏_σ |Φ_s(z, m̃')|_σ < 1`, input to M6c4f.
* ✅ **M6c4f — the induction step** (`Matveev/Induction17.lean`: `Hyp.vanish_succ`, `Hyp.vanish_all`, `vanish_zero_base`; done 2026-11-27) `(s, ν) → (s, ν + 1)`, (17.1). Sub-plan (2026-11-27):
  1. ✅ **Nodes** (`Matveev/Nodes.lean`: `nodes_mem`, `abs_le_card`, `one_le_card_Xset`): `𝒳_{s,ν}` is `apPt X δ` with `X = |𝒳_{s,ν}|` and
     `δ = 1` (`ν ≥ 1` or `s = 0`), `δ = 2` (`ν = 0`, `s > 0`): each `apPt X δ k` is an element of
     `𝒳_{s,ν}`; also `|z| ≤ X` for `z ∈ 𝒳_{s,ν+1}`, and `X ≥ 1`. Then `z₀ = max(Xδ/2, |z|)`.
  2. ✅ (`Matveev/LamSmall.lean`: `Hyp.lamSmall_of_log`) **`LamSmall` from (12.2)**: `ln|Λ| < −2^{n+1}((2n+1)/κ + 2)DG` implies `LamSmall a s ν` for
     `ν + 1 ≤ n`. Margin `≈ ((n + 0.47)/κ)·2^{n+1}DG` against the `O(ln)` and `O(L)` terms
     (`N ≤ 2^{n−1}(4DG + 3L + 3)`, `L/a_{j₀} ≤ 1.5D ln(eD)L`, `3/η + ln(2e) ≤ 2.003`).
  3. ✅ **Indices**: `M = M_{s,ν} ≥ M_{s,n} > 0` (`Mnu_ge`, `Mnu_anti`), `M_{s,ν} ≤ M₀`, and
     `‖m̃‖ ≤ M_{s,ν+1}` ⇒ `‖m̃‖ + T_s ≤ M_{s,ν}`.
  4. ✅ **The induction** (`Hyp.vanish_all`): if (17.1) holds for `ν = 0`, it holds for all
     `ν ≤ n`. Points of `𝒳_{s,ν+1}` already in `𝒳_{s,ν}` are covered by `M_{s,ν+1} ≤ M_{s,ν}`; the
     others are off the nodes, and `phiS_eq_zero_177` applies. The base `s = 0` is `phiS_zero` +
     `initial_aux`; for `s > 0` it comes from §18 (M6c5).

### M6c5 — division of the argument (§18) ✅

Goal: (17.1) at `(s, n)` implies (17.1) at `(s + 1, 0)`, for `s + 1 ≤ S`. [M]: first
`F_s(x/2, m̃') = 0` for `x ∈ 𝒳_{s+1,0}` (odd), `‖m̃'‖ ≤ M_{s+1}` (18.1). This is an extrapolation
from the nodes `𝒳_{s,n}`, but the value lies in `K_n = K(ϑ₁^{1/2}, …, ϑₙ^{1/2})`. Then Kummer
(Lemma 18.1) splits it into `2ⁿ` components in `K`; the `δ = 0` one is `Φ_{s+1}(x, ·)`, up to the
basis change of Lemma 3.1.

**Findings (2026-11-27).**
* *The circle.* [M] uses `R = R_{s,n}`. Then the polynomial bound `e(1 + 2^{S−s}(R + 1)/H) ≤ e^{C₀}`
  of Lemma 15.1 fails narrowly in the worst case (log-margin `−0.10` at κ = 1, n = 2, B = 31, with
  `2^S → 2·Sarg`; checked numerically). Use `R' = R_{s,n}/2` instead. Then `2^{S−s}R'` is the
  `ν = n − 1` quantity (margin `≥ 0.59`), and with `z₀ = |𝒳_{s,n}|/2`: `z₀/R' ≤ 1/η`,
  `R'·2^{−s}L/η = N/2`. So `κ ln Y ≤ −N(n + 0.53 + κ/2) + O(1)`, against
  `nN(1 + ε₂) + 0.525N` (the `2ⁿ` from `[K_n : K]` scales the `D`-terms). The margin is `≈ 0.5N`,
  much more than [M]'s `0.015N`.
* *The field.* Work in `L = rootField`-style `K_n ⊆ ℂ` generated by `σ(K)` and
  `ω_j = exp(½ e_j·ℓ)`, `ω_j² = σ(ϑ_j)` (`KummerField.lean` has this construction). `σ'` is the
  inclusion. The values `ᾱ^{λx/2} = ∏_j ω_j^{μ_j x}` lie in `L`, and for every place `w` of `L`,
  `ln w(ᾱ^{λx/2}) = ½ Σ_i (λx)_i ln w(α_i)` (multiplicativity + `expPart_log` for `w ∘ ι`). So
  `expB` works verbatim over `L`. `κ_{σ'} ≥ κ` (a real `σ` may get a complex `σ'`), which only helps,
  since `ln Y < 0`.
* *Cited (📌), standard base change of heights:* `logHeight₁ (ι x) = [L:K] logHeight₁ x` and
  `wLen w (ι ∘ p) = (wLen w p)^{[L:K]}` for a finite extension `ι : K → L`. Mathlib (v4.36) has
  neither.

Sub-plan:
* 5a ✅ (`PolyOK`, `polyOK_R`, `PolyOK.mono`, `poly_bound_rho` in `PolyBoundC.lean`; the chain now takes `hρ`) **Refactor the radius.** Replace `(ν, hν : ν + 1 ≤ n)` in the §17 analytic chain
  (`poly_bound_R`, `norm_Kc_qpol_le`, `norm_fS_le`, `norm_hasse_qpol_le`, `norm_jet_psi_le`,
  `ratPart_le`, `norm_delta0_le`, `fS_add_delta0_le`, …) by a radius `ρ` with
  `PolyOK s ρ : e(1 + 2^{S−s}(ρ + 1)/H) ≤ e^{C₀}`. Show `PolyOK s (R s ν)` (`ν + 1 ≤ n`) and
  `PolyOK s (R s n / 2)`.
* 5b ✅ (`Matveev/ZeroTestGen.lean`, `zero_test_gen`) **Generic zero test over a number field `L`**: `γ = Σ_u k_u δ_u p_u` with `k_u ∈ ℤ`,
  `|k_u|q_u ≤ c`, `ln w(δ_u) ≤ E(w)`, the bound at `σ'`, `ln‖p‖_L ≤ L_p` ⇒ `γ = 0` if
  `Σ E + [L:ℚ](ln c + ln√J) + L_p + κ_{σ'} ln Y < 0`. (`ZeroTestS` stays as it is; it is the case `L = K`.) Also done: `polyOK_half` (`Div18.lean`).
* 5c ✅ (`Matveev/Cited/Kummer.lean` `kummer_sqrt_indep`, cited then, proved 2026-11-30 in `KummerProof.lean`; `Matveev/Kummer18.lean`: `halfRoot`, `half_mem_of_ratio`) **Kummer**, Lemma 18.1 with `p = 2`. 📌 Cite [15] Lemma 3 (in `K_j = K(√ϑ₁, …, √ϑ_j)`,
  `ϑ_{j+1}` is a square only if `ϑ_{j+1} = ∏_{i≤j} ϑ_i^{r_i}γ²`, `γ ∈ K`), and prove: the `2ⁿ`
  products `∏ ω_j^{δ_j}` are `K`-linearly independent. A relation `∏ϑ_i^{r_i} = γ²` would put
  `½Σ r_i e_i ∈ 𝓜ₙ`, contradicting that `e` is a basis.
* 5d ✅ **The field `L` and the element**. The numerics need `[L:ℚ] ≤ 2ⁿD`; `finrank_rootField_le`
  (`≤ D(2D)ⁿ`) is too weak. So:
  * 5d1 ✅ (`Matveev/LatBasis.lean`, `exists_lat_basis`): a `ℤ`-basis `e₁, …, e_{n'}` (`n' ≤ n`) of `𝓜ₙ` (`ℤⁿ ⊆ 𝓜ₙ ⊆ N⁻¹ℤⁿ`, so `𝓜ₙ` is a subgroup of a
    free module of rank `n`; Mathlib `Submodule.basisOfPid`);
  * 5d2 ✅ (`Matveev/RootField2.lean`, `finrank_rootField_le_two_pow`): `L = σ(K)(ω_{e₁}, …, ω_{e_{n'}})`, `ω_e = halfRoot ℓ e`, with `[L:ℚ] ≤ 2^{n'}D` (each root of
    `X² − σ(ϑ_j)` at most doubles the degree);
  * 5d3 ✅ (`Matveev/HalfField.lean`: `HalfData`, `halfField`, `finrank_halfField_le`, `exists_half`, `log_half`): `ω_λ = ∏_j ω_{e_j}^{μ_j} ∈ L` for `λ = Σ μ_j e_j ∈ 𝓜ₙ`, and at every place `w` of `L`,
    `ln w(ω_λ) = ½ Σ_i λ_i ln w(α_i)` (from `ω_λ² = σ(ᾱ^λ)`);
  * 5d4 ✅ (`Matveev/Half18.lean`: `phiHalf`, `coe_phiHalf`; `Matveev/Half18b.lean`: `kHalf_le`, `abv_deltaH_le`, `placeSum_expBH_le`; 📌 `Matveev/Cited/HeightBaseChange.lean`: `logHeight₁_ringHom`, `wLen_ringHom`): the element `Φ'_s(x/2, m̃) ∈ L` with `σ'(Φ') = strue s m (x/2)`, its
  coefficients `k_u` (`2^{S−s}x/2 ∈ ℤ` since `s < S`) and the exponential parts.
* **The `Δ₂` budget of §18 (found 2026-11-27).** With `N = |𝒳_{s,n}|(T_s+1) ≈ 2B`,
  `B = 2^{n+1}DG`, the node term dominates unless
  `ln|Λ| < −2.014B((n + 0.525)/κ + 1 + 1.5/η)`. At κ = 2, n = 2 this is `4.87B`, more than the
  `4.5B` of (12.2) as used in §17. [M] closes this through (12.1): the negation of (2.3) is
  stronger than (12.2) by the factor `2(n+2)/((n+2.1)e^{0.53}) ≥ 1.148` (`Cn_mul_eq`). So M6c5
  assumes `ln|Λ| < −1.14·2^{n+1}((2n+1)/κ + 2)DG` (margin `0.26B` at κ = 2, n = 2). M6c7 gets it
  from the negation of (2.3) via `Cn_mul_eq`.
* 5e ✅ (`Matveev/Phi185.lean`, with `Div18.lean` and `Eq185.lean` parameter facts) **Analysis at `z = x/2`**: `fS_add_delta0_le` with nodes `𝒳_{s,n}` (`δ = 1`), `ρ = R'`,
  `z₀ = |𝒳_{s,n}|/2`, `r = ¼`. Needs `X_{s+1} ≤ 2X_s` (from `T_{s+1} + 1 ≥ (T_s + 1)/2`), so
  `|x| ≤ 2X_{s+1} − 1 ≤ 2^{n+1}X_s` and `|x/2| ≤ z₀`; and `M_{s+1} = M_{s,n} − T_s`.
* 5f ✅ (`Hyp.phiHalf_eq_zero`: (18.1), `Φ'_s(x/2, m̃) = 0` in `K_n`) **Numerics (18.5)** with `R'`, and `Δ₂` (with `|x| ≤ z₀ ≤ R'/η`, as in §17).
* 5g ✅ (`KummerSplit.lean`, `Split18.lean`, `Step18.lean`: `Hyp.van_succ_zero`) **Splitting (18.3)–(18.4)**: `Φ'_s(x/2, m̃) = Σ_δ c_δ ω^δ` with `c_δ ∈ K`, so all `c_δ = 0`. The
  `δ = 0` part is the level-`(s+1)` sum with level-`s` binomials. Lemma 3.1 (`lemma31_vanish_prod`)
  converts to the level-`(s+1)` binomials, giving `Φ_{s+1}(x, m̃) = 0`, i.e. (17.1) at `(s+1, 0)`.
  The splitting needs no `K_n`: `coe_phiHalf` gives `strue s m̃ (x/2) = 0` in `ℂ`, and Kummer is
  applied with `f = σ : K → ℂ`. Sub-steps:
  * 5g1 ✅ (`KummerSplit.lean`, `kummer_split`) For `t_u ∈ 𝓜ₙ`, `a_u ∈ K`:
    `Σ_u σ(a_u)ω_{t_u} = 0 ⇒ Σ_{u : t_u/2 ∈ 𝓜ₙ} a_u ᾱ^{t_u/2} = 0`. Proof: classes of the setoid
    `u ~ u' ⇔ (t_u − t_{u'})/2 ∈ 𝓜ₙ` on `U`, representatives `r_c`, `ω_{t_u} = ω_{t_{r_c}}σ(ᾱ^{μ_u})`
    with `μ_u = (t_u − t_{r_c})/2`; `kummer_sqrt_indep` (distinctness by `half_mem_of_ratio`), then
    the class of `0` multiplied by `ᾱ^{t_r/2}`.
  * 5g2 ✅ (`Split18.lean`, `phiMix`, `phiMix_eq_zero`) The mixed sum
    `Σ_{u ∈ L_{s+1}} polyPart(S−s−1, x)·Δ_s(m̃)·ᾱ^{xλ'_u}·p_u` (level-`s` binomials) is `0`, from
    `phiHalf_eq_zero` via `U = {u // u ∈ L_s}`, `t_u = λ_u`, `a_u = k_u ᾱ^{yλ_u} p_u`.
  * 5g3 ✅ (`Step18.lean`, `phiS_succ_of_mix`, `Hyp.van_succ_zero`) Lemma 3.1 with `c = 2N`,
    `y_u = χ̃(λ'_u)`, `w = w_s/2` (since `χ̃(λ_u) = 2χ̃(λ'_u)`), `r_j = Δ(N(X − w_{s+1,j}), m_j)`:
    `phiMix = 0` for all `‖m‖ ≤ M` ⇒ `Φ_{s+1}(x, m) = 0`. So `Van s n ⇒ Van (s+1) 0`.

### M6c6 — the zero estimate (§19) ✅

✅ (2026-11-27) `Matveev/Cited/MatveevProp192.lean`: 📌 `matveev_prop192`, with `C192` (19.9).
Checked against the PDF text: the `A_j` are arbitrary positive numbers, and the `ln ϑ_j` are fixed
and `ℤ`-independent. Modelling choices:
* `P = Σ_{k ∈ box} c_k Y₀^{k₀}∏_j Y_j^{k_j}` with `deg_{Y_i} P ≤ L'_i`, and (19.2) is written out on
  monomials (`zeroVal`): `∂_j Y^k = (b_{j₀}k_j − b_jk_{j₀})Y^k`,
  `∂₀^{μ₀}Y₀^{k₀} = k₀(k₀ − 1)⋯(k₀ − μ₀ + 1)Y₀^{k₀−μ₀}`. This is a rewriting, not part of the
  citation. M6c7 relates it to `Φ_S` through Lemma 3.1 (powers ↔ binomials) and the shift
  `x ↦ x + 2ⁿX_S` of the nodes (it changes `P` but not its degrees).
* "max over `‖m‖ = ν`" is "for some `S ⊆ ι`, `|S| = ν`"; `(ν/2)! = Γ(ν/2 + 1)`; `n ≥ 2` assumed.


📌 Cite Prop. 19.2 directly (decided 2026-11-24, `docs/archive/wuestholz.md`). This avoids algebraic groups,
Minkowski II and the Binet–Cauchy step. Statement:

* data: the operators `∂_j` (3.1), and degrees `L_j`, zeros `X_τ`, multiplicities `M_τ`;
* hypotheses: (19.1), (19.2), (19.4)–(19.6);
* conclusion: independent `Z_1, …, Z_ϱ` with `b ∈ ⟨Z⟩_ℚ`, satisfying (19.7) or (19.8) with
  `C(ϱ)` (19.9).

All formulas are transcribed in `pdf-transcriptions.md` §19.

### M6c7 — assembly (§20) ✅

* The small-`Ω` case (`C₀ < e^{−3} n² c₁/3`): `F_S` is a polynomial in `Y₀` with more than `L₀`
  zeros.
* Otherwise, translate the parameters into §19's, check (19.1), (19.4), (19.5), (19.6), and get
  (19.7)/(19.8). Then (20.3) with `g(ϱ) ≤ ½(4e²)^{n−ϱ}` gives (7.3), a contradiction.
* This retires the `irreducible_case` `sorry`.

Sub-plan (2026-11-27). `matveev_irreducible` assumes `¬(−C(n)C₀W₀D²Ω < ln|Λ|)` towards a
contradiction with `¬Reducible`. Steps:
* 7a ✅ (`Assembly20.lean`, `Valid.lam_bound`) **The `Λ` bound of M6c5**: `ln|Λ| ≤ −C(n)C₀W₀D²Ω`
  ⇒ `ln|Λ| < −1.14·2^{n+1}((2n+1)/κ + 2)DG`, from `G = C₀W₀ξDΩ` and `Cn_mul_eq`: the ratio is
  `2(n + 2)/((n + 2.1)e^{0.53}) ≥ 1.148` (needs `e^{0.53} ≤ 1.705`).
* 7b0 ✅ **The Liouville reduction sharpened** (found 2026-11-27). With
  `C(n)C₀W₀D²Ω ≤ 2nBA_{j₀}` (the old hypothesis), (6.2) and (6.3) **fail** (log-margins `−0.55`
  at `n = 600`, `−0.20` at `n = 7`, κ = 1; `m6c7_reduction_audit.py`: fixed point for
  `W₀ = ln(1.5eBD ln(eD))` with `B` from the reduction and (5.2) for `n − 1` logarithms). With [M]'s
  (6.1), `0.99·C(n)C₀W₀D²Ω ≤ nBA_{j₀}`, they hold (margins `0.13`, `0.51`). So `T21_ge` now gives
  `T ≥ 100(D + 1) ln 2` (from `C(n) ≥ 280ξ₀(n)`), and `matveev_irreducible` takes (6.1).
* 7b1 ✅ (`W0Numerics.lean`, `w0_core`) **The numerical core of (6.2)–(6.3)**, for every
  `n ≥ 2`: `e^{2.25n+13}n√n(n + 3)nξ₀(n − 1) ≤ 1.5e·0.99(4.4n + 7)(2.25n + 13)C(n)` (log-margin
  `≥ 0.14`, at `n = 6`, κ = 1). Base cases `n ≤ 9` by rational bounds on `e`, `e^{1/4}`, `√n`;
  for `n ≥ 9` the ratio step, with `(1 + 1/m)^{m+1} ≥ e(1 + 1/(2m + 1))` (Mathlib's
  `le_log_one_add_of_nonneg`), reduces to a polynomial in `m = n − 9` with positive coefficients.
* 7b2 ✅ (`Eq6263.lean`, `eq62_63`) **(6.2) and (6.3)** from (6.1) and (5.2) for the `n − 1`
  logarithms other than `j₀`: `w = W₀ − 2 ln D` has `w − ln w ≥ ln K ≥ T − ln T`, so `w ≥ T`.
* 7b3 ✅ (`ReduceField.lean`) **`K = ℚ(α)`**: `matveev_irreducible` from
  `matveev_irreducible_core` (then with `hK : ℚ(α) = K`, now `DiscBound`) over `E = ℚ(α)`.
  Heights drop by `[E:ℚ]/[K:ℚ]` (cited base change), `χ` can only drop
  (`C(n, 1) ≤ C(n, 2)`), and `C₀, W₀, D²` grow with `D`.
* 7b4 ✅ (`Setup20.lean`, `exists_valid`) **`MData.Valid`** for `P = (n, χ, D, N, B, A₁⋯Aₙ)`:
  (5.1) cited, (6.2)–(6.3) by `eq62_63` with (5.2) on `univ.erase j₀`.
* 7b5 ✅, superseded by 7b6 (`RealLogs.lean`, deleted in 7b6c) **Real logarithms when
  `χ = 1`** ([M] §3). It reduced real `σ` with complex `ℓ_j` to the real parts `Re ℓ_j` (logs of
  `σ(±α_j)`). That works if the `Re ℓ_j` are `ℤ`-independent, and the dependent case is a **gap
  in [M]** (Risk §3 below), which was the planned `sorry` `matveev_real_dependent`.
* 7b6 ✅ **Avoiding the §3 gap** (decided 2026-11-27, replaces the plan for
  `matveev_real_dependent`). Eliminating one logarithm loses too much: the relation from (21.5) has
  `ln X ≈ (n/2) ln(nD³ln²(eD))`, against a slack of only `4e²π W₀(B)`, so it fails for large `n`
  (`n ≳ 120` with huge `D`). The contract never needs `χ = 1` with non-real logarithms:
  * the real contract assumes `σα_i > 0`, so its logarithms are real;
  * for the complex contract with real `σ`, `|Λ| < 1/3` forces `1 + Λ > 0`, and then
    `α'_i = ±α_i > 0` gives the same `Λ` with real logarithms `ln|σα_i|` (or `|Λ| > 1` when the
    sign is `−1`). So it follows from the real contract (`CReal n ≤ C n`, `ln B ≤ ln(nB)`).

  So the internal Theorem 2.1 (and 2.2, Cor. 2.3) get the hypothesis
  `hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0`. The only remaining case of the reduction to `ℚ(α)` is
  **mixed**: `σ(K) ⊄ ℝ`, `σ(ℚ(α)) ⊆ ℝ`, some `ℓ_j` non-real. There we use
  `F = E(i) = E[X]/(X² + 1)` with `E = ℚ(α)` instead of `E`. Then `χ_F = 2`, and
  `[F:ℚ] = 2[E:ℚ] ≤ D`
  (`[K:ℚ(α)] ≥ 2`). The heights over `F` are at most those over `K`. Masser's bound (14.1)
  holds for `F` since `F = ℚ(α, i)` and `h(i) = 0`. Steps:
  * 7b6a ✅ (`DiscBound.lean`) the core takes a discriminant bound `hdisc` (Lemma 14.1 for the
    given `a`) in place of `hK : ℚ(α) = K` (only `lemma142` uses `hK`, through `masser_discr`);
    `hdisc` from a generating family whose extra members have height `0`.
  * 7b6b ✅ (`matveev_of_cor23_real_sigma`) `hreal` in `Thm21Fin`, `matveev_thm21`, Theorems 2.2
    and Cor. 2.3, and the complex contract for real `σ` from the real contract.
  * 7b6c ✅ (`MixedField.lean`, `exists_imag_ext`; `ReduceField.lean`) the mixed case over
    `F = E[X]/(X² + 1)`; `RealLogs.lean` and `matveev_real_dependent` deleted.
* 7b7 ✅ **(5.3)** cited (`Cited/MatveevProp52.lean`): `1/max{D h(α), |ln α|} ≤ 1.5D ln(eD)`
  for `ln α ≠ 0`. [M] derives it from Prop. 5.2 (= [11] Cor. 4, `deg α > 1`), and for `deg α = 1`
  from `|ln(±1)| ≥ π` and `h(p/q) ≥ ln 2`.
* 7b8 ✅ **`exists_setup`** (`Setup7b.lean`): from the hypotheses of the core, an
  `S : AuxSetup K ι` with `S.Hyp A`, `S.σ = σ`, `S.α = α`, `S.ℓ = ℓ`, `S.b = b`, `S.j₀ = j₀`,
  `S.P = (n, χ, D, N, B, Ω)`, and the inputs of the chain: `p ≠ 0`, `ln‖p‖ ≤ D·nε₁G`,
  `|𝓛₀| ≤ X + 1`, `κ_σ = χ` (`kapSigma_eq_chi`, the multiplicity of the place), `Van 0 0`.
  Pieces: `exists_valid`; `NL_ge` with `A_j ≤ Ωξ₀(n−1)D ln(e^{n+3}D)` ((5.2) on `univ.erase j`);
  `exists_L0` with `Λ = 𝓜ₙ`, `η = P.η ≥ 9 ≥ 2/n`, `L = μ/c₁ > 0`; `initial_aux`; `vanish_zero_base`.
* 7b9 ✅ (`Core.lean`) **The core from the setup**: `matveev_irreducible_core` from `exists_setup` and the
  planned `sorry` `matveev_irreducible_main` (stated for `S`, `A`; it is 7c–7f).
* 7b ✅ **The setup** = 7b0–7b9. What is left of the core is the planned `sorry`
  `matveev_irreducible_main` (`Core.lean`), stated for `S : AuxSetup K ι` with `S.Hyp A`.
* 7c ✅ (`Chain20.lean`, `Core.lean`) **The chain**: `Van 0 0` (`vanish_zero_base`), then `vanish_all` and `van_succ_zero`
  alternately up to `Van S n`. Plan: `Hyp.van_chain` (`Chain20.lean`), by induction on `s ≤ S`,
  with (12.1) `ln|Λ| < −1.14·2^{n+1}((2n+1)/κ + 2)DG` (`van_succ_zero`; `vanish_all` needs the
  same bound without `1.14`). In `Core.lean`, `matveev_irreducible_main` argues by contradiction:
  `ln|Λ| ≤ −C(n)C₀W₀D²Ω` gives (12.1) by `Valid.lam_bound`, then `Van s n` for all `s ≤ S`, and
  the planned `sorry` becomes `matveev_irreducible_contra` (7d–7f: these give `False`).
* 7d ✅ (`SmallOmega.lean`, `Hyp.small_omega_false`) **The small-`ω` case** (20.1): if `C₀(N)ω < e^{−3}n²c₁/3`, then
  `2^{−S}NL/A_j ≤ 3e³C₀ω/(n²c₁) < 1` ((5.3), `2^S ≥ Sarg`), so `λ = 2^{−S}(l − v₀)` with
  `Nλ ∈ ℤⁿ` and `|λ_j| ≤ 2^{−S}L/A_j` is `0`: only `l = v₀` survives at level `S`. With
  `m = m₀e_{j₀}`, `Φ_S(x, m) = d₀(m₀)·(hasse_{m₀}F)(x)` for `F = Σ_{l₀} p(l₀, v₀)Δ(z, l₀, H)`,
  `F ≠ 0` (`hpv`, `deg Δ(·, l₀, H) = l₀`), `deg F ≤ L₀`. `Van S n` gives zeros of order
  `> M_{S,n} ≥ T_S` at all `x ∈ 𝒳_{S,n}` (`T_S ≤ M_{S,n}` from `M_{S+1,n} ≥ 0`), and
  `|𝒳_{S,n}|(T_S + 1) ≥ 2^{n+2}DG > L₀` (11.5): a contradiction. The case left for 7e is (20.1).
  **`P_S ≠ 0` (found and resolved 2026-11-27).** Prop. 19.2 (and the small-`ω` argument) needs the
  level-`S` polynomial to be nonzero (`hc`). Its coefficients are the `p(l₀, l)` with
  `2^{−S}(l − v₀) ∈ 𝓜ₙ` (the classes kept by `kummer_split` all contain `v_s = 2^{−s}v₀`), so
  `p ≠ 0` is not enough. ✅ [M] (end of §15, checked in the text): "We denote by `v₀` a vector
  … corresponding to some non-zero value of `p(l)`", and §18 keeps the class of that `l`. So
  `exists_setup` re-chooses `v₀` after `p` (`Rebase.lean`: the shift `w₀` depends only on the
  coset, `kInt_rebase`, and the exponential part changes by a common factor, `coeff_rebase`).
  It exports `p(l₀, v₀) ≠ 0` for some `l₀` (`hpv`). At level `S`, the coefficient of `λ = 0` is
  then `p(·, v₀) ≠ 0` (distinct `λ` give distinct monomials, and the `Δ(x, l₀, H)` have
  distinct degrees).
* 7e ✅ **Prop. 19.2 applied**: `zeroVal` from `Φ_S` (Lemma 3.1 powers ↔ binomials, the node shift),
  and the numerics (19.1), (19.4)–(19.6). Plan (2026-11-27), following [M] §20:
  * **Data.** `θ_j = ℓ_j/N`, `ϑ_j = e^{θ_j}` (algebraic, not in `K`: `ϑ_j^N = σα_j`; `θ`
    independent). `L'₀ = L₀`, `L'_j = ⌊2^{−S}NL/A_j⌋`; `X' = |𝒳_{S,n}| − 1 = 2^{n+1}X_S`,
    `M' = M_{S,n}`, `X'_ν = ⌊X'/(n + 1)⌋`, `M'_ν = ⌊M'/(n + 1)⌋`.
  * **The exponents.** For `2^{−S}l ∈ L_S`, `k(l) = N(2^{−S}l − w_S) = Nλ + r` with
    `r = [N2^{−S}v₀] ∈ ℤⁿ` fixed (`kInt`). `k_j(l)` lies in a real interval of length
    `2^{−S}NL/A_j`, so `K(l) = k(l) − c` (`c_j = ⌈left end⌉`) is in the box `[0, L'_j]`.
    `σ(ᾱ^{xλ}) = ∏ϑ_j^{xNλ_j} = ϑ^{xK}·ϑ^{x(c − r)}` (a common factor for fixed `x`).
  * **7e1 ✅ (19.2) from `Van S n`** (`Transfer20.lean`, `Hyp.zeroVal_vanish`, `Hyp.famCoeff_nonzero`). For `x ∈ 𝒳_{S,n}` and `m₀ + ‖m̃‖ ≤ M'`:
    apply `σ` to `Φ_S`, divide by `ϑ^{x(c−r)}` and `d₀(m₀)`; then `lemma31_vanish_prod` on the
    indices `j ≠ j₀` (shift `d_j = b_{j₀}c_j − b_jc_{j₀}`, `r_j = X^{μ_j}`) turns the binomials
    `Δ(b_{j₀}k_j − b_jk_{j₀}, m_j)` into `(b_{j₀}K_j − b_jK_{j₀})^{μ_j}`; `m₀!·hasse_{m₀} = ∂^{m₀}`
    on `Q_K(Y₀) = Σ_{l₀} p(l₀, l)Δ(Y₀, l₀, H)`. The node shift `x = x' − 2^nX_S` (Taylor shift
    of `Q_K` and the factor `ϑ^{−2^nX_S K}`) gives `x' ∈ [0, X']`. The coefficients `c_k` of
    `P = Σ_K ϑ^{−2^nX_S K} Q_K(Y₀ − 2^nX_S) Y^K` are not all zero (`hpv`: `K(v₀)` carries
    `p(·, v₀) ≠ 0`, and distinct `l` give distinct `K`).
  * **7e2 ✅ (19.1)** (`Num191.lean`, `Hyp191.lean`, `Hyp.h191`). Our reduction (2026-11-27), with `u = C₀ω/c₁`,
    `X'_ν + 1 ≥ X'/(n+1)`, `X' ≥ 2^{n+2}DG/(T_S + 1)`, `M'_ν + 1 ≥ M'/(n+1) ≥ 6n³u`,
    `binom(M + k, k) ≥ (M + 1)^k/k!`, `L'_j ≤ 3e³u/n²` (as in 7d) and `L'₀ ≤ W₀ξω`:
    * `ν < n`: `T_S + 1 ≤ 5e³u/n²` (from (20.1) and `2^S ≥ Sarg`), so (19.1) follows from
      `((ν+1)!)²(3e³)^ν·5e³(n+1) < 2^{n+2}DC₀·6^{ν+1}n^{5ν+5}` (crude: `(ν+1)! ≤ n^{ν+1}`).
    * `ν = n`: `∏ L'_j ≤ (2^{−S}NL)ⁿ/Ω`, and (19.1) follows from
      `(n+1)!n!(n+1)(T_S+1)(2^{−S}Nξ)ⁿ < 2^{n+2}DC₀Ω6ⁿn^{3n}`, with `2^{−S}Nξ ≤ 2e³/(n²D ln(eD))`.
      If `T_S = 0`: use (5.1), `Ω > N/(ξ₀(n)D ln(e^{n+4}D))`; then
      `(n+1)!n!(n+1)(n+4)(2e³)ⁿξ₀(n) < 2^{n+2}C₀6ⁿn^{5n}` (margin 1.39 at `n = 2`).
      If `T_S ≥ 1`: `T_S + 1 ≤ 2·2^{−S}ξu` and `γ ≤ N`, `c₁ ≥ 2(n+1)`; then
      `(n+1)!n!(2e³)^{n+1} < 2^{n+2}6ⁿn^{5n+2}` (margin 3 at `n = 2`).
  * **7e3 ✅ (19.4)–(19.6)** (`Hyp194.lean`: `h194`, `Hyp.h195`, `h196`):
    - (19.4): `Σ b_jθ_j = Λ/N`, so `|Σ b_jθ_j| ≤ |Λ|`. `Valid.lam_bound` gives `|Λ| < e^{−z}`,
      `z = 2^{n+1}DG` (the factor `1.14((2n+1)/κ + 2) ≥ 1`). `X_S ≤ 2DG + 1`, so with `DG ≥ G ≥ μ ≥ 10⁴`,
      `X' + 1 ≤ 2z + 2^{n+1} + 1 ≤ 3z`, and `3z e^{−z} ≤ 3z/(1 + z) < 3 < 2π`.
    - (19.5): `L'_j ≤ 3e³u/n² ≤ 6n³u ≤ M'/(n+1)` (`e³ < 20.1 ≤ 2n⁵`), so `L'_j ≤ ⌊M'/(n+1)⌋`.
    - (19.6): `M' ≤ M₀ ≤ μ = C₀ξω < 2W₀ξω` (`half_C0N_lt`), `L₀ > W₀ξω − 1`, `μ ≥ 10⁴`, so
      `⌊M'/(n+1)⌋ + n ≤ μ/3 + n < 3n(μ/2 − 1) ≤ n(n+1)L₀`.
  * **7e4 ✅** `matveev_prop192` gives `ν < n`, `Z`, and (19.7) or (19.8).
    - 7e4a ✅ (`Apply192.lean`): sums of `⌊X'/(n+1)⌋`, `⌊M'/(n+1)⌋`; `Hyp.h192`; `theta_linInd`.
    - 7e4b ✅: `vth_alg` (`vth^N = σ(α_j)`) and `Hyp.prop192_apply`.
* 7f ✅ **(20.3)** with `g(ν) ≤ ½(4e²)^{n−ν}`, so the form is `Reducible`: a contradiction.
  Our plan (2026-11-27), with `X = ⌊X'/(n+1)⌋`, `M = ⌊M'/(n+1)⌋`, `Aᵢ = Σ_j a_j|Z_ij|`:
  * 7f1 ✅ (`Reduce203.lean`: `le_of_197`, `reducible_of_bound`) (19.7) ⇒ the (19.8) form `(X+1)C(M+ν,ν)∏Aᵢ ≤ C(ν)(ν+1)L₀∏_S a_jL'_j`, via
    `(M+ν)C(M+ν−1,ν−1) = νC(M+ν,ν)` and `M + ν ≤ ν(ν+1)L₀` (`M ≤ μ/3 < 2W₀ξω/3`, `L₀ > W₀ξω − 1`).
    Clearing denominators of `q` (`IsLocalization.exist_integer_multiples_of_finset`) gives `m₀ b = Σ mᵢZᵢ`.
  * 7f2 ✅ (`Bound198.lean`: `Hyp.bound_198`, `key_203`) the (19.8) form ⇒ `∏Aᵢ ≤ Ω·C(ν)(ν+1)!·5e³(e³/(3n⁵))^ν/(2^{n+3}n²)`, from
    `a_jL'_j ≤ 2^{−S}NξU ≤ 2e³u/(n²D ln(eD))`, `L₀ ≤ W₀ξω`, `X+1 ≥ 2^{n+2}DG/((n+1)(T_S+1))`,
    `C(M+ν,ν) ≥ (6n³u)^ν/ν!`, `T_S + 1 ≤ 5e³u/n²`, `u = C₀ω/c₁`, `γ ≤ N`, `c₁ ≥ 2(n+1)`, `D, ln(eD) ≥ 1`.
  * 7f3 ✅ (`Num203.lean`: `C192_sq_le`, `g203_le`) numerics: `C(ν)² ≤ (8n/π)^ν(ν!)³C(n,ν)` (log-convexity `Γ(ν/2+1)² ≤ ν!`), then squared:
    `25e⁶/64·2^{−n}(8e⁶/27)^ν n^{−4ν−2} ≤ ¼(16e⁴)^{n−ν}` (`n ≥ 4`: base `≤ 1`; `n = 2, 3` by hand;
    margin ≈ 3 at `n = 2`, `ν = 1`).
  * 7f4 ✅ (`Core.lean`) assemble: `Reducible b a`, contradicting `hirr`; `matveev_irreducible_large` done.

## 2. Citations (📌) at the end of M6c

| Statement | Source | Used in |
|---|---|---|
| Prop. 5.1 ((5.1), (5.2)) | [5] Matveev 1999, Thm 6.2 | §§6, 7, 12, 14 |
| Lemma 8.1 (`d₀(m₀) ≤ e^{1.03883 H m₀}`) | [13] | §15 |
| [1] Lemma 5.1 (volume of `W₀`; ✅ proved 2026-11-30, `SectionVolume.lean`) | [1] Matveev 1998 (Brunn–Minkowski) | §10 |
| Blichfeldt, counting form (`blichfeldt_count`) | [7] Cassels Ch. 3 Thm 1 (✅ proved 2026-11-28) | §10 |
| Lemma 13.1 (Siegel's lemma; ✅ proved 2026-11-30, `SiegelWeighted.lean`) | [8] Matveev 1993, Thm 3 | §15 (`matveev_lemma131`) |
| Lemma 14.1 (discriminant; ✅ proved 2026-11-30, `DiscHeight.lean`) | [1] Lemma 6.2 / Masser | §14 (`masser_discr`) |
| ✅ now proved (`KummerProof.lean`): square roots in distinct classes are independent (`kummer_sqrt_indep`) | [15] Lemma 3 / Lang, *Algebra* VI §8 | §18 (Lemma 18.1) |
| (16.1) interpolation bound (`interp_bound`, ✅ proved 2026-11-30, `InterpFormula.lean`), (16.3) (`lemma161_small_circle`, ✅ proved 2026-11-28) | classical residue formula; [1] Lemma 9.1 | §§17–18 |
| Height base change (`logHeight₁_ringHom`, `wLen_ringHom`) | Bombieri–Gubler Prop. 1.5.13 (✅ proved 2026-11-28) | §18 |
| Prop. 19.2 (zero estimate, `matveev_prop192`) | [M] from Wüstholz [19] Thm 1.1 | §20 |
| (21.5) small relations (already cited) | [M] §21 | Theorem 2.2 |

Possibly also: Lemma 6.1 = [1] Lemma 13.1 (if the factor `2^{1−D}` matters); Lemma 5.4 =
[1] Lemma 3.2; and the counting Blichfeldt theorem, if proving it is too long.

## 3. Risks

* **§3, `κ = 1` (found in M6c2b).** For `K ⊆ ℝ`, [M] assumes `α_j > 0` with real logarithms. It
  passes to `Λ' = Σ b_j ln|α_j|` using `|Λ| ≥ |Λ'|`. But the `ln|α_j|` can be dependent over `ℤ`
  even when the `ln α_j` are independent: for example `ln 2` and `ln(−2) = ln 2 + iπ`. Then
  Theorem 2.1 does not apply to `Λ'`.
  * If `Im Λ ≠ 0`, then `|Λ| ≥ π` (`Im ln α_j ∈ πℤ`), and Lemma 6.2 suffices.
  * If `Im Λ = 0`, then `Λ = Λ'`, and the relations among the `ln|α_j|` have rank `≤ 1`. They
    come from `∏ α_j^{m_j} = ±1`, which forces `Σ m_j ln α_j ∈ iπℤ ∖ 0`, so any two relations
    are proportional. That case needs one more elimination step.

  [1] Lemma 5.1 is cited with the hypothesis `hreal`, so the irreducible case must supply real
  logarithms when `κ = 1`. **Resolved in M6c7b6 (2026-11-27), by avoiding the case:** the
  internal Theorem 2.1 assumes real logarithms when `χ = 1` (`hreal`). The contract supplies
  them (real case: `σα_i > 0`; complex case with real `σ`: via the real case, with `α'_i = ±α_i`).
  The only other source, `σ(K) ⊄ ℝ` with `σ(ℚ(α)) ⊆ ℝ`, is handled over `ℚ(α, i)`.

* **§15, the bound `M₀ + ‖x‖ + ‖y‖ ≤ γ₀` (noticed in M6c2c; resolved in M6c3).** It holds
  only because `B` is large: it needs `1 − 1/W ≥ (n − 1)(1.67 + δ)/(2(n + 1))` with
  `W = BN·1.5D ln(eD)`, so `W ≳ 6`. (6.2) gives `B ≥ 1.98C(n)C₀D/(nξ₀(n−1))`, far larger.
  [M]'s "taking into account the values of `B`" is this. (6.2) therefore becomes a hypothesis
  of the §15 numerics (M6c3b).
* **Size.** §§8–20 are about 30 pages of dense estimates, the largest milestone by far. Expect
  many sessions; every sub-step is its own commit.
* **Numerics.** Matveev checks many inequalities "directly for small `n`, asymptotically for
  large `n`", and Lean needs uniform proofs. The slack is thin: between `C(n)` and the contract
  constant there is only about `(30/4e²)^n ≈ 1.015^n` plus polynomial factors. So Theorem 2.1's
  constant cannot be loosened much, and M6c0 must come before the Lean work of M6c2–M6c7.
* **New modelling.** The fractional multipowers `M̄ₙ`, `N` and `L_s` (§10), and the weighted
  lengths over all places (§13), have no counterpart in M5.
* **Interpolation (16.1).** Whether the Schwarz and approximate-Schwarz substitutes reach
  (17.7) and (18.5) is the main technical risk; check it early in M6c4.
* **Faithful statements of the citations.** [8] Thm 3 and Prop. 19.2 have intricate
  hypotheses. Their Lean statements need the same care as Theorem 2.1 (verify against the PDF).

## 4. Order

1. M6c1 (skeleton; needs only §§6–7).
2. M6c0 (transcription of §§8–20 and the numeric audit).
3. M6c2 → M6c3 → M6c4 → M6c5 → M6c6 → M6c7.

M6c6 (stating Prop. 19.2) can go earlier, since its formulas are already transcribed.
