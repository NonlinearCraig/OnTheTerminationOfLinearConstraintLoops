# Roadmap: formalizing Matveev's theorem

> **Status (2026-12-01).** All milestones are done. `matveev` and `matveev_real` are proved from
> the standard axioms only, without any cited result (the last `sorry` was removed on 2026-12-01). Baker's
> Theorem 2.1 and a fixed-field form of Theorem 3.1 are proved with no `sorry`. This file is the original plan and keeps its
> dated progress notes; for the current picture see `README.md`, and for a map of `docs/` see
> `docs/README.md`. No planned work remains.

## 1. The target

**Matveev's theorem** (E. M. Matveev, *An explicit lower bound for a homogeneous rational
linear form in the logarithms of algebraic numbers. II*, Izv. Math. **64** (2000) 1217–1269;
the multiplicative form below is as stated in Bugeaud–Mignotte–Siksek, *Ann. of Math.* **163**
(2006), Theorem 9.4).

Let `K` be a number field of degree `D`, embedded in `ℂ`. Let `α₁, …, αₙ ∈ K` be nonzero,
`b₁, …, bₙ ∈ ℤ`, and put

```
Λ = α₁^b₁ ⋯ αₙ^bₙ − 1,      B ≥ max |bᵢ|,      Aᵢ ≥ max { D·h(αᵢ), |log αᵢ|, 0.16 }.
```

If `Λ ≠ 0` then

```
log |Λ| > −3 · 30^(n+4) · (n+1)^5.5 · D² · (1 + log D) · (1 + log (n·B)) · A₁ ⋯ Aₙ.
```

If moreover `K ⊂ ℝ` (real case) one has the sharper

```
log |Λ| > −1.4 · 30^(n+3) · n^4.5 · D² · (1 + log D) · (1 + log B) · A₁ ⋯ Aₙ.
```

Matveev's own Corollary 2.3 is the additive (homogeneous) version for
`Λ = b₁ log α₁ + ⋯ + bₙ log αₙ` with arbitrary branches of the logarithms.

> ✅ **Statements verified (2026-11-23)** against the text of BMS Theorem 9.4
> (arXiv `math/0403046`, §9.1). The differences, which all make our statements consequences
> of BMS, are listed in the docstring of `Matveev/Statement.lean`.
>
> ✅ **Matveev's Corollary 2.3 checked (2026-11-24)** against the English text (Izv. Math.
> 64:6, 1217–1269): `ln|Λ| > −C₁(n) D² ln(eD) ln(eB) A₁⋯Aₙ` for `Λ = Σ bⱼ ln αⱼ ≠ 0`, with
> `C₁(n) = min{κ⁻¹(en/2)^κ 30^(n+3) n^3.5, 2^(6n+20)}`, `κ = 1` if `K ⊂ ℝ` else `2`,
> `Aⱼ ≥ max{D h(αⱼ), |ln αⱼ|, 0.16}` (for any fixed nonzero logarithms), and `B = max|bⱼ|`.
> BMS's constants follow: `κ = 2` with `n + 1` terms (adding `b₀ ln(−1)`, `A₀ = π`) gives
> `(e²/8)·π ≈ 2.9 < 3`, and `κ = 1` gives `e/2 ≈ 1.36 < 1.4`.

In Lean, `D·h(α)` is exactly Mathlib's `Height.logHeight₁ α` (the *relative* logarithmic
Weil height on `K`, a sum over places with multiplicities, not divided by `D`).

## 2. What Mathlib already gives us (as of Mathlib `v4.36.0`)

| Ingredient | Mathlib |
|---|---|
| Weil height on a number field, `D·h(α)` | `Height.logHeight₁` (`Mathlib/NumberTheory/Height/`) |
| Absolute height `h(α)` on `ℚ̄`-elements | `NumberField.absLogHeight₁` |
| `h(xy) ≤ h(x)+h(y)`, `h(x+y) ≤ …+D log 2`, `h(xⁿ)`, `h(x⁻¹)` | `Height.logHeight₁_mul_le`, `logHeight₁_add_le`, `logHeight₁_zpow`, `logHeight₁_inv` |
| Northcott property | `NumberField.finite_setOfPred_logHeight₁_le` |
| Product formula | `NumberField.prod_abs_eq_one` |
| Siegel's lemma over `ℤ` | `Int.Matrix.exists_ne_zero_int_vec_norm_le` |
| Siegel's lemma over `𝓞 K` (house version) | `NumberField.exists_ne_zero_int_vec_house_le` |
| Infinite places / embeddings | `NumberField.InfinitePlace` |
| Complex analysis (maximum modulus, Cauchy estimates, Schwarz lemma) | `Mathlib/Analysis/Complex/…` |
| Multivariate polynomials, Hilbert polynomials (partial) | `MvPolynomial`, `Polynomial.hilbertPoly` |

**Not in Mathlib** (we must build): Gelfond–Schneider, Baker's theorem, any linear-forms-in-logs
bound, zero/multiplicity estimates on commutative algebraic groups, Kummer-theoretic degree
bounds for radical extensions in the form Baker's method needs.

## 3. Shape of the proof (Baker's method, Baker–Wüstholz / Matveev style)

Assume `Λ` is tiny and derive a contradiction.

1. **Reductions.** WLOG `α₁,…,αₙ` multiplicatively independent (induction on `n`);
   pass to the additive form `L = b₁ log α₁ + ⋯ + bₙ log αₙ` (with `|Λ|` small ⇒ `|L − 2πik|`
   small); arrange a *Kummer condition* (`[K(α₁^{1/p},…,αₙ^{1/p}) : K] = pⁿ` for suitable
   primes `p`), which is where Matveev's treatment differs most from Baker–Wüstholz.
2. **Auxiliary function.** Use Siegel's lemma to construct a nonzero polynomial `P` with
   algebraic integer coefficients of controlled house such that
   `Φ(z) = P(z, α₁^z, …, α_{n-1}^z)` (with `αₙ` eliminated via `L`) vanishes to high order
   at many integer points. This is a function on the group `𝔾ₐ × 𝔾ₘⁿ`.
3. **Extrapolation.** Schwarz lemma / maximum modulus + Liouville's inequality
   (`log|σx| ≥ −h(x)` for nonzero algebraic `x`) show `Φ` vanishes at even more points/orders.
4. **Zero (multiplicity) estimate.** A Philippon / Masser–Wüstholz multiplicity estimate on
   `𝔾ₐ × 𝔾ₘⁿ` says a nonzero `P` of the given degrees cannot vanish that much unless the
   points lie in a proper algebraic subgroup — excluded by independence + the Kummer condition.
   **This is the single largest risk in the project.**
5. **Bookkeeping.** Choose the parameters optimally and track every constant to reach
   `30^(n+4)(n+1)^5.5`.

Primary sources to work from:
* E. M. Matveev, Izv. Math. **62** (1998) 723–772 (part I) and **64** (2000) 1217–1269 (part II).
* A. Baker, G. Wüstholz, *Logarithmic Forms and Diophantine Geometry*, CUP 2007 (full proof
  of the Baker–Wüstholz bound; best textbook model).
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer 2000
  (zero estimates on linear groups; explicit Baker-type bounds; interpolation determinants).
* Y. Bugeaud, *Linear Forms in Logarithms and Applications*, EMS 2018.
* M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith.
  **133** (2008) — a self-contained `n = 2` case, good as a pilot.

## 4. Prior art (surveyed 2026-11-24)

**Gelfond–Schneider in Lean 4** — Karatarakis & Wiedijk, *A formalization of the
Gelfond–Schneider theorem*, arXiv:2603.24823 (2026). Code: fork
`github.com/mkaratarakis/mathlib4`, directory `Mathlib/NumberTheory/Transcendental/GelfondSchneider/`
(about 470 KB of Lean, toolchain `v4.29.0-rc2`). It uses Gelfond's method: an auxiliary function
`R(x) = Σ ηₖ e^{ρₖ x}`, Siegel's lemma over `𝓞 K` (house version, now in Mathlib), order of
vanishing via `analyticOrderAt`, a hand-built analytic step (dividing out zeros and patching
removable singularities), and the norm inequality.
* **Reusable:** the generic lemmas in `AnalyticPart.lean` (`analyticOrderAt` versus iterated
  derivatives) and the overall proof architecture.
* **Not reusable as is:** everything else is specific to one proof (a setup structure `h7` and
  constants `c₁ … c₁₅`), and it is 7 Lean versions behind us. Port ideas, not files.

**Mathlib `v4.36.0` analytic tools that make our analytic step much easier than theirs:**
* `AnalyticOnNhd.sum_divisor_le` (Jensen's inequality): if `f` is analytic on `closedBall c R`
  and `|f| ≤ M` on the sphere, then (number of zeros in `closedBall c r`, with multiplicity)
  `≤ log(M/|f c|) / log(R/r)`. Rearranged, this is the **Schwarz lemma with multiplicities**
  `|f c| ≤ M (r/R)^N`, which is *the* analytic input to Baker's extrapolation.
* `MeromorphicOn.circleAverage_log_norm` (Jensen's formula) and
  `MeromorphicOn.extract_zeros_poles` (factor out zeros: `f = ∏(z − u)^{ord} · g`).
* `Complex.norm_le_of_forall_mem_frontier_norm_le` (maximum modulus).

*Corrected 2026-12-01.* This section used to say that no formalization of Baker's theorem or of any
bound for linear forms in logarithms was found, and that Baker–Wüstholz was an open problem of the
Lean evaluation list. Both were wrong: several existed, and Baker–Wüstholz had accepted solutions
there since 2026-09-21. See [`related-work.md`](related-work.md).

## 5. Milestones

Each milestone ends with sorry-free Lean code merged on `main`.

- **M0 — Contract & scaffolding.** ✅ Main statements compile (with `sorry`). Liouville
  inequality and the trivial lower bound `log|Λ| ≥ −D log 2 − Σ |bᵢ| D h(αᵢ)` proved.
- **M1 — Height & size toolkit.** ✅ (items 1–3; item 4 postponed)
  1. ✅ `D h(P(x)) ≤ D log L(P) + Σ deg_{Xᵢ}(P) · D h(xᵢ)` (`Matveev/PolynomialHeight.lean`).
  2. ✅ Liouville for polynomial values (same file).
  3. ✅ `|σ x| ≤ H(x)`, `house x ≤ H(x)` (`Matveev/Size.lean`).
  4. Conversions to Matveev's parameters `Aᵢ`, `B`. Postponed until the shape of the
     auxiliary function (M4) fixes which forms are needed.
- **M2 — Analytic toolkit.**
  1. ✅ Schwarz lemma with multiplicities (`Matveev/Schwarz.lean`), derived from `AnalyticOnNhd.sum_divisor_le`:
     `f` analytic on `closedBall c R`, `|f| ≤ M` on the sphere, at least `N` zeros (with
     multiplicity) in `closedBall c r` ⇒ `|f z| ≤ M (2r/(R − r))^N` for `|z − c| ≤ r`
     (recenter at `z`).
  2. 🔶 Exponential polynomials `F(z) = Σ_λ p(λ) z^{λ₀} exp(z Σⱼ λⱼ log αⱼ)` (`Matveev/ExpPoly.lean`): analyticity ✅,
     trivial upper bounds on discs ✅, Cauchy estimates ✅; formula for the derivatives `F^{(t)}(s)` at integers still to do.
  3. ✅ Order of vanishing via iterated derivatives (`Matveev/OrderOfVanishing.lean`; Mathlib
     already had it, so these are thin wrappers).
- **M3 — Arithmetic toolkit.** 🔶 Siegel's lemma with `ℤ` unknowns and `𝓞 K` coefficients ✅
  (`Matveev/Siegel.lean`, constant `C_K` non-explicit). Originally planned: Siegel's lemma in our language: a wrapper around
  `NumberField.exists_ne_zero_int_vec_house_le` with heights instead of houses, plus
  denominators (`natDenominator_le_mulHeight₁`) and Liouville for the values `F^{(t)}(s)`.
- **M4 — Pilot: two logarithms, effective.** Gelfond's method gives
  `log|b₁ log α₁ + b₂ log α₂| ≥ −C(D, A₁, A₂) · (log B)^κ`. It is close to the
  Gelfond–Schneider architecture, exercises M1–M3 end to end, and is the first genuine
  linear-forms-in-logs theorem.
- **M5 — Baker's theorem, effective, all `n`.** Blueprint for the qualitative Chapter 2 step: `docs/blueprint/baker-ch2.md`. Follow Baker, *Transcendental Number Theory*
  (CUP 1975), Ch. 3, Theorem 3.1: `|Λ| > B^(−C)` with `C = C'(n, d)·(log A)^κ(n)` effective
  (inhomogeneous form with algebraic coefficients; we may specialize to `β₀ = 0`, `βᵢ ∈ ℤ`).
  ✅ *Checked against the book (2026-11-24):* the proof uses an auxiliary function built with
  Siegel's lemma (§3.4 Lemma 4), extrapolation (Lemmas 5–7), and ends with an **elementary
  determinant lemma** (§3.2 Lemma 3: non-vanishing of a generalized Vandermonde determinant).
  There is no Kummer theory and no zero estimate. Baker remarks that the sharper bounds
  (`C = C'Ω log Ω`) need "lemmas appertaining to Kummer theory" in place of that determinant.
  So M5 postpones all algebraic geometry to M6. Chapter 2 (Theorem 2.1, the qualitative
  theorem) has the same architecture and is a natural first target inside M5.
  ✅ **M5a done (2026-11-25):** Baker's Theorem 2.1 (qualitative) is proved,
  `Matveev.Baker.baker` in `Matveev/Baker/Theorem21.lean`, standard axioms only. Deviations from
  the book: `h = t^k` (integer powers only), a place-by-place height bound for the values of the
  auxiliary function, and coefficient extraction by a differential operator instead of Hermite
  interpolation (Lemma 7). Details in `docs/blueprint/baker-ch2.md`.
  ✅ **M5b done (2026-11-26):** Baker's Theorem 3.1 (`|Λ| > B^{−C}`) is proved,
  `Matveev.Baker.baker_effective` in `Matveev/Baker/Theorem31.lean`, standard axioms only, with the
  coefficients measured by a common denominator `δ ≤ B` and houses `≤ B`. Blueprint
  `docs/blueprint/baker-ch3.md`. The original M5b plan: New ingredients compared with Chapter 2: approximate vanishing
  and an interpolation formula with error terms (no residue theorem in Mathlib: main risk),
  binomial polynomials with an LCM bound (Chebyshev), the points `l/k` (field `K(α^{1/k})`),
  and induction on `n`. Most of these have direct counterparts in Matveev §7–§18; the
  blueprint orders the work so that the shared pieces come first.
- **M6 — Matveev's refinements.** Close `matveev` and `matveev_real` in `Matveev/Statement.lean`
  by following Matveev 2000. 🔶 **Plan (2026-11-26):** `docs/archive/matveev.md` (phases M6a
  contract ⇐ Corollary 2.3, M6b Corollary 2.3 ⇐ Theorem 2.1, M6c Theorem 2.1; list of cited inputs).
  ✅ **M6a done (2026-11-26):** `matveev` and `matveev_real` are proved from Matveev's Corollary 2.3,
  first cited as `matveev_cor23` (its constant (2.6) later verified against the PDF). ✅ **M6b1 done (2026-11-26):** Corollary 2.3 is proved from Theorem 2.2
  (`Matveev/Cor23.lean`); cited Theorems 2.1 and 2.2 in `Matveev/Cited/`, constants (2.2) verified
  against the PDF (2026-11-26; transcriptions in `docs/blueprint/pdf-transcriptions.md`).
  ✅ **M6b2 done (2026-11-26):** Theorem 2.2 proved (`Matveev/Thm22.lean`, mixed case
  `Matveev/Thm22Mid.lean`). It uses two citations, Theorem 2.1 and the small relations (21.5)
  (`Matveev/Cited/MatveevRelations.lean`). **M6c** (proving Theorem 2.1): plan in
  `docs/blueprint/m6c.md`. ✅ **M6c1 done (2026-11-26):** Theorem 2.1 is proved by induction (§§6–7,
  `Matveev/Thm21.lean`) from the irreducible case (`matveev_irreducible`, planned `sorry`) and the
  cited (5.2). ✅ **M6c2 done (2026-11-26):** §8 (generalized binomials, Lemmas 8.2–8.3), §10
  (fractional multipowers, `L₀`, `L_s`) and §§11–12 (the parameters, (11.2), (11.5), (12.1)).
  ✅ **M6c3 done for `s = 0` (2026-11-26):** §§13–15, the initial auxiliary function
  (`Matveev/InitialAux.lean`: Lemmas 15.1, 15.2, with Siegel's lemma (13.1) and Masser's
  discriminant bound (14.1) cited).
  ✅ **M6c4 done (2026-11-27):** §§16–17, the extrapolation of zeros (`Matveev/Eq177.lean`,
  `Matveev/Induction17.lean`: (17.1) for all `ν ≤ n` from `ν = 0`, under the (12.2)-type bound on
  `|Λ|`; the interpolation formula (16.1) and (16.3) cited).
  ✅ **M6c5 done (2026-11-27):** §18, the division of the argument (`Matveev/Step18.lean`,
  `Hyp.van_succ_zero`: (17.1) at `(s, n)` implies (17.1) at `(s + 1, 0)`, via (18.1) over
  `K_n = K(ϑ^{1/2})`, the Kummer splitting and Lemma 3.1; Kummer theory [15] Lemma 3 and the base
  change of heights cited). It needs `ln|Λ| < −1.14·2^{n+1}((2n+1)/κ + 2)DG`, from (12.1) in M6c7.
  ✅ **M6c6 done (2026-11-27):** §19, the zero estimate: [M] Prop. 19.2 cited
  (`Matveev/Cited/MatveevProp192.lean`, `matveev_prop192`).
  ✅ **M6c7 done (2026-11-28):** the reductions before §§8–20 are done (`Assembly20`, `W0Numerics`,
  `Eq6263`, `ReduceField`, `Setup20`, `DiscBound`, `MixedField`). [M] §3 has a gap for real `σ`
  (the `ln|α_j|` can be `ℤ`-dependent although the `ln α_j` are not). It is avoided, not filled
  (M6c7b6, `m6c.md`): the internal Theorems 2.1, 2.2 and Cor. 2.3 assume real logarithms when
  `χ = 1` (`hreal`; the contract is unchanged). The complex contract for real `σ` follows from the
  real contract (`matveev_of_cor23_real_sigma`), and the case `σ(K) ⊄ ℝ`, `σ(ℚ(α)) ⊆ ℝ` is
  handled over `ℚ(α, i)`. The core now takes Masser's bound (`DiscBound`) instead of `K = ℚ(α)`.
  The setup of §§10–15 is assembled (`Setup7b.exists_setup`, with (5.3) cited as `matveev_53`);
  the chain (17.1) up to `(S, n)` is assembled (`Chain20.lean`, M6c7c); the small-`ω` case
  (`SmallOmega.lean`, M6c7d); Prop. 19.2 applied (`Apply192.lean`, M6c7e) and (20.3)
  (`Bound198.lean`, `Num203.lean`, M6c7f) give `matveev_irreducible_large`. The irreducible case
  has no planned `sorry` left; only the cited 📌 results (`Matveev/Cited/`) remain.
  Audit of the 14 cited statements: `docs/blueprint/cited-audit.md` (2026-11-28; none found false).
  Since then proved (2026-11-28): the height base change (2), Blichfeldt (1) and (16.3) (1);
  (2026-11-30) Kummer (1) and (16.1) (1); (8.2) with
  the Rosser–Schoenfeld bound (1); the volume bound of §10, `matveev1_lemma51` (1); (14.1) (1); (13.1) (1); (5.3) (1). 3 remain.
  Proof map of that
  paper:
  §4 lattices (geometry of numbers), §5 heights, §6 Liouville inequalities (and the cases
  `n = 1` and `|Λ| ≥ 0.001`), §7 the inductive assumption (reduction to linearly independent
  logarithms), §8 generalized binomial polynomials, §9 general form of auxiliary functions,
  §10 the set of multipowers (volume via Brunn–Minkowski), §11 scheme of arithmetic-analytic
  continuation, §12 choice of parameters, §13 Siegel's lemma (Bombieri–Vaaler form, with
  Vaaler's cube-slicing inequality), §14 discriminant, §15 initial auxiliary function,
  §16 interpolation formula, §17 extrapolation of zeros, §18 division of the argument,
  **§19 zero estimate** (Proposition 19.1 = Wüstholz, *A new approach to Baker's theorem III*,
  Theorem 1.1: multiplicity estimate on `𝔾ₐ × 𝔾ₘⁿ`), §20 proof of the main theorem,
  §21 proof of the corollaries (Corollary 2.3 from Theorems 2.1–2.2), §22 appendix
  (Brunn–Minkowski).
  **Decision (2026-11-24):** the Wüstholz multiplicity estimate will at first be *cited*: stated
  as a clearly labelled `sorry`-ed theorem `wuestholz_multiplicity_estimate`, transcribed from
  Matveev's Proposition 19.1 and checked against a second source if possible. Lean tracks every
  result that depends on it. Whether to prove it (Waldschmidt 2000, or Baker–Wüstholz 2007)
  will be decided after M5.
  Not in Mathlib and needed: the Wüstholz multiplicity estimate (largest risk), Bombieri–Vaaler
  Siegel lemma, Vaaler's inequality, Brunn–Minkowski, successive minima of the extended
  logarithmic height.
- **M7 — Applications.** For example, effective bounds for perfect powers in linear
  recurrences, as a check that the statement is usable.

**Sources in hand:** Baker 1975 (Ch. 2–3 for M5) and Matveev 2000 (English, Izv. Math. 64:6,
for M6). Copies are kept outside the repository. **Still wanted:** Wüstholz, *A new approach to
Baker's theorem III* (the zero estimate); Matveev 1998 (part I); Waldschmidt 2000, Ch. 7–10.

## 6. Working method

* **Top-down with `sorry`.** The theorem statements in `Matveev/Statement.lean` are fixed.
  Each proof step is first stated as a `sorry`-ed lemma with its exact hypotheses, then
  filled in. `lake build` must always succeed.
* **Track progress** by counting sorries: `grep -rn "sorry" Matveev/`.
* **Upstream** generally useful lemmas (heights, Liouville inequality, Kummer theory) to
  Mathlib when they stabilize.
* Consider adopting `leanblueprint` once the dependency graph has more than ~30 nodes.
