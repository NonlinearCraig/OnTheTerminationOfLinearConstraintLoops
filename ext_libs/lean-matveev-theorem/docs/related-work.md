# Earlier and related formalizations

Other people's formal proofs in this area that we know of, most of them older than ours. It is here to give credit
and to help readers find the right source.

* **We make no claim to be first in anything.** The list comes from searches on 2026-12-01. It is surely incomplete;
  corrections are welcome in an [issue](https://github.com/jcobosmeta/lean-matveev-theorem/issues).
* **We used none of these**, except where it says so. Most of them we did not know about when the corresponding part
  of this repository was written.
* "Seen" says what we read. We built and checked none of these projects. Dates are the first commit of the file or
  directory on GitHub, or the date that the project itself gives. Our repository dates from 2026-11-24.

An earlier version of `ROADMAP.md` said that no formalization of Baker's theorem, or of any bound for linear forms in
logarithms, had been found. That was wrong: several already existed. It rested on too narrow a search.

## Statements taken from other projects

Three files here prove statements that other projects wrote down, so that the two can be put together. The statements,
and three definitions that they use, are theirs (both projects are under the Apache License 2.0), the proofs are ours:

* `Matveev/BakerWustholz.lean`: the statement and the two definitions of the Lean eval problem
  (see below). The proof deduces it from Matveev's Theorem 2.2.
* `Matveev/AdditiveForm.lean` and `Matveev/Consequences.lean`: targets of the
  [Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap) (`matveev` and `matveev_rat` in
  `DiophantineApproximationAndTranscendence`, `ED2.matveev_lower_bound` and the definition
  `ED2.matveevConstantUpper` in `EffectiveDiophantineMethods`), and the hypotheses of three
  theorems of [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (`UnitEquation/ExponentBound.lean`, `ExponentialEquation/Gap.lean`).

On 2026-12-01 the statements were copied verbatim from those repositories and proved from ours, under Lean and Mathlib
v4.36.0. Tau Ceti is on a later version, so its theorems themselves were not built together with ours.

## Linear forms in logarithms

| Project | What it proves | Date | Seen |
|---|---|---|---|
| **Baker–Wüstholz**, the [Lean eval](https://lean-lang.org/eval/problems/bakerWustholz_linearForms_logs/) problem (statement by Ralf Stephan) | The explicit Baker–Wüstholz bound (1993), for any number of logarithms. A completely explicit bound, of the same kind as Matveev's. **Six solutions were accepted**: Axiom Prover (Axiom Math), NEAR AI with DeepSeek V4, Humanifa with GPT 5.6, GenProof, Infinigence AI, Forge. None of their sources was public on 2026-12-01. | accepted 2026-09-21, 09-30, 10-02, 10-13, 11-22, 11-25 | statement, leaderboard records |
| [HOL Light `Baker/`](https://github.com/jrh13/hol-light/tree/master/Baker) (131 files, about 95,000 lines) | The Baker–Feldman bound (Baker's Theorem 3.1, uniform in the coefficients, so stronger than our `baker_effective`), Baker's theorem, Baker's *Sharpening I*, Laurent's explicit bounds for two logarithms, and many applications: Tijdeman, Thue, Mordell, class numbers one and two, perfect powers in Lucas sequences | 2026-11-07 | `OVERVIEW.md`, README, two files |
| [carlok/diaz-modulus-lean](https://github.com/carlok/diaz-modulus-lean) and [carlok/baker-linear-forms-lean](https://github.com/carlok/baker-linear-forms-lean) (Carlo Perassi) | Baker's theorem in Lean 4 by the route of Bertrand–Masser, with the constant term; also Lindemann–Weierstrass, Gelfond–Schneider, six exponentials. No lower bound. Our `Baker.baker` (2026-11-25) is the same theorem, proved later and by another route (Baker's book). | 2026-10-02 | README, statement |
| [mccorvie/riemann-masullo](https://github.com/mccorvie/riemann-masullo/pull/7682) | The core of HOL Light's Baker–Feldman bound, ported to Lean 4 (by yidakra); the case of two logarithms of integers | merged 2026-11-26 | PR, `Explicit.lean` |
| [mjtb49/Bounds-on-linear-forms-in-logarithms](https://github.com/mjtb49/Bounds-on-linear-forms-in-logarithms) | For independent positive rationals and `ν > k`: `\|p + Σ a_i log α_i\| ≥ H^(−ν)` for all large `H` (not effective). Extends [jdb19937/log-irrationality-measure](https://github.com/jdb19937/log-irrationality-measure). | 2026-10-12 | README |
| G. Chudnovsky, [arXiv:2611.30820](https://arxiv.org/abs/2611.30820); G. and D. Chudnovsky, [arXiv:2611.39117](https://arxiv.org/abs/2611.39117) | Not effective bounds with sharp or nearly sharp exponents, for logarithms of rational and of algebraic numbers, verified in Lean 4 | 2026-11-23, 2026-11-28 | abstracts |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | Gelfond–Schneider, Lindemann–Weierstrass and work towards Baker's theorem over `ℂ` and `ℂ_p`, following its [roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/tree/main/TauCetiRoadmap/LinearFormsInLogarithms) | from 2026-10-19 | roadmap, file list |
| M. Karatarakis, F. Wiedijk, [arXiv:2603.24823](https://arxiv.org/abs/2603.24823) | The Gelfond–Schneider theorem in Lean 4 (two logarithms, qualitative) | 2026 | paper, some declaration headers (see `ROADMAP.md` §4) |
| [jjc16/mahler-3-2-lean4](https://github.com/jjc16/mahler-3-2-lean4), `BakerMatveevFramework.lean` | Elementary inequalities that prepare an application of such bounds to Mahler's 3/2 problem. The file does not state or prove a lower bound for linear forms in logarithms. | 2026-10-18 | that file |

## Supporting results

Formal proofs, in Lean 4 unless said otherwise, of results that this repository also proves (left column: our name, in
[`RESULTS.md`](RESULTS.md)). Often in a different form, and several of them more general.

| Ours | Others | Date | Seen |
|---|---|---|---|
| `matveev_prop192`, `Zero.main` (zero estimate on `𝔾ₐ × 𝔾ₘⁿ`) | **Philippon's multiplicity estimate on `𝔾ₐ^{d₀} × 𝔾ₘ^{d₁}`**, over any algebraically closed field of characteristic 0, by Shawn Krisman (`RoyStrongSix`, in [Lean Pool](https://github.com/LeanPool/lean-pool/tree/main/LeanPool/RoyStrongSix)). More general in the group; we have not compared the constants. | by 2026-11-14 | statement, file header |
| `InterpDet.interp_det` (interpolation determinants) | Laurent's interpolation determinants, in the same project; HOL Light `Baker/` | by 2026-11-14; 2026-11-07 | file headers |
| `HeightBaseChange.mulHeight₁_algebraMap`, `logHeight₁_ringHom`, `StatementCheck.logHeight₁_eq_finrank_mul` | Heights in a finite extension and the absolute height, by Ralf Stephan ([rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems), `ArithmeticHeights/Extension.lean`) | 2026-09-15 | file header |
| `SiegelBV.siegel_indep`, `matveev_lemma131`, `exists_ne_zero_int_vec_sum_eq_zero` | Siegel's lemma in Mathlib; Siegel's lemma and Bombieri–Vaaler, over `ℤ` and over number fields, in [rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems); also in [Tau Ceti](https://github.com/TauCetiProject/TauCeti/pull/40554) | 2026-09-19 (Stephan) | file headers, PR |
| `SuccMinima.exists_minima` (packing form of Minkowski's second theorem) | **Minkowski's second theorem**, both inequalities, by Ralf Stephan (same repository, and [Lean Pool](https://github.com/LeanPool/lean-pool/tree/main/LeanPool/CCDN/ArithmeticHeights)) | 2026-09-18 | file header |
| `ZeroShort.factorial_mul_det` (Cauchy–Binet without subsets) | The Cauchy–Binet formula, by Ralf Stephan (same repository), and others | 2026-09-17 | file name |
| `norm_det_le_prod`, `DiscHeight.norm_det_sq_le` (Hadamard's inequality) | Ralf Stephan (same repository); [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/InnerProductSpace/Gram/Hadamard.lean) | 2026-09-17; 2026-10-28 | statements |
| `kummer_sqrt_indep` (independence of square roots) | Over `ℚ`, for products of pairwise coprime squarefree numbers, by Shengtong Zhang ([Lean Pool](https://github.com/LeanPool/lean-pool/tree/main/LeanPool/Nikodym)) | by 2026-09-28 | file header |
| `blichfeldt_count`, `exists_int_vec_lt` | Blichfeldt's and Minkowski's theorems in Mathlib, in HOL Light, and in Isabelle by Manuel Eberl ([AFP](https://isa-afp.org/entries/Minkowskis_Theorem.html)) | earlier | Mathlib; others through a search |
| `rosser_schoenfeld_psi` | [teorth/IEANTN](https://github.com/teorth/IEANTN) (Akula and PNT+ contributors). **Used here**: the weights and the strategy. In Isabelle, weaker explicit bounds for `ψ` by Manuel Eberl ([AFP](https://isa-afp.org/entries/Chebyshev_Prime_Bounds.html)) | earlier | see `blueprint/rosser-schoenfeld.md` |
| `trivial_lower_bound`, `norm_le_of_zeros`, Feldman polynomials, residue formulas | Versions of these are in HOL Light `Baker/`, in riemann-masullo and in diaz-modulus-lean | see above | file lists |
