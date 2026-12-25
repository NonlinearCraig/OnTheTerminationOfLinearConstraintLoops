# Results that can be used on their own

An index for people looking for one statement rather than for the whole project. The statements
are paraphrased; the Lean file is authoritative. All names are in the namespace `Matveev` (so
`Baker.baker` is `Matveev.Baker.baker`). `[M]` is Matveev's 2000 paper.

All of them depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), and no result is cited any more.
[`MatveevAudit.lean`](../MatveevAudit.lean) checks this on every build.

Several of these results had earlier formal proofs by other people; see [`related-work.md`](related-work.md).

## Transcendence

| Name | Statement | File |
|---|---|---|
| `Baker.baker` | **Baker's theorem**: if `α_i` are algebraic, `exp ℓ_i = α_i`, and the `ℓ_i` are linearly independent over `ℚ`, then `1, ℓ_1, …, ℓ_n` are linearly independent over the algebraic numbers. Proved earlier in Lean by [Carlo Perassi](https://github.com/carlok/diaz-modulus-lean), and in HOL Light | `Matveev/Baker/Theorem21.lean` |
| `Baker.baker_effective` | Fixed-field form of Baker's Theorem 3.1: `Λ = β₀ + Σ β_i ℓ_i` is `0` or `\|Λ\| > B^{−C}`, for `β` in a fixed number field; `C` is not computed. HOL Light's `BAKER_FELDMAN` is earlier and stronger | `Matveev/Baker/Theorem31.lean` |
| `trivial_lower_bound` | Liouville-type bound `log\|∏ α_i^{b_i} − 1\| ≥ −(D log 2 + Σ \|b_i\| D h(α_i))` | `Matveev/Liouville.lean` |

## Number fields and heights

Heights are Mathlib's `Height.logHeight₁`, that is `D·h`, and `Height.mulHeight₁`.

| Name | Statement | File |
|---|---|---|
| `masser_discr`, `DiscHeight.exists_discr_le` | **Discriminant and heights of generators**: if `K = ℚ(α₁, …, αₙ)` has degree `D`, then `log\|Δ_K\| ≤ D log D + 2(D − 1) max_j D h(α_j)`; also `\|Δ_K\| ≤ D^D ∏ H(α_j)^{2e_j}` with `Σ e_j ≤ D − 1` | `Matveev/Cited/Masser.lean`, `Matveev/DiscHeight.lean` |
| `logHeight₁_ringHom`, `HeightBaseChange.mulHeight₁_algebraMap` | Height under a finite extension: `H_L(x) = H_K(x)^{[L:K]}` | `Matveev/Cited/HeightBaseChange.lean`, `Matveev/HeightBaseChange.lean` |
| `MahlerBound.need_le_logHeight`, `matveev_53` | **Height of one algebraic number** (of Blanksby–Montgomery type): if `x ≠ 0` is not a root of unity and `D = [K : ℚ]`, then `D h(x) ≥ 1/(1.5 D (1 + ln D))`. For roots of unity the same bound holds for `\|log σx\|` | `Matveev/MahlerBound.lean`, `Matveev/Cited/MatveevProp52.lean` |
| `MahlerDet.discr_sq_mul_le` | Determinant inequality (Dobrowolski, Cantor–Straus, Matveev): `Δ² p^{2d} ≤ (2d)^{2d} M(x)^{2(2d−1)(p+1)}` for a generator `x` that is integral and not a root of unity, `p > d + 1` prime | `Matveev/MahlerDet.lean` |
| `SmallDegree.pow_eq_one_of_small` | An algebraic integer of degree 2 with `M ≤ 1.22`, or of degree 3 or 4 with `M ≤ 1.12`, satisfies `x^120 = 1` (kernel computation) | `Matveev/SmallDegree.lean` |
| `InterpDet.interp_det` | **Interpolation determinant** (Matveev 1999, Lemma 7.2, after Laurent): an upper bound for the number of elements of `K` of small height that are close to each other at one place | `Matveev/InterpDet.lean` |
| `matveev_prop51_index` | **Product of heights of independent logarithms** (Matveev 1999, in the weaker form [M] (5.1)): if `exp ℓ_j = σ α_j` and `ℓ_1, …, ℓ_n` are independent over `ℤ`, then for `A_j ≥ max(D h(α_j), \|ℓ_j\|)`: `∏ A_j · ξ₀(n) (D/N) log(e^{4+n} D) > 1`, where `N < ∞` is the index of `ℤⁿ` in the lattice of fractional multipowers | `Matveev/Cited/MatveevProp51.lean`, `Matveev/IndexBound.lean` |
| `FracLattice.eq_zero_of_null` | Logarithms that are independent over `ℤ` are independent over `ℝ` together with the logarithms of all the absolute values | `Matveev/FracLattice.lean` |
| `matveev_small_relations` | **Small integer relations** ([M] (21.5)): if `n` nonzero logarithms `ℓ_j` (`exp ℓ_j = σ α_j`) span a `ℚ`-space of dimension `r < n`, there are `n − r` independent integer relations with `∏_i max_j \|m_{ij}\| A_j ≤ 4 √n (n D³ log²(eD))^{r/2} ∏ A_j` | `Matveev/Cited/MatveevRelations.lean`, `Matveev/SmallRelations.lean` |
| `LogSpace.le_norm_vec_sq` | The Euclidean norm of the vector of all the logarithms of `γ`, with `½ Im ℓ` added, is at least `(0.9/(D³(1 + log D)²))^{1/2}` if `ℓ ≠ 0` | `Matveev/LogSpace.lean` |
| `wLen_ringHom` | The same as `logHeight₁_ringHom` for weighted Euclidean lengths of vectors | `Matveev/Cited/HeightBaseChange.lean` |
| `logHeight₁_aeval_le` | Height of a polynomial value: `D h(P(x)) ≤ D log L(P) + Σ deg_i(P) D h(x_i)`, `P` over `ℤ` in several variables | `Matveev/PolynomialHeight.lean` |
| `kummer_sqrt_indep` | **Square roots in distinct classes** of `K^×/K^{×2}` are linearly independent over `K` (characteristic `0`) | `Matveev/Cited/Kummer.lean` |
| `matveev_lemma131`, `SiegelBV.siegel_indep` | **Siegel lemma of Bombieri–Vaaler type** over a number field, with weights and the discriminant: `‖p‖ ≤ √J \|Δ_K\|^{1/(2D)} (∏ q_j^{−1} ∏ max(q, ‖a_i‖))^{1/(J−I)}`, Euclidean lengths | `Matveev/Cited/MatveevSiegel.lean`, `Matveev/SiegelWeighted.lean` |
| `exists_ne_zero_int_vec_sum_eq_zero` | Siegel's lemma: integer unknowns, coefficients in `𝓞 K`, bounds by houses | `Matveev/Siegel.lean` |

## Analysis, geometry of numbers, elementary number theory

| Name | Statement | File |
|---|---|---|
| `rosser_schoenfeld_psi` | **Rosser–Schoenfeld**: `ψ(n) ≤ 1.03883 n` for all `n`, by kernel computation (no `native_decide`). Proved earlier in [teorth/IEANTN](https://github.com/teorth/IEANTN), from which the weights and the strategy come | `Matveev/Cited/RosserSchoenfeld.lean` |
| `LcmHasse.lcm_pow_mul_hasseDeriv` | `lcm(1, …, H)^m` clears the denominators of the `m`-th Hasse derivative of the generalized binomial polynomials, at integers | `Matveev/LcmHasse.lean` |
| `matveev_lemma81` | [M] Lemma 8.1: the previous item with the size `e^{1.03883 H m}` | `Matveev/Cited/MatveevLemma81.lean` |
| `SectionVolume.volume_mono_ray` | **Anderson's inequality for a box**: for `S` closed, convex, symmetric and `T` linear, `vol{w ∈ box : x − T w ∈ S}` does not decrease when `x` moves towards `0`. No Brunn–Minkowski | `Matveev/SectionVolume.lean` |
| `SectionVolume.volume_small_ge` | If `‖T‖ ≤ R` on a box, the part where `‖T‖ ≤ r` has at least `(r/R)^m` of the volume, `m` the dimension of the target | `Matveev/SectionVolume.lean` |
| `blichfeldt_count` | **Blichfeldt's theorem, counting form**, for lattices containing `ℤⁿ` | `Matveev/Cited/Blichfeldt.lean` |
| `matveev_prop192`, `Zero.main` | **Zero estimate** on `𝔾ₐ × 𝔾ₘⁿ` ([M] Prop. 19.2, from Wüstholz 1988): a polynomial of degrees `≤ L_i` that vanishes at the points `(x, ϑ^x)`, `x ≤ X`, to order `M` along a hyperplane of the Lie algebra gives an obstruction subgroup of small degrees (`Zero.main`), and then short integer vectors | `Matveev/Cited/MatveevProp192.lean`, `Matveev/ZeroMain.lean` |
| `ZeroShort.exists_short` | Short independent vectors in a lattice whose weighted maximal minors are bounded | `Matveev/ZeroShort.lean` |
| `ZeroShort.factorial_mul_det` | Cauchy–Binet without subsets: `ν! det(BᵀB) = Σ_f det(B_f)²` over all `f : Fin ν → ι` | `Matveev/ZeroShort.lean` |
| `SuccMinima.exists_minima` | **Minkowski's second theorem, packing form**: for a discrete group `Γ` of rank `k` in `ℝⁿ` and `B` open and convex, `tB` contains for large `t` a set of volume `≥ λ_1 ⋯ λ_k t^{n−k} vol B` in which no two points differ by an element of `Γ ∖ 0` | `Matveev/SuccMinima.lean` |
| `SmallKernel.small_kernel` | Small integer relations among `n` vectors of a Euclidean space, with the product of the sizes of `n − r` independent ones. No Cauchy–Binet, no volumes of sections | `Matveev/SmallKernel.lean` |
| `exists_int_vec_lt` | **Minkowski's theorem on linear forms**: if `0 < \|det A\| < ∏ c_i`, some `x ∈ ℤⁿ ∖ 0` has `\|(Ax)_i\| < c_i` | `Matveev/LinearForms.lean` |
| `CohenMacaulay.isWeaklyRegular_of_parameters` | **Systems of parameters are regular sequences**: `A` Noetherian local, `M` finite with some regular sequence of length `d`; if `𝔪` is the only prime containing `f_1, …, f_d` and the annihilator of `M`, then `f_1, …, f_d` is a regular sequence on `M`. Also `d ≤ dim A/𝔭` for `𝔭` associated to `M` | `Matveev/CohenMacaulay.lean` |
| `norm_det_le_prod` | **Hadamard's inequality** over `ℝ` or `ℂ`: `\|det A\| ≤ ∏ ‖row i‖` | `Matveev/KernelCompletion.lean` |
| `DiscHeight.norm_det_sq_le` | The same for row `i` bounded entrywise by `c_i`: `\|det A\|² ≤ n^n ∏ c_i²` | `Matveev/DiscHeight.lean` |
| `InterpFormula.circle_eq_sum` | Residue theorem for `F/W` on a circle, `F` entire and `W` a product of linear factors, with multiplicities | `Matveev/InterpFormula.lean` |
| `interp_bound`, `lemma161_small_circle` | [M] (16.1) and (16.3): interpolation bound with multiplicities at points in arithmetic progression | `Matveev/Cited/Interpolation.lean` |
| `norm_le_of_zeros` | Schwarz lemma with multiplicities: `\|f(c)\| ≤ M (r/R)^{Σ m_z}` | `Matveev/Schwarz.lean` |
| `natCast_le_analyticOrderAt_iff_iteratedDeriv` | Order of vanishing through iterated derivatives | `Matveev/OrderOfVanishing.lean` |
| `PackedCheck.check_sound` | Kernel-friendly check that `Σ a ⌊n/d⌋ ≥ 0`, and `≥ c` for `1 ≤ n < K`, over a whole period, with big-integer bit operations | `Matveev/PeriodCheck.lean`, `Matveev/PackedCheck.lean` |

## Matveev's theorem

| Name | Statement | File |
|---|---|---|
| `matveev` | **Matveev's theorem**, in the form of Bugeaud–Mignotte–Siksek, Theorem 9.4 | `Matveev/Statement.lean` |
| `matveev_real` | The real case with the sharper constant, `σα_i > 0` | `Matveev/Statement.lean` |
| `matveev_real_signed` | The same for real `σα_i ≠ 0` of any sign | `Matveev/StatementSigned.lean` |
| `matveev_additive` | **Corollary 2.3 of Matveev**, the additive form `Λ = Σ b_j ℓ_j`, any branches of the logarithms, constant `min(χ⁻¹(en/2)^χ 30^{n+3} n^{3.5}, 2^{6n+20})`; stated as in the Tau Ceti roadmap | `Matveev/AdditiveForm.lean` |
| `bakerWustholz` | **The Baker–Wüstholz theorem** (1993), as stated in [lean-eval](https://github.com/leanprover/lean-eval); deduced from Matveev's Theorem 2.2. Others proved it earlier (not public), see [`related-work.md`](related-work.md) | `Matveev/BakerWustholz.lean` |
| `matveev_rat`, `matveev_rat'` | Rational numbers: `\|∏ a_i^{b_i} − 1\| ≥ (2/3)(eB)^{−C}`, `C = (e/2) n^{4.5} 30^{n+3} ∏ max(1, log H(a_i))`; the second without `2/3` | `Matveev/Consequences.lean` |
| `unit_lower_bound` | The lower bound that bounds the solutions of the **unit equation** `αx + βy = 1`: `\|σ(γζ∏u_j^{e_j}) − 1\| ≥ (e max(1, \|e_j\|))^{−C}`; stated as the hypothesis of Tau Ceti's theorem | `Matveev/Consequences.lean` |
| `prime_lower_bound`, `two_pow_lower_bound` | The lower bounds behind gaps between **`S`-integers** and between **powers** (`a^m − b^n = k`), stated as the hypotheses of Tau Ceti's theorems | `Matveev/Consequences.lean` |
| `matveev_lower_bound_rat_const` | The additive form with a rational upper estimate for the constant; stated as in the Tau Ceti roadmap | `Matveev/Consequences.lean` |

They use no cited result since 2026-12-01.

## Using them

Add the repository to your `lakefile.toml`, and import only the file you need:

```toml
[[require]]
name = "Matveev"
git = "https://github.com/jcobosmeta/lean-matveev-theorem"
rev = "v0.2.0"
```

The project is pinned to Lean and Mathlib `v4.37.1`. To copy a single file instead, keep the
Apache 2.0 notice (see [`LICENSE`](../LICENSE)); `Matveev/RS12Weights.lean` has an additional one.
