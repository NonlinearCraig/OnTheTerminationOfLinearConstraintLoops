# The formerly cited results: sources and proofs

Written 2026-11-30, after reading the sources below; updated 2026-12-01. **Only what is marked ✅ is
formalized.** Numerical claims are floating-point checks, not proofs.

## Sources

| Key | Paper | Read |
|---|---|---|
| [1] | E. M. Matveev, Izv. Math. 62:4 (1998), 723–772 (part I) | statements, proofs of Lemmas 5.1, 6.2, 9.1 |
| [8] | E. M. Matveev, *On linear and multiplicative relations*, Russian Acad. Sci. Sb. Math. 78:2 (1994), 411–425 (Mat. Sb. 184:4 (1993), 23–40) | pp. 412–423 |
| [5] | E. M. Matveev, *On the successive minima of the extended logarithmic height of algebraic numbers*, Sb. Math. 190:3 (1999), 407–425 | pp. 414–424 |
| [Z] | E. M. Matveev, *A relationship between the Mahler measure and the discriminant of algebraic numbers*, Math. Notes 59:3 (1996), 293–297 (Mat. Zametki 59:3, 415–420, in Russian) | pp. 415–419 |
| [11] | E. M. Matveev, *On algebraic numbers of small logarithmic height*, Moscow Univ. Press (1996), 90–98, in Russian | **not available** |
| [19] | G. Wüstholz, *A new approach to Baker's theorem on linear forms in logarithms III* (1988) | **not available** |

**Agreement with our statements.** [5] Theorem 6.2 (p. 418) is [M] Prop. 5.1. [8] Theorem 2 (p. 413) is [M]
Lemma 4.3, inequality (4.1). [8] Theorem 3 (p. 417) is [M] Lemma 13.1, with the weights, for any rank. No
discrepancy was found. [M] (remark at the end of §22, p. 1268) points out that Theorems 4 and 6 of [8] are
wrong: a factor, the volume of the unit ball, was overlooked. We use neither.

[8] proves Theorem 3 from Minkowski's theorem, by the volumes of the kernel lattice and of a ball. Our proof
(`siegel-131.md`) was found without it and uses the same ideals and Hadamard's inequality, but
Minkowski's theorem on linear forms instead.

## ✅ `matveev_53`: `1/max{D h(α), |ℓ|} ≤ 1.5 D ln(eD)`

**Proved 2026-11-30**: `MahlerDet.lean` (step 3 and 4), `SmallDegree.lean` (degrees 2–4), `MahlerBound.lean` (the
rest). [M] takes it from [11], which we do not have. The proof, with the determinant of [Z] (formula (7), there used for
Theorem 2; the method is due to Dobrowolski and Cantor–Straus):

1. *`α` a root of unity* of order `N`: `|ℓ| ≥ 2π/N` and `φ(N) ≤ D`. Since `N/φ(N) ≤ ω(N) + 1`, this is
   elementary. Numerically the bound holds with a factor 4.7.
2. *`α` not integral, or `1/α` not integral:* `D h(α) ≥ ln 2`.
3. *Otherwise* let `d = deg α ≥ 2` and `M = M(α)`, so `D h(α) = (D/d) ln M`. For a prime `p` with
   `deg α^p = d`, the squared Vandermonde determinant of the `2d` numbers `α_i, α_i^p` is a nonzero integer
   divisible by `Δ² p^{2d}`, with `Δ = |disc ℚ(α)|`, and Hadamard bounds it by
   `(2d)^{2d} M^{2(2d−1)(p+1)}`. So
   `ln M ≥ (d ln(p/(2d)) + ln Δ)/((2d − 1)(p + 1))`.
4. *Choice of `p`.* If `p > d + 1` then `deg α^p = d`. Otherwise `X^p − α^p` is reducible over `ℚ(α^p)`
   (its degree `p` exceeds `d`), so `α = ζγ` with `γ ∈ ℚ(α^p)` and a primitive `p`-th root of unity
   `ζ ∈ ℚ(α)`, and `p − 1 ≤ d`. Bertrand's postulate gives a prime `d + 1 < p ≤ 2d + 2`. This avoids
   the reduction to the set `Ω` in [Z].
5. *Discriminant.* Minkowski's bound `Δ ≥ (d^d/d!)² (π/4)^d` is in Mathlib (`NumberField.abs_discr_ge'`).

6. *The determinant.* In the basis `1, …, X^{d−1}, f, X f, …, X^{d−1} f` (`f` the minimal polynomial) the matrix
   is block triangular, with blocks `σ(x^i)` and `σ(f(x^p) x^{pi})`. Both are bounded below by
   `discr_mul_absNorm_sq_le` (`DiscHeight.lean`), with the ideals `(1)` and `(p)`, since `p ∣ f(x^p)`.
7. *Numerics.* For `d ≥ 7` and every `d + 2 ≤ p ≤ 2d + 2` (`numeric`); `p = 11` for `d = 5, 6`.
8. *`d = 2, 3, 4`.* The determinant method is too weak there (it gives 0.47, 0.71 and 0.86 of the bound).
   Pad the conjugates with `1`s to four numbers. Their elementary symmetric functions are integers with
   `|e₁| ≤ 4`, `|e₂| ≤ 6`, `|e₃| ≤ 4`, `e₄ = ±1`, and their power sums satisfy
   `|t_k − (4 − d)| ≤ d − 1 + M^k`. The kernel checks for each of the 2106 polynomials that either some `t_k`
   (`k ≤ 8`, or `16` for `d = 2`) violates the bound, or `t_{k+120} = t_k`. In the second case `x^120 = 1` by
   Vandermonde. (With `k ≤ 6` the check fails, as it should.)

## ✅ `matveev_prop51_index`: (5.1)

**Proved 2026-12-01**: `FracLattice.lean` (step 1) and `IndexBound.lean` (the rest). [5] proves a sharper result
(§§7–9); we use its ingredients with other parameters. Let `n` be the number of logarithms, `s = κ`,
`T = 4 + n + ln D`.

1. *Lattice.* `z ∈ ℂ` of bounded modulus with `exp z = σγ`, `γ ∈ K` of bounded height, are finite in number
   (Northcott's theorem, in Mathlib). Applied to the integer vectors nearest to the multiples of a vector, this shows
   that `ℤ`-independent logarithms are `ℝ`-independent in the extended logarithmic space. Applied to
   the unit cube, it shows that the index `N` is finite.
2. *Interpolation determinant* ([5] Lemma 7.2, after Laurent): `interp_det` in `InterpDet.lean`. The proof: the
   squared determinant of `γ_j^{m − (J − 1)/2}`, the product formula, Hadamard, and the maximum principle for a function of
   one variable that vanishes to order `J(J − 1)/2` at `0`.
3. *Points.* `blichfeldt_count` and the section volume `matveev1_lemma51`, for the box `|w_j| ≤ 1/(2A_j)` and
   `|Σ w_j ℓ_j| ≤ Y = 2 exp(−(1 + n/(2s) + 1/s))`, give at least `N (2Y/n)^s/∏ A_j` points of a translate of `𝓜ₙ`. They
   belong to distinct numbers of `K`, by 1. With `R = 2/Y` in `interp_det`, their number `J` satisfies
   `J − 1 ≤ D ln J + n/2 + s`, hence `J < 1.4 D T`.
4. *Numerics.* `ξ₀(n) (2Y/n)^s` equals `4e^{−2}(3.1 e^{−1/2})^n` for `s = 1` and `8e^{−3}(3.1 e^{−1/2})^n` for `s = 2`. Both
   are at least `1.4` for `n ≥ 2`. No computer check is needed, because (5.1) is weaker than
   the theorem of [5].
5. *Non-real logarithms at a real place.* (5.1) does not assume that the `ℓ_j` are real when `κ = 1`, but the section
   volume does. The imaginary parts then lie in `πℤ`. Use the real parts in 3, and sort the points by
   `Im Σ w_j ℓ_j`, which takes at most `⌊n/π⌋ + 1 ≤ n/2` values. There is room for this factor in 4.
6. *`n = 1`*: apply `matveev_53` to a nonzero `l ∈ 𝓜₁` with `|l|` close to `1/N` or smaller, from Blichfeldt.

The step of 5 was added while formalizing. We have not checked how [5] treats that case.

## ✅ `matveev_small_relations`: (21.5)

**Proved 2026-12-01**: `SuccMinima.lean`, `SmallKernel.lean`, `LogSpace.lean`, `SmallRelations.lean`. [8] Theorem 2
(pp. 413–415) uses Minkowski's second theorem for the lattice of relations, the Cauchy–Binet formula, and Vaaler's
theorem that central sections of a cube of volume 1 have volume at least 1. The proof here is different, and uses
neither of the last two. It was worked out while formalizing. We did not search for earlier appearances of it.

Let `n` be the number of logarithms, `r` their rank, `k = n − r`, `R = D³ ln²(eD)`, and `Γ ⊂ ℤⁿ` the group of the relations.

1. *Norm.* Give `α_j` the vector `u_j` of its logarithms at all places, with `½ Im ℓ_j` added ([M] (5.4) has `Im ℓ_j`). Then
   `‖u_j‖² ≤ (9/4) A_j²`, and `‖Σ x_j u_j‖² ≥ 0.9/R` for `x ∈ ℤⁿ ∖ Γ`. For a unit `γ = ∏ α_j^{x_j}` this is Cauchy–Schwarz
   and (5.3). If `γ` is not a unit, a logarithm at a finite place is at least `ln 2`, and
   the product formula gives a second term. If `γ` is a root of unity, only the last coordinate is not `0`.
2. *Packing.* Let `B` be the part of the box `|y_j| < 1/(2A_j)` where `‖Σ y_j u_j‖ < ε`. Two points of `tB` that
   differ by `m ∈ Γ` satisfy `max_j |m_j| A_j < t`. Let `λ_1 ≤ … ≤ λ_k` be the minima of `Γ` for this norm. Start with a
   small `t` and the set `tB`, no two points of which differ by an element of `Γ ∖ 0`. Enlarge `t`. Between `λ_i` and `λ_{i+1}` the
   differences in `Γ` lie in the span `V` of the first `i` minimal points. Expand the set transversally to `V`, and translate it
   parallel to `V`, fibre by fibre, so that it stays in `tB` (`shear_step`). For large `t` this gives a set
   of volume at least `λ_1 ⋯ λ_k t^r vol B`. (With `k = n` this is Minkowski's second theorem.)
3. *Volume of `B`.* On the box, `‖Σ y_j u_j‖²` has mean `Σ ‖u_j‖²/(12A_j²) ≤ 3n/16`. By Chebyshev's inequality
   `vol B ≥ (1 − 3n/(16ε²))/∏ A_j`. This replaces Vaaler's theorem.
4. *Upper bound.* By Blichfeldt, the set of 2 contains at least as many points, congruent modulo `ℤⁿ`, as its volume. Their
   images `Σ y_j u_j` are `√(0.9/R)`-separated, in a ball of radius `tε` of a space of dimension at most `r`. Their
   number is at most `(1 + 2tε/δ)^r`. This replaces the determinant of `Γ`.
5. *Numerics.* `t → ∞` and `ε² = (3n/16)(r + 2)/r` give `∏ λ_i ≤ ½(r + 2)((5/6)(1 + 2/r) n R)^{r/2} ∏ A_j`, and
   `½(r + 2)((5/6)(1 + 2/r))^{r/2} ≤ 4√n`, by `(1 + 2/r)^r ≤ e²` and Bernoulli's inequality for `(6/5)^r`.

The factor `½` in 1 is needed for `D = 1` only: with `Im ℓ_j` the numerics would fail for large `r`.

## ✅ `matveev_prop192`: the zero estimate

**Proved 2026-12-01**: see [`zero-estimate.md`](zero-estimate.md). Earlier notes, from before: Baker and Wüstholz, *Logarithmic Forms and Diophantine Geometry* (Cambridge, 2007), have a chapter on
multiplicity estimates (Ch. 5; §5.6 on subgroups of the torus). Only its front matter was seen. [1] avoids a zero estimate, but only under the Kummer condition and with an extra factor
`ln Ω′`. [19] is needed, or another source for the multiplicity estimate on `𝔾ₐ × 𝔾ₘⁿ`.

## Suggested order

1. ✅ Lemma 7.2 of [5].
2. ✅ `matveev_53`.
3. ✅ `matveev_prop51_index`, from 1, 2 and what was already proved.
4. ✅ `matveev_small_relations`.
5. ✅ `matveev_prop192` (`zero-estimate.md`).
