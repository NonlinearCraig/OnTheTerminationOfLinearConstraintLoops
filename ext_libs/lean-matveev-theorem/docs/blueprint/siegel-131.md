# The Siegel lemma with weights ([M] Lemma 13.1 with (13.2))

✅ Proved 2026-11-30: `matveev_lemma131` (`Matveev/Cited/MatveevSiegel.lean`), with the standard axioms
only. Files: `LinearForms.lean`, `KernelCompletion.lean`, `SiegelPlaces.lean`, `SiegelBV.lean`,
`SiegelWeighted.lean`.

## Where the proof comes from

It is a Siegel lemma of Bombieri–Vaaler type (E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent.
Math. **73** (1983)). [M] cites [8] (Matveev 1993, Theorem 3) for it. When the proof was written we had neither [8] nor
Bombieri–Vaaler (*[8] has been read since*, see `remaining.md`). The proof below was worked out here. Its ingredients are classical (Minkowski's theorem
on linear forms, Hadamard's inequality), and no novelty is claimed. Compared with what we know of
Bombieri–Vaaler, it uses Euclidean lengths at every infinite place, so that cube slicing (Vaaler's
inequality) is not needed, and only the first minimum. *Added 2026-11-30:* [1] Lemma 6.1 (p. 740)
quotes [8] Theorem 3 with the better constant `max{1, ½√J}` in place of `√J`, with the weights, and
without assuming independent rows (Remark 6.1). It gives no proof.

Only the case that [M] uses is proved, as in the cited statement: weights trivial at the finite
places and equal at all infinite places.

## Notation

`K` has degree `D`, `s` complex places, `𝓞 = 𝓞_K`, weights `q_j > 0`, `g = (∏ q_j)^{1/J}`. There are `I`
rows `a_i` and `J > I` unknowns; `M = J − I`. For integral `a`, the `D`-th power of the length is
`wLen q a = N((a_1, …, a_J))^{−1} ∏_σ (Σ_j |σ(a_j) q_j|²)^{1/2}` (`wLen_eq`).

## Independent integral rows (`exists_solution`)

**Claim.** If `|Δ|^{M/2} (∏ q_j)^{−D} ∏_i wLen q a_i < t^{DM}`, there is `p ∈ 𝓞^J ∖ 0` with `a_i · p = 0` for
all `i` and `Σ_j |σ(p_j)/q_j|² ≤ M t²` at every embedding `σ`.

1. *Kernel.* At each `σ` let `A_σ = (σ(a_{ij}) q_j)`. Choose vectors `E_{σ,1}, …, E_{σ,M}` such that the
   conjugates form an orthonormal basis of `ker A_σ` (`exists_completion`), real at real places and
   conjugate at conjugate embeddings (`exists_efam`). Let `Ψ_σ` be the square matrix with rows `A_σ` and
   `E_σ`. By Hadamard, `|det Ψ_σ| ≤ ∏_i ‖row i of A_σ‖` (`norm_det_le_prod`).
2. *Linear forms* in the `D·J` integral coordinates of `p`:
   * for each row, the `D` coordinates of `a_i · p` in a `ℤ`-basis of the ideal `𝔞_i = (a_{i1}, …, a_{iJ})`.
     They are integers;
   * for each `m ≤ M`, the `D` real coordinates (real and imaginary parts) of the numbers
     `c_σ = Σ_j E_{σ,m,j} σ(p_j)/q_j`.
3. *Determinant.* The matrix is a product of three block diagonal matrices: from integral coordinates to
   embeddings (`√|Δ|` for each unknown); `Ψ_σ diag(1/q_j)` at each `σ`; and from embeddings back to
   coordinates in `𝔞_i` (`(√|Δ| N(𝔞_i))^{−1}` for each row) or to real coordinates (`2^{−s}` for each `m`).
   So its absolute value is at most `2^{−sM} |Δ|^{M/2} (∏ q_j)^{−D} ∏_i wLen q a_i`.
4. *Minkowski* (`exists_int_vec_lt`), with the bounds `1` for the first kind, and `t` at real and `t/√2` at
   complex places for the second kind. The product of the bounds is `2^{−sM} t^{DM}`. The integers of the
   first kind are smaller than `1`, so they vanish and `a_i · p = 0`. Then `p/q` lies in the kernel, so
   its Euclidean length at `σ` is `(Σ_m |c_σ|²)^{1/2} ≤ √M t`.

## The general case

* `siegel_indep`: scaling a row does not change its length, so rows over `K` may be taken integral. With
  `r₀ = |Δ|^{1/(2D)} (∏ q_j^{−1} ∏ ‖a_i‖)^{1/M}` take `t = √(J/M) r₀`. Since `I ≥ 1`, `M < J` and `t > r₀`, so
  the strict inequality holds without a limiting argument, and `√M t = √J r₀` is the bound in (13.2).
* `siegel_weighted`: keep a maximal independent set of rows. With `c_i = max(g, ‖a_i‖)/g ≥ 1` the bound
  is `√J |Δ|^{1/(2D)} g^{−1} (∏ c_i)^{1/(J−I)}`, and dropping rows lowers both the product and the
  exponent. If all rows vanish, the coordinate vector with the largest weight works.
