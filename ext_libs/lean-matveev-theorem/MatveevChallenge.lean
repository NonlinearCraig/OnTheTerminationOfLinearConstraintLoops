module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matveev's theorem: the statement to audit

**The two `sorry`s in this file are deliberate.** This is the "Challenge" of a Challenge/Solution pair for
[Comparator](https://github.com/leanprover/comparator): it states the theorems and leaves the proofs blank.
`MatveevSolution.lean` has the same declarations with proofs, and Comparator checks that the two agree
(`comparator.json`). This file is not part of the library: nothing imports it, it is not a default build
target, and the audit (`MatveevAudit.lean`) does not cover it. The library itself has no `sorry`.

It imports only Mathlib, so nothing else in the repository has to be read to know what is claimed.

## The result

Let `α₁, …, αₙ` be nonzero elements of a number field `K` of degree `D`, embedded in `ℂ`, and let
`b₁, …, bₙ` be integers with `|bᵢ| ≤ B`. If `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1` is not `0`, then `|Λ|` is not too small:

`log |Λ| > −3 · 30^(n+4) · (n+1)^5.5 · D² (1 + log D) (1 + log (nB)) · A₁ ⋯ Aₙ`,

where `Aᵢ ≥ max {D h(αᵢ), |log αᵢ|, 0.16}` and `h` is the absolute logarithmic height. For a real embedding
and positive `αᵢ`, the constant is `1.4 · 30^(n+3) · n^4.5`, with `1 + log B` in place of `1 + log (nB)`.

The theorem is due to E. M. Matveev (*Izv. Math.* 64 (2000), 1217–1269, Corollary 2.3). The multiplicative
form stated here is Theorem 9.4 of Y. Bugeaud, M. Mignotte and S. Siksek (*Ann. of Math.* 163 (2006), 969–1018).

## Notation

* `σ : K →+* ℂ` (or `ℝ`) is the embedding. `Module.finrank ℚ K` is the degree `D = [K : ℚ]`.
* `Height.logHeight₁ x` is Mathlib's *relative* logarithmic height of `x ∈ K`, that is `D · h(x)` with `h` the
  absolute logarithmic height. So `logHeight₁ (α i) ≤ A i` is the usual `D h(αᵢ) ≤ Aᵢ`.
* `Complex.log` is the principal branch, with imaginary part in `(−π, π]`. `log` is the real logarithm.
* The exponents `b i` are integers and may be negative or `0`. Decimals such as `5.5` are exact real numbers.

## Differences from Bugeaud–Mignotte–Siksek

* `B` is any real number with `|bᵢ| ≤ B`; they take `B = max |bᵢ|`. The bound is weaker for larger `B`.
* In the real case we assume `σ αᵢ > 0`; they only assume that the field is real.
-/

@[expose] public section

open NumberField Height Real

namespace MatveevTheorem

/-- The constant `3 · 30^(n+4) · (n+1)^5.5` of the general (complex) case, a real number. -/
noncomputable def C (n : ℕ) : ℝ := 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ)

/-- The constant `1.4 · 30^(n+3) · n^4.5` of the real case, a real number. -/
noncomputable def CReal (n : ℕ) : ℝ := 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ)

/-- **Matveev's theorem** (general case).

Let `α₁, …, αₙ` (`n ≥ 1`) be nonzero elements of a number field `K` of degree `D`, embedded into `ℂ`
by `σ`, and `b₁, …, bₙ` integers with `|bᵢ| ≤ B`. Let `Aᵢ ≥ max {D h(αᵢ), |log σ(αᵢ)|, 0.16}`, with `h`
the absolute logarithmic height and `log` the principal branch. If `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0` then
`log |σ(Λ)| > −C(n) D² (1 + log D) (1 + log (n B)) A₁ ⋯ Aₙ`. -/
theorem matveev {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (σ (α i))‖ ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(C n * D ^ 2 * (1 + log D) * (1 + log (n * B)) * ∏ i, A i)
      < log ‖σ (∏ i, α i ^ b i) - 1‖ := by
  sorry

/-- **Matveev's theorem** (real case).

Same as `matveev`, for a real embedding `σ : K →+* ℝ` and `σ(αᵢ) > 0`, with the sharper constant
`CReal n` and `1 + log B` in place of `1 + log (n B)`. Only this one embedding has to be real, not all
the embeddings of `K`. -/
theorem matveev_real {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(CReal n * D ^ 2 * (1 + log D) * (1 + log B) * ∏ i, A i)
      < log |σ (∏ i, α i ^ b i) - 1| := by
  sorry

end MatveevTheorem
