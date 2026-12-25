module

public import Matveev.Statement

/-!
# Matveev's theorem: the solution to `MatveevChallenge.lean`

The declarations of `MatveevChallenge.lean`, with the same names and types, proved from the library:
`MatveevTheorem.matveev` is `Matveev.matveev`, and `MatveevTheorem.matveev_real` is `Matveev.matveev_real`
(`Matveev/Statement.lean`). Comparator checks that the statements agree (`comparator.json`). They have
their own namespace because this file imports the library, where the names in `Matveev` are taken.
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
  exact Matveev.matveev σ hn α hα b A hA B hB hΛ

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
  exact Matveev.matveev_real σ hn α hα b A hA B hB hΛ

end MatveevTheorem
