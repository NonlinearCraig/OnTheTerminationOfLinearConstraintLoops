module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Order of vanishing via iterated derivatives

Bridge between "all derivatives of `f` up to order `n` vanish at `z`" and the analytic order of
vanishing `analyticOrderAt f z`, in the form consumed by the Schwarz lemma in
`Matveev/Schwarz.lean` (hypotheses `(m z : ℕ∞) ≤ analyticOrderAt f z`).

These are thin wrappers around Mathlib's
`natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero` (in `Mathlib.Analysis.Analytic.Order`),
specialised to `f : ℂ → ℂ`, together with corollaries for entire functions.
-/

@[expose] public section

namespace Matveev

/-- For `f` analytic at `z`, `n ≤ ord_z f` iff the iterated derivatives of order `< n` vanish
at `z`. -/
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf

/-- If `f` is analytic at `z` and `iteratedDeriv k f z = 0` for all `k < n`, then
`n ≤ ord_z f`. -/
theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h

/-- Version of `natCast_le_analyticOrderAt_iff_iteratedDeriv` for entire functions. -/
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n

/-- For an entire function `f`, if `iteratedDeriv k f z = 0` for all `k < n`, then
`n ≤ ord_z f`. -/
theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h

/-- Set-wise form tailored to the Schwarz lemma: if `f` is entire and, at every point `z ∈ s`,
all iterated derivatives of order `< m z` vanish, then `(m z : ℕ∞) ≤ ord_z f` on `s`. -/
theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)

end Matveev
