module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Matveev.MahlerBound

/-!
# A lower bound for a single logarithm ([M] (5.3))

✅ **Formerly cited, now proved** (`Matveev/MahlerBound.lean`, 2026-11-30, by another method: see
`docs/blueprint/remaining.md`). E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §5, Proposition 5.2
(= [11]: Matveev 1996, Corollary 4) and its rewritten form (5.3) (p. 1228). Prop. 5.2: for
`α ∈ K*` of degree `d > 1`, `max{d h(α), |ln α|} ≥ 8/(9 d ln(2.2 d))`. [M] rewrites it as

`1/A_j ≤ 1.5 D ln(eD)`        (5.3)

for `A_j ≥ max{D h(α_j), |ln α_j|}`, "also for `D = 1`".

Transcription notes.
* `D h = logHeight₁` (Mathlib), and `D h(α) ≥ d h(α)` since `d ∣ D`. Also
  `(9/8) d ln(2.2 d) ≤ 1.5 D ln(eD)` for `1 ≤ d ≤ D`. A non-principal logarithm is longer
  than the principal one, so the bound holds for any `ℓ` with `e^ℓ = σα`.
* `d = 1` (`α ∈ ℚ`): if `α = ±1`, then `ℓ ∈ iπℤ ∖ 0` gives `|ℓ| ≥ π`; otherwise
  `D h(α) ≥ ln 2 > 2/3`. We assume `ℓ ≠ 0` (this excludes `α = 1` with `ℓ = 0`).
* The formulas are as transcribed from the page image in `docs/blueprint/pdf-transcriptions.md`
  (§5).
-/

@[expose] public section

open NumberField Height Real

namespace Matveev

/-- ✅ **[M] (5.3)** (see the module docstring): `1/max{D h(α), |ℓ|} ≤ 1.5 D ln(eD)` for a
nonzero logarithm `ℓ` of `σα`. -/
theorem matveev_53 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (x : K) (ℓ : ℂ)
    (hℓ : Complex.exp ℓ = σ x) (hℓ0 : ℓ ≠ 0) :
    1 / max (logHeight₁ x) ‖ℓ‖ ≤
      1.5 * Module.finrank ℚ K * log (exp 1 * Module.finrank ℚ K) :=
  MahlerBound.one_div_max_le σ x ℓ hℓ hℓ0

end Matveev
