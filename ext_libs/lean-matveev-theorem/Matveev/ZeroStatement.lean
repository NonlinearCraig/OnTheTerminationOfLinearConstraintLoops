module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Definitions for the zero estimate

The constant `C(ν)`, the exponent box and the values `zeroVal` in the statement of [M] Proposition 19.2
(`Matveev/Cited/MatveevProp192.lean`).
-/

@[expose] public section

open Finset

namespace Matveev

/-- `C(ν) = 2^ν (2n/π)^{ν/2} (ν/2)! ν! binom(n, ν)^{1/2}` ([M] (19.9)), `(ν/2)! = Γ(ν/2 + 1)`. -/
noncomputable def C192 (n ν : ℕ) : ℝ :=
  2 ^ ν * (2 * n / Real.pi) ^ ((ν : ℝ) / 2) * Real.Gamma ((ν : ℝ) / 2 + 1) * ν.factorial *
    Real.sqrt (n.choose ν)

/-- The exponent box `k_i ≤ L'_i`, `i ∈ {0} ∪ ι` (`none` is the index `0`). -/
noncomputable def expBox {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Option ι → ℕ) :
    Finset (Option ι → ℕ) :=
  Fintype.piFinset fun i ↦ range (L i + 1)

/-- The value `∂₀^{μ₀}∏_{j≠j₀}∂_j^{μ_j} P(x, ϑ₁^x, …, ϑₙ^x)` for
`P = Σ_{k ∈ box} c_k Y₀^{k₀}∏_j Y_j^{k_j}` (see the module docstring). -/
noncomputable def zeroVal {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℤ) (j₀ : ι)
    (ϑ : ι → ℂ) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ) (x : ℕ) : ℂ :=
  ∑ k ∈ expBox L, c k * ((k none).descFactorial μ₀ : ℂ) * (x : ℂ) ^ (k none - μ₀) *
    (∏ j ∈ univ.erase j₀, (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) ^ μ j) *
    ∏ j, ϑ j ^ (x * k (some j))

end Matveev
