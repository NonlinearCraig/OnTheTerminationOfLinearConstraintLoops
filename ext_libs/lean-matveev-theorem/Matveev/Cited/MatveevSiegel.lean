module

public import Matveev.SiegelWeighted
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Siegel's lemma with weights ([M] Lemma 13.1 = [8] Theorem 3)

✅ **Formerly cited, now proved** (`Matveev/SiegelWeighted.lean`, 2026-11-30; blueprint
`docs/blueprint/siegel-131.md`). E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §13, Lemma 13.1
(pp. 1244–1245), which is [8] Theorem 3 (a Siegel lemma of Bombieri–Vaaler type with weights,
over a number field `K` of degree `D` with discriminant `Δ(K)`).

Let `a_i · p = 0` (`1 ≤ i ≤ I`) be a system of linear equations over `K` in `J > I` unknowns. Let
the weights be `q_j > 0`, `q = (q₁ ⋯ q_J)^{1/J}`, and let `𝒬'` be the reciprocal weights. Then
there is a solution `p ∈ K^J ∖ 0` with

`‖p‖_𝒬 ≤ γ (q^{−J} ∏_{i=1}^{I} max{q, ‖a_i‖_{𝒬'}})^{1/(J−I)}`,        (13.1)

and one may always take `γ = √J |Δ(K)|^{1/(2D)}` (13.2), whatever the rank of the system.

Transcription notes.
* Only weights trivial at the finite places and equal at all archimedean places are stated
  here: one `q_j` per unknown. That is the case [M] uses ((15.1)), and it is a special case of
  [M]'s lemma, so the statement is weaker than the source. Then [M]'s `q_j = (∏_σ q_{j,σ})^{1/D}`
  is our `q_j`.
* `‖p‖_𝒬` uses the weights `q_j^{−1}` (`‖p‖^{(σ)} = (Σ|p_j|²_σ q_j^{−2})^{1/2}`), and
  `‖a‖_{𝒬'}` uses `q_j`. With `q_j = q` constant, (13.1) is the usual
  `‖p‖ ≤ γ (∏ max{1, ‖a_i‖})^{1/(J−I)}`.
* `wLen` is the `D`-th power of [M]'s length, hence the exponents `1/D`.
* [M] Remark 13.1 drops the factor `0.5` of [8], which is needed only for `J > 68`.
* [8] (Matveev's earlier paper) is not available to us. [1] Lemma 6.1 (p. 740) quotes the same theorem
  with the better `γ = |Δ(K)|^{1/(2D)} max{1, ½√J}`. The statement above follows [M]'s own wording of Lemma 13.1 (transcribed from the page images,
  `docs/blueprint/pdf-transcriptions.md`).
-/

@[expose] public section

open NumberField Real

namespace Matveev

/-- ✅ **[M] Lemma 13.1 with (13.2)** (see the module docstring). -/
theorem matveev_lemma131 {K : Type*} [Field K] [NumberField K] {I J : Type*} [Fintype I]
    [Fintype J] (hIJ : Fintype.card I < Fintype.card J) (a : I → J → K) (q : J → ℝ)
    (hq : ∀ j, 0 < q j) :
    ∃ p : J → K, p ≠ 0 ∧ (∀ i, ∑ j, a i j * p j = 0) ∧
      wLen (fun j ↦ (q j)⁻¹) p ^ (1 / (Module.finrank ℚ K : ℝ)) ≤
        √(Fintype.card J : ℝ) * |(discr K : ℝ)| ^ (1 / (2 * (Module.finrank ℚ K : ℝ))) *
          ((∏ j, q j)⁻¹ * ∏ i, max ((∏ j, q j) ^ (1 / (Fintype.card J : ℝ)))
              (wLen q (a i) ^ (1 / (Module.finrank ℚ K : ℝ)))) ^
            (1 / ((Fintype.card J : ℝ) - Fintype.card I)) :=
  SiegelBV.siegel_weighted hIJ a q hq

end Matveev
