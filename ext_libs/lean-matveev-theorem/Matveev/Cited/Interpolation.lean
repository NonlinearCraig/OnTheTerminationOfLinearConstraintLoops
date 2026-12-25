module

public import Matveev.Lemma161
public import Matveev.SmallCircle
public import Matveev.InterpFormula
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The interpolation formula (16.1) and [M] Lemma 16.1 (16.3) (both proved)

✅ **Formerly cited, now proved:** (16.1) in `Matveev/InterpFormula.lean` (2026-11-30) and (16.3) in
`Matveev/SmallCircle.lean` (2026-11-28).
E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §16 (p. 1250).

**(16.1)**, the classical Hermite interpolation formula (Cauchy's residue theorem). Let
`Q(z) = ∏_{x∈𝒳}(z − x)^{T+1}` and let `f` be analytic on a large enough disc. Then
`f = f₁ + f₂` with
`f₁(z) = (1/2πi)∫_{Γ(0,R)} (Q(z)/Q(ζ)) f(ζ) dζ/(ζ − z)` and
`f₂(z) = Σ_{x∈𝒳} Σ_{τ≤T} (f^{(τ)}(x)/(2πi τ!)) ∫_{Γ(x,r)} (Q(z)/Q(ζ))(ζ − x)^τ dζ/(ζ − z)`.

We prove the bound it gives (`interp_bound`). Suppose:
* `|Q(z)/Q(ζ)||f(ζ)| ≤ B₁` on `|ζ| = R`, and `|Q(z)/Q(ξ)| ≤ B₂` on the circles `|ξ − x| = r`;
* `|z| < R`, the discs `|ξ − x| ≤ r` lie inside `|ξ| < R`, `r ≤ δ/2`, and `|z − x| ≥ 2r`.

Then
`|f(z)| ≤ (R/(R − |z|)) B₁ + Σ_{x∈𝒳} Σ_{τ≤T} (|f^{(τ)}(x)|/τ!) r^τ B₂`.
(On `Γ(x, r)`, `|ζ − z| ≥ |z − x| − r ≥ r`, so each small integral is at most `r^τ B₂`.)

**[M] Lemma 16.1, (16.3)** (= [1] Lemma 9.1; `lemma161_small_circle`). Let `𝒳` be the symmetric
progression `c_k = (k − (X − 1)/2)δ`, `z ∈ ℝ ∖ 𝒳`, `z₀ = max(|z|, ½δX)` and
`r = ½ min(δ, min_x |z − x|)`. For `ζ` on a circle `|ζ − x| = r`:
`|P(z)/P(ζ)| ≤ (2ez₀/(δX))^X`; raised to the power `T + 1` this is (16.3). (16.2) is proved
(`norm_apP_le`).

Transcription notes.
* (16.3) was checked numerically for `X ≤ 15`, `δ ∈ {0.7, 1, 2}` and a grid of `z` (worst
  ratio `0.74`).
* (16.3) is now proved; [M] quotes it from [1] Lemma 9.1, which has a proof. The different proof in
  `Matveev/SmallCircle.lean` was found without [1] (blueprint `docs/blueprint/small-circle.md`).
* (16.1) is an external, classical result. The proof uses a residue theorem for `F/W`, `F` entire
  and `W` a product of linear factors (`InterpFormula.circle_eq_sum`).
-/

@[expose] public section

open Finset

namespace Matveev

/-- **The bound from the interpolation formula (16.1)** (proved in `Matveev/InterpFormula.lean`).
Here `Q = (apPc X δ)^{T+1}`. -/
theorem interp_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X T : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} {r R B₁ B₂ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ / 2) (hzR : ‖z‖ < R)
    (hdisc : ∀ k < X, |apPt X δ k| + r < R) (hz : ∀ k < X, 2 * r ≤ ‖z - (apPt X δ k : ℂ)‖)
    (hB₁ : ∀ ζ : ℂ, ‖ζ‖ = R →
      ‖apPc X δ z ^ (T + 1)‖ * ‖f ζ‖ ≤ B₁ * ‖apPc X δ ζ ^ (T + 1)‖)
    (hB₂ : ∀ k < X, ∀ ξ : ℂ, ‖ξ - (apPt X δ k : ℂ)‖ = r →
      ‖apPc X δ z ^ (T + 1)‖ ≤ B₂ * ‖apPc X δ ξ ^ (T + 1)‖) :
    ‖f z‖ ≤ R / (R - ‖z‖) * B₁ +
      ∑ k ∈ range X, ∑ τ ∈ range (T + 1),
        ‖iteratedDeriv τ f (apPt X δ k : ℂ)‖ / τ.factorial * r ^ τ * B₂ :=
  InterpFormula.interp_bound' hf X T hδ hr hrδ hzR hdisc hz hB₁ hB₂

/-- **[M] Lemma 16.1, (16.3)** (= [1] Lemma 9.1; proved in `Matveev/SmallCircle.lean`). -/
theorem lemma161_small_circle (X : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) {z : ℝ}
    (hz : ∀ k < X, z ≠ apPt X δ k) (k : ℕ) (hk : k < X) {ξ : ℂ}
    (hξ : ‖ξ - (apPt X δ k : ℂ)‖ =
      1 / 2 * min δ ((range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j|)) :
    ‖apPc X δ (z : ℂ)‖ ≤
      (2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X)) ^ X * ‖apPc X δ ξ‖ :=
  SmallCircle.small_circle X hX hδ hz k hk hξ

end Matveev
