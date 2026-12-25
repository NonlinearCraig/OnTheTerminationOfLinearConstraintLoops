module

public import Matveev.ZeroTestS
public import Matveev.Extrap

/-!
# The bound `|f_s(z)| + |Δ₀(z)| ≤ S_σ c Y` ([M] (17.5), (17.7))

Blueprint M6c4e, item 7c (analysis). Let the nodes `apPt X δ k` (`k < X`) be integers at which
`Φ_s(x, m̃') = 0` for `‖m̃'‖ ≤ M`, let `‖m̃‖ + T ≤ M ≤ M₀`, let `z` be real and off the nodes, and
let `|z|, ½δX ≤ z₀ < R = R_{s,ν}`. With `S_σ = Σ_u |σp_u|q_u⁻¹`, `d = 2^{−s}L/η` and
`N = X(T + 1)`, `extrap_bound` gives (`Hyp.fS_add_delta0_le`):

`|f_s(z)| + |Δ₀(z)| ≤ S_σ c (Y₁ + Y₂ + Y₃)`, where
* `Y₁ = R/(R − z₀)(z₀/R)^N e^{Rρ}` (the circle, `ρ = d + (L/a_{j₀})|Λ|`);
* `Y₂ = N(T + 1)e^{z₀d}e^{d} errX(z₀)(2ez₀/(δX))^N` (the jets at the nodes);
* `Y₃ = e^{z₀d} errX(z₀)` (the substitution error at `z`).
The error terms are taken at `|x| ≤ z₀`, not at `R` (see `m6c.md`, 7c).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- `errX` is monotone in `|x|`. -/
lemma Hyp.errX_le (hA : A.Hyp a) (s : ℕ) {x t : ℝ} (h : |x| ≤ t) :
    A.errX a s x ≤ A.errX a s t := by
  have ht : |x| ≤ |t| := h.trans (le_abs_self t)
  have hL := A.hP.L_nonneg
  have ha := hA.ha A.j₀
  have hk : 0 ≤ A.P.L / a A.j₀ * ‖A.Lam‖ := by positivity
  have hd : 0 ≤ 2 * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)) := by
    have : 0 < A.P.eta := by unfold MData.eta etaP; positivity
    positivity
  unfold errX
  have h1 : |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ ≤ |t| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right ht hk
  have h0 : 0 ≤ |x| * (A.P.L / a A.j₀) * ‖A.Lam‖ := by positivity
  gcongr

/-- `|e^{x v_s·ℓ}| ≤ e^{|x|d}`. -/
lemma Hyp.norm_exp_dot_vs_le (hA : A.Hyp a) (s : ℕ) (x : ℝ) :
    ‖Complex.exp (A.dot (A.vs s) * x)‖ ≤ exp (|x| * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hA.norm_dot_vs_le s) (abs_nonneg _)

set_option maxHeartbeats 1000000 in -- a long assembly of the three terms
/-- **`|f_s(z)| + |Δ₀(z)| ≤ S_σ c (Y₁ + Y₂ + Y₃)`** (see the module docstring). -/
theorem Hyp.fS_add_delta0_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (M : ℕ) (hM : M ≤ A.P.M0) (X T : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hnodes : ∀ k < X, ∃ x : ℤ, (x : ℝ) = apPt X δ k ∧
      ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0)
    (m : ι → ℕ) (hmT : ∑ j, m j + T ≤ M) {z z₀ : ℝ} (hzn : ∀ k < X, z ≠ apPt X δ k)
    (hzz : |z| ≤ z₀) (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) (hR : z₀ < ρ) :
    ‖A.fS s m z‖ + ‖A.delta0 s m z‖ ≤
      (∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm *
        (ρ / (ρ - z₀) * ((z₀ / ρ) ^ (X * (T + 1)) *
            exp (ρ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) +
              A.P.L / a A.j₀ * ‖A.Lam‖))) +
          X * (T + 1) * ((T + 1) * (exp (z₀ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) *
            exp (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)) * A.errX a s z₀) *
            (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) +
          exp (z₀ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta))) * A.errX a s z₀) := by
  set S := ∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ with hS
  set d := ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) with hd
  set ρe := d + A.P.L / a A.j₀ * ‖A.Lam‖ with hρe
  set R := ρ with hRdef
  have hS0 : 0 ≤ S := sum_nonneg fun u _ ↦ by
    have := exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))); unfold MData.qw; positivity
  have hc := A.cTerm_pos
  have hz₀0 : 0 ≤ z₀ := (abs_nonneg z).trans hzz
  have hm : ∑ j, m j ≤ A.P.M0 := by omega
  have hd0 : 0 ≤ d := by
    have := A.hP.L_nonneg
    have : 0 < A.P.eta := by unfold MData.eta etaP; positivity
    positivity
  have hE0 : 0 ≤ A.errX a s z₀ := by
    have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
  -- the circle
  have hB : ∀ ζ : ℂ, ‖ζ‖ = R → ‖A.fS s m ζ‖ ≤ S * A.cTerm * exp (R * ρe) := by
    intro ζ hζ
    have h := hA.norm_fS_le hρ m hm ζ hζ.le
    rwa [hζ] at h
  -- the jets at the nodes
  have hjet : ∀ k < X, ∀ τ ≤ T, ‖iteratedDeriv τ (A.fS s m) (apPt X δ k : ℂ)‖ /
      τ.factorial ≤ S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) := by
    intro k hk τ hτ
    obtain ⟨x, hxk, hΦ⟩ := hnodes k hk
    have hxa : |(x : ℝ)| ≤ z₀ := by
      rw [hxk]
      have := abs_apPt_le X hδ hk
      have : ((X : ℝ) - 1) / 2 * δ ≤ (X : ℝ) / 2 * δ := by nlinarith
      linarith
    have hxR : ‖((x : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hpsi : ∀ i ≤ τ, ‖iteratedDeriv i (A.psi s m) ((x : ℝ) : ℂ)‖ / i.factorial ≤
        (T + 1) * (S * A.cTerm * A.errX a s z₀) := by
      intro i hi
      have h := hA.norm_jet_psi_le hρ x hxR M hM hΦ m i (by omega)
      have hxc : ((x : ℂ)) = ((x : ℝ) : ℂ) := by push_cast; rfl
      rw [hxc, norm_div, Complex.norm_natCast] at h
      refine h.trans ?_
      have hi1 : ((i : ℝ) + 1) ≤ (T + 1) := by
        have : (i : ℝ) ≤ T := by exact_mod_cast hi.trans hτ
        linarith
      have hEX := hA.errX_le s hxa
      have h0 : 0 ≤ S * A.cTerm * A.errX a s x := by
        have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
      calc ((i : ℝ) + 1) * (S * A.cTerm * A.errX a s x)
          ≤ (T + 1) * (S * A.cTerm * A.errX a s x) := mul_le_mul_of_nonneg_right hi1 h0
        _ ≤ (T + 1) * (S * A.cTerm * A.errX a s z₀) := by gcongr
    have h := A.norm_jet_fS_le s m ((x : ℝ) : ℂ) τ hpsi
    rw [← hxk]
    refine h.trans ?_
    have h1 : ‖Complex.exp (A.dot (A.vs s) * ((x : ℝ) : ℂ))‖ ≤ exp (z₀ * d) :=
      (hA.norm_exp_dot_vs_le s x).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxa hd0))
    have h2 : Real.exp ‖A.dot (A.vs s)‖ ≤ exp d := exp_le_exp.mpr (hA.norm_dot_vs_le s)
    have h3 : 0 ≤ (T + 1) * (S * A.cTerm * A.errX a s z₀) := by positivity
    calc ‖Complex.exp (A.dot (A.vs s) * ((x : ℝ) : ℂ))‖ * Real.exp ‖A.dot (A.vs s)‖ *
          ((T + 1) * (S * A.cTerm * A.errX a s z₀))
        ≤ exp (z₀ * d) * exp d * ((T + 1) * (S * A.cTerm * A.errX a s z₀)) := by gcongr
      _ = S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) := by ring
  -- interpolation
  have hf := extrap_bound (A.differentiable_fS s m) X T hX hδ hδ2 hzn hzz hz₀ hR hB hjet
  -- the substitution error at `z`
  have hzR : |z| ≤ R := by linarith
  have hD := hA.norm_delta0_le hρ m hm z hzR
  have hD' : ‖A.delta0 s m z‖ ≤ S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by
    refine hD.trans ?_
    have h1 : ‖Complex.exp (A.dot (A.vs s) * z)‖ ≤ exp (z₀ * d) :=
      (hA.norm_exp_dot_vs_le s z).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzz hd0))
    have hEX := hA.errX_le s hzz
    have h0 : 0 ≤ S * A.cTerm * A.errX a s z := by
      have := A.hP.L_nonneg; have := hA.ha A.j₀; unfold errX; positivity
    calc ‖Complex.exp (A.dot (A.vs s) * z)‖ * (S * A.cTerm * A.errX a s z)
        ≤ exp (z₀ * d) * (S * A.cTerm * A.errX a s z₀) := by gcongr
      _ = S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by ring
  have e : S * A.cTerm * (R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * exp (R * ρe)) +
      X * (T + 1) * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) *
        (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) + exp (z₀ * d) * A.errX a s z₀) =
      R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * (S * A.cTerm * exp (R * ρe))) +
        X * (T + 1) * (S * A.cTerm * ((T + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀)) *
          (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) +
        S * A.cTerm * (exp (z₀ * d) * A.errX a s z₀) := by ring
  rw [e]
  linarith

end AuxSetup

end Matveev
