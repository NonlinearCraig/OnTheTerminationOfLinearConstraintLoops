module

public import Matveev.ExpBounds
public import Matveev.PolyBoundC

/-!
# The values of `f_s` for `|ζ| ≤ R_{s,ν}` ([M] (15.5), (17.7))

Blueprint M6c4e, item 4. Under `AuxSetup.Hyp`, for `s ≤ S`, `ν + 1 ≤ n`, `‖m̃‖ ≤ M₀` and
`|ζ| ≤ R_{s,ν}`:
* per term (`norm_Kc_qpol_le`):
  `|K_u||Δ^{[m₀]}(2^{S−s}ζ, l₀, H)| ≤ |σp_u| q_u⁻¹ · 0.01e^G · 1.6e^{0.4ε₁G}e^G`, from
  `binom_jet` (with `t = 0`) and `poly_bound_R`;
* the sum (`norm_fS_le`):
  `|f_s(ζ)| ≤ (Σ_u |σp_u| q_u⁻¹) · 0.01e^G · 1.6e^{0.4ε₁G}e^G · e^{|ζ|ρ}`, with
  `ρ = 2^{−s}L/η + (L/a_{j₀})|Λ|` from `norm_expo_le`;
* Cauchy–Schwarz (`sum_le_sqrt_card_mul`): `Σ_u t_u ≤ √J (Σ_u t_u²)^{1/2}`, which turns the sum
  into the weighted length of `p` at `σ`.
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- Cauchy–Schwarz with the constant vector: `Σ_u t_u ≤ √|U| √(Σ_u t_u²)`. -/
lemma sum_le_sqrt_card_mul {U : Type*} [Fintype U] (t : U → ℝ) :
    ∑ u, t u ≤ √(Fintype.card U : ℝ) * √(∑ u, t u ^ 2) := by
  rw [← sqrt_mul (Nat.cast_nonneg _)]
  refine le_sqrt_of_sq_le ?_
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : U ↦ (1 : ℝ)) t
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  exact h2

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- The constant of the per-term bound: `0.01e^G · 1.6e^{0.4ε₁G}e^G`. -/
noncomputable def cTerm (A : AuxSetup K ι) : ℝ :=
  0.01 * exp A.P.G * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G)

lemma cTerm_pos (A : AuxSetup K ι) : 0 < A.cTerm := by unfold cTerm; positivity

/-- **Per term**: `|K_u||Δ^{[m₀]}(2^{S−s}ζ, l₀, H)| ≤ |σp_u| q_u⁻¹ c` for `|ζ| ≤ R_{s,ν}`. -/
theorem Hyp.norm_Kc_qpol_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z : ℂ)
    (hz : ‖z‖ ≤ ρ) :
    ‖A.Kc s m u‖ * ‖(A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z)‖ ≤
      ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * A.cTerm := by
  classical
  have hq0 : 0 < A.P.qw u := exp_pos _
  have hR : 0 ≤ ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * A.cTerm := by
    have := A.cTerm_pos; positivity
  unfold Kc
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte]
    -- the binomial part
    have hB := hA.binom_jet s m 0 (by simpa using hm) u.2 h le_rfl
      (by have := A.hP.n_ge; have := A.hP.L_nonneg; have := A.hP.hB
          exact mul_nonneg (by linarith) (by positivity))
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hB
    -- the polynomial part
    have hpoly := A.hP.poly_bound_rho A.hP.one_le_H hρ z hz (m A.j₀) u.1
      (Nat.lt_succ_iff.mp u.1.2)
    have h1 : 1 ≤ (1 + (2 : ℝ) ^ (A.P.S - s)) ^ m A.j₀ := one_le_pow₀ (by
      have : (0 : ℝ) ≤ 2 ^ (A.P.S - s) := by positivity
      linarith)
    have hqe : A.P.qw u = exp (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ))) := rfl
    set hn := ‖(A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z)‖ with hhn
    have hn0 : 0 ≤ hn := norm_nonneg _
    have hP2 : hn * A.P.qw u ≤ 1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G := by
      rw [hqe, hhn]
      unfold qpol
      refine le_trans ?_ hpoly
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      exact le_mul_of_one_le_left (norm_nonneg _) h1
    have hP3 : hn ≤ (A.P.qw u)⁻¹ * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by
      rw [inv_mul_eq_div, le_div_iff₀ hq0]; exact hP2
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ratCast]
    have hb0 : 0 ≤ (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
        |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| := by positivity
    calc ‖A.σ (A.p u)‖ * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
          |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
            (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)| * hn
        = ‖A.σ (A.p u)‖ * ((d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℝ) *
          |((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
            (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℝ)|) * hn := by ring
      _ ≤ ‖A.σ (A.p u)‖ * (0.01 * exp A.P.G) *
          ((A.P.qw u)⁻¹ * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G)) := by
          gcongr
      _ = ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹ * A.cTerm := by unfold cTerm; ring
  · simp only [h, ↓reduceDIte, norm_zero, zero_mul]
    exact hR

/-- `f_s(ζ) = Σ_u K_u Δ^{[m₀]}(2^{S−s}ζ) e^{ζ(β(λ_u) + v_s·ℓ)}`. -/
lemma fS_eq (A : AuxSetup K ι) (s : ℕ) (m : ι → ℕ) (ζ : ℂ) :
    A.fS s m ζ = ∑ u, A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * ζ) *
      Complex.exp (ζ * (A.beta (A.lam s u.2) + A.dot (A.vs s))) := by
  unfold fS psi
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [term_eq, mul_add, Complex.exp_add]
  ring_nf

/-- **`f_s` for `|ζ| ≤ R_{s,ν}`**:
`|f_s(ζ)| ≤ (Σ_u |σp_u| q_u⁻¹) c e^{|ζ|(2^{−s}L/η + (L/a_{j₀})|Λ|)}`. -/
theorem Hyp.norm_fS_le (hA : A.Hyp a) {s : ℕ} {ρ : ℝ} (hρ : A.P.PolyOK s ρ)
    (m : ι → ℕ) (hm : ∑ j, m j ≤ A.P.M0) (ζ : ℂ) (hζ : ‖ζ‖ ≤ ρ) :
    ‖A.fS s m ζ‖ ≤ (∑ u, ‖A.σ (A.p u)‖ * (A.P.qw u)⁻¹) * A.cTerm *
      exp (‖ζ‖ * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) + A.P.L / a A.j₀ * ‖A.Lam‖)) := by
  set ρe := ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) + A.P.L / a A.j₀ * ‖A.Lam‖ with hρe
  rw [fS_eq, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ ↦ ?_)
  have hE : ‖Complex.exp (ζ * (A.beta (A.lam s u.2) + A.dot (A.vs s)))‖ ≤ exp (‖ζ‖ * ρe) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA.norm_expo_le s u.2) (norm_nonneg _)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hA.norm_Kc_qpol_le hρ m hm u ζ hζ) hE (norm_nonneg _)
    (by have := A.cTerm_pos; have := exp_pos (A.P.C0N * ((A.P.L0 : ℝ) - (u.1 : ℕ)));
        unfold MData.qw; positivity)

end AuxSetup

end Matveev
