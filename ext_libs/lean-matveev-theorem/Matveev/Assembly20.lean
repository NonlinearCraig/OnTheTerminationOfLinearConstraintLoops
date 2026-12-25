module

public import Matveev.Params
public import Matveev.ParamNumerics

/-!
# The assembly of §20: the bound on `|Λ|`

Blueprint M6c7a. The irreducible case assumes, towards a contradiction, that
`ln|Λ| ≤ −C(n)C₀W₀D²Ω`. With `G = C₀W₀ξDΩ` (`Valid.G_eq`) and
`C(n)κ(n + 2.1)e^{0.53} = 2^{n+2}(2n + 1 + 2κ)(n + 2)ξ` (`Cn_mul_eq`), this is
`ln|Λ| ≤ −ρ·2^{n+1}((2n + 1)/κ + 2)DG` with `ρ = 2(n + 2)/((n + 2.1)e^{0.53}) ≥ 1.148`. So the
bound `ln|Λ| < −1.14·2^{n+1}((2n + 1)/κ + 2)DG` assumed in §§17–18 holds (`Valid.lam_bound`).
-/

@[expose] public section

open Real

namespace Matveev

/-- `e^{0.53} ≤ 1.705`. -/
lemma exp_053_le' : exp 0.53 ≤ 1.705 := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.01325) (by norm_num) (by norm_num)
  have e : exp 0.53 = exp 0.01325 ^ 40 := by rw [← exp_natCast_mul]; norm_num
  rw [e]
  calc exp 0.01325 ^ 40 ≤ (1 / (1 - 0.01325)) ^ 40 := by gcongr
    _ ≤ 1.705 := by norm_num

namespace MData

variable {P : MData}

/-- **The bound on `|Λ|` for §§17–18** from the negation of (2.3). -/
theorem Valid.lam_bound (hP : P.Valid) {y : ℝ}
    (h : y ≤ -(Cn P.n P.κ * C0 P.n P.D * W0 P.B P.D * P.D ^ 2 * P.Ω)) :
    y < -(1.14 * (2 ^ (P.n + 1) * ((2 * (P.n : ℝ) + 1) / P.κ + 2) * P.D * P.G)) := by
  have hκ0 : P.κ ≠ 0 := by rcases hP.hκ with h | h <;> rw [h] <;> norm_num
  have hκ : (0 : ℝ) < P.κ := by exact_mod_cast Nat.pos_of_ne_zero hκ0
  have hn : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.hn
  have hE := exp_053_le'
  have hE0 := exp_pos 0.53
  set c := (P.κ : ℝ) * ((P.n : ℝ) + 2.1) * exp 0.53 with hc
  have hc0 : 0 < c := by positivity
  have hCn : Cn P.n P.κ = 2 ^ (P.n + 2) * (2 * P.n + 1 + 2 * P.κ) * (P.n + 2) * P.xi / c := by
    rw [eq_div_iff hc0.ne']; exact Cn_mul_eq P.n P.κ hκ0
  set Z := 2 ^ (P.n + 1) * (2 * (P.n : ℝ) + 1 + 2 * P.κ) * P.xi * C0 P.n P.D * W0 P.B P.D *
    P.D ^ 2 * P.Ω with hZ
  have hZ0 : 0 < Z := by
    have := hP.xi_pos; have := hP.C0_pos; have := hP.W0_pos; have := hP.hΩ
    have : (0 : ℝ) < P.D := by linarith [hP.hD]
    positivity
  have hL : 1.14 * (2 ^ (P.n + 1) * ((2 * (P.n : ℝ) + 1) / P.κ + 2) * P.D * P.G) =
      1.14 * Z / P.κ := by
    rw [hP.G_eq, hZ]; field_simp
  have hR : Cn P.n P.κ * C0 P.n P.D * W0 P.B P.D * P.D ^ 2 * P.Ω = 2 * (P.n + 2) * Z / c := by
    rw [hCn, hZ, pow_succ]; field_simp
  have key : 1.14 * c < 2 * ((P.n : ℝ) + 2) * P.κ := by
    have h1 : c ≤ P.κ * ((P.n : ℝ) + 2.1) * 1.705 := by
      rw [hc]; exact mul_le_mul_of_nonneg_left hE (by positivity)
    nlinarith
  have hlt : 1.14 * Z / P.κ < 2 * (P.n + 2) * Z / c := by
    rw [div_lt_div_iff₀ hκ hc0]
    have := mul_lt_mul_of_pos_left key hZ0
    nlinarith
  rw [hL]
  rw [hR] at h
  linarith

end MData

end Matveev
