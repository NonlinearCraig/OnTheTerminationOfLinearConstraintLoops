module

public import Matveev.Induction17
public import Matveev.Step18

/-!
# The chain of §§17–18: (17.1) at `(s, n)` for every `s ≤ S`

Blueprint M6c7c. From (17.1) at `(0, 0)`, `vanish_all` (§17, `(s, ν) → (s, ν + 1)`) and
`van_succ_zero` (§18, `(s, n) → (s + 1, 0)`) give (17.1) at `(s, n)` for all `s ≤ S`
(`Hyp.van_chain`). Both steps need (12.1),
`ln|Λ| < −1.14·2^{n+1}((2n + 1)/κ + 2)DG` (§17 without the factor `1.14`).
-/

@[expose] public section

open Real

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- **The chain** (see the module docstring): `Van s n` for every `s ≤ S`. -/
theorem Hyp.van_chain (hA : A.Hyp a) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G)))
    (h00 : A.Van 0 0) : ∀ s ≤ A.P.S, A.Van s A.P.n := by
  have hX : 0 ≤ 2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G := by
    have := A.hP.G_pos; have := A.hP.hD
    have : (0 : ℝ) ≤ A.P.κ := Nat.cast_nonneg _
    positivity
  have hΛ' : log ‖A.Lam‖ <
      -(2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G) := by
    linarith
  intro s hs
  induction s with
  | zero => exact hA.vanish_all (Nat.zero_le _) hp hLp hL₀c hκ hΛ' h00 A.P.n le_rfl
  | succ s ih =>
    have h0 := hA.van_succ_zero hs hp hLp hL₀c hκ hΛ (ih (by omega))
    exact hA.vanish_all hs hp hLp hL₀c hκ hΛ' h0 A.P.n le_rfl

end AuxSetup

end Matveev
