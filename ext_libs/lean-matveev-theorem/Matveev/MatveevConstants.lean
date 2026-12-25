module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matveev's constants

E. M. Matveev, Izv. Math. 64:6 (2000) ([M]), §2, p. 1219, formulas (2.2) and (2.6):

* `χ = 1` if `K ⊂ ℝ`, else `2` (`chi`);
* `C(n, χ) = 16/(n! χ) · e^n (2n + 1 + 2χ)(n + 2)(4(n + 1))^{n+1} (en/2)^χ` (`Cn`);
* `C₀ = ln(e^{4.4n+7} n^{5.5} D² ln(eD))` (`C0`), `W₀ = ln(1.5 e B D ln(eD))` (`W0`);
* `C₁(n, χ) = (1/χ)(en/2)^χ 30^{n+3} n^{3.5}` (`C1`, the first branch of the `min` in (2.6)).

✅ **Verified against the PDF, p. 1219 (2026-11-26):** (2.2) and (2.6) read exactly as above
(the second branch of the `min` in (2.6) is `2^{6n+20}`; we cite only the first, a weaker
statement).
-/

@[expose] public section

open Real

namespace Matveev

/-- `χ = 1` if `σ(K) ⊂ ℝ`, otherwise `2` ([M], §2). -/
noncomputable def chi {K : Type*} [Field K] (σ : K →+* ℂ) : ℕ := by
  classical exact if ∀ x, (σ x).im = 0 then 1 else 2

/-- `C₁(n, χ)` of Corollary 2.3 (first branch of the `min` in (2.6)). -/
noncomputable def C1 (m χ : ℕ) : ℝ :=
  (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)

/-- `C(n, χ)` of Theorem 2.1 (2.2). -/
noncomputable def Cn (m χ : ℕ) : ℝ :=
  16 / ((m.factorial : ℝ) * χ) * exp 1 ^ m * (2 * m + 1 + 2 * χ) * (m + 2) *
    (4 * ((m : ℝ) + 1)) ^ (m + 1) * (exp 1 * m / 2) ^ χ

/-- `C₀ = ln(e^{4.4n+7} n^{5.5} D² ln(eD))` (2.2). -/
noncomputable def C0 (m : ℕ) (D : ℝ) : ℝ :=
  log (exp (4.4 * m + 7) * (m : ℝ) ^ (5.5 : ℝ) * D ^ 2 * log (exp 1 * D))

/-- `W₀ = ln(1.5 e B D ln(eD))` (2.2). -/
noncomputable def W0 (B D : ℝ) : ℝ := log (1.5 * exp 1 * B * D * log (exp 1 * D))

/-- The constant `4 √n (n R)^{r/2}`, `R = D³ ln²(eD)`, of the small relations in [M] (21.5). -/
noncomputable def Crel (n r : ℕ) (D : ℝ) : ℝ :=
  4 * √(n : ℝ) * √(((n : ℝ) * (D ^ 3 * log (exp 1 * D) ^ 2)) ^ r)

/-- `ξ₀(ν)` of [M] (5.1)–(5.2): `ξ₀(0) = 1`, `ξ₀(1) = 1.5`, `ξ₀(ν) = 3.1^ν ν^χ / χ` for `ν ≥ 2`. -/
noncomputable def xi0 (ν χ : ℕ) : ℝ :=
  if ν = 0 then 1 else if ν = 1 then 1.5 else 3.1 ^ ν * (ν : ℝ) ^ χ / χ

lemma chi_eq_one_or_two {K : Type*} [Field K] (σ : K →+* ℂ) : chi σ = 1 ∨ chi σ = 2 := by
  unfold chi
  split_ifs <;> simp

lemma chi_eq_one {K : Type*} [Field K] {σ : K →+* ℂ} (h : ∀ x, (σ x).im = 0) : chi σ = 1 := by
  unfold chi
  simp [h]

lemma C1_nonneg (m χ : ℕ) : 0 ≤ C1 m χ := by unfold C1; positivity

lemma Cn_nonneg (m χ : ℕ) : 0 ≤ Cn m χ := by unfold Cn; positivity

end Matveev
