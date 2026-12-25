module

public import Matveev.Lemma151

/-!
# The binomial part of the jets ([M] §17, after (17.6))

Blueprint M6c4e, item 4. In the jets of `Ψ_s` the binomial part `d₀|Δ(y, m̃)|` comes with a power
`|β|^t/t!` of the exponent, `β = Σ_{j≠j₀} x_j`, `x_j = χ̃_j(λ)ℓ_j/b_{j₀}`. [M]:
`d₀(m₀) Σ_{‖τ̃‖ ≤ M₀−m₀} |Δ(χ̃(l − w), m̃)(χ̃(l)/b)^{τ̃}(ln α̃)^{τ̃}/τ̃!| ≤ 0.01e^G`. With
`λ = l − v_s ∈ 2^{−s}(𝒲 − 𝒲)` we have `|x_j| ≤ L(1 + B)` (twice [M]'s `½L(1 + B)`), and the
room in `γ₀` still suffices since `B ≥ 31`.

* `Valid.gam0_bound2`: `M₀ + (n − 1)L(1 + B) + (n − 1)BNL·1.5D ln(eD)(1 + 1/600) ≤ γ₀`;
* `Valid.binom_jet_bound`: `d₀(m₀) (x^t/t!) |Δ(y, m̃)| ≤ 0.01e^G` for `m₀ + ‖m̃‖ + t ≤ M₀`,
  `0 ≤ x ≤ (n − 1)L(1 + B)` and `Σ|y_j|` as in `binom_bound`.
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

/-- `M₀ + (n − 1)L(1 + B) + (n − 1)BNL·1.5D ln(eD)(1 + 1/600) ≤ γ₀`. -/
theorem Valid.gam0_bound2 (hP : P.Valid) :
    (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B)) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)) ≤ P.gam0 := by
  have hW := hP.Wq_ge
  have hWB := hP.Wq_ge_B
  have hB31 := hP.B_ge
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
  have hc1 : 2 * ((P.n : ℝ) + 1) ≤ P.c1 := by
    have := hP.e0_pos; unfold c1; nlinarith
  have hL : ((P.n : ℝ) - 1) * P.L ≤ P.mu / 2 := by
    unfold L
    rw [← mul_div_assoc, div_le_iff₀ hP.c1_pos]
    nlinarith
  have hL0 : 0 ≤ ((P.n : ℝ) - 1) * P.L := by
    have : 0 ≤ P.L := by unfold L; exact div_nonneg hmu.le hP.c1_pos.le
    have : (0 : ℝ) ≤ P.n - 1 := by linarith
    positivity
  have hB : 1 + P.B ≤ P.Wq * 0.69 := by linarith
  have hB0 : 0 ≤ (1 + P.B) + P.Wq * (1 + 1 / 600) := by
    have := hP.hB; have := hP.Wq_pos; positivity
  have hS : (1 + P.B) + P.Wq * (1 + 1 / 600) ≤ P.Wq * 0.69 + P.Wq * (1 + 1 / 600) := by
    linarith
  calc (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B)) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600))
      = P.M0 + (((P.n : ℝ) - 1) * P.L) * ((1 + P.B) + P.Wq * (1 + 1 / 600)) := by ring
    _ ≤ P.mu + (P.mu / 2) * (P.Wq * 0.69 + P.Wq * (1 + 1 / 600)) := by
        refine add_le_add hM0 (mul_le_mul hL hS hB0 (by positivity))
    _ ≤ P.mu * P.Wq := by nlinarith
    _ = P.gam0 := rfl

/-- **The binomial part of the jets**: `d₀(m₀)(x^t/t!)|Δ(y, m̃)| ≤ 0.01e^G` for
`m₀ + ‖m̃‖ + t ≤ M₀`, `0 ≤ x ≤ (n − 1)L(1 + B)` and
`Σ_j |y_j| ≤ (n − 1)BNL·1.5D ln(eD)(1 + 1/600)`. -/
theorem Valid.binom_jet_bound (hP : P.Valid) {J : Type*} [Fintype J] (hH : 1 ≤ P.H)
    (m₀ : ℕ) (m : J → ℕ) (t : ℕ) (hm : m₀ + ∑ j, m j + t ≤ P.M0) (y : J → ℤ)
    (hy : ∑ j, |(y j : ℝ)| ≤ ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ((P.n : ℝ) - 1) * (P.L * (1 + P.B))) :
    (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial) *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤ 0.01 * exp P.G := by
  classical
  set M₁ := ∑ j, m j with hM₁
  set M' := t + M₁ with hM'
  have hmu := hP.mu_pos
  have hW1 : 1 ≤ P.Wq := by have := hP.Wq_ge; linarith
  have hW0 : 0 < P.Wq := by linarith
  -- `(x^t/t!)|Δ(y, m̃)| ≤ γ₀^{M'}/M'!`
  have hsum : x + ∑ j, (|(y j : ℝ)| + m j) ≤ P.gam0 := by
    have hg := hP.gam0_bound2
    have hm' : (M₁ : ℝ) ≤ P.M0 := by
      have : M₁ ≤ P.M0 := by omega
      exact_mod_cast this
    have hcast : (∑ j, (m j : ℝ)) = (M₁ : ℝ) := by rw [hM₁]; push_cast; rfl
    rw [sum_add_distrib, hcast]
    linarith
  have hB1 : |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      (∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial := by
    rw [abs_prod]
    calc ∏ j, |(((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ ∏ j, (|(y j : ℝ)| + m j) ^ m j / (m j).factorial := by
          refine prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          have := abs_mBinom_le (m j) (y j : ℚ)
          push_cast at this
          exact this
      _ ≤ (∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial :=
          prod_pow_div_le _ (fun j ↦ by positivity) m
  have hYs : 0 ≤ ∑ j, (|(y j : ℝ)| + m j) := sum_nonneg fun j _ ↦ by positivity
  have hB2 : x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      P.gam0 ^ M' / M'.factorial := by
    calc x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ x ^ t / t.factorial * ((∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ ≤ (x + ∑ j, (|(y j : ℝ)| + m j)) ^ (t + M₁) / (t + M₁).factorial :=
          pow_div_mul_pow_div_le hx0 hYs _ _
      _ ≤ P.gam0 ^ M' / M'.factorial := by
          rw [hM']
          gcongr
  -- `d₀(m₀) ≤ W^{m₀} ≤ W^{μ − M'}`
  have hd : (d0 P.H hH m₀ P.L0 : ℝ) ≤ P.Wq ^ (P.mu - M') := by
    have h1 := d0_le P.H hH m₀ P.L0
    have h2 : exp (1.03883 * P.H * m₀) ≤ exp (1.04 * P.H) ^ m₀ := by
      rw [← exp_natCast_mul]; apply exp_le_exp.mpr
      have : (0 : ℝ) ≤ P.H * m₀ := by positivity
      nlinarith
    have h3 : exp (1.04 * P.H) ^ m₀ ≤ P.Wq ^ m₀ :=
      pow_le_pow_left₀ (exp_pos _).le hP.exp_H_le m₀
    have h4 : P.Wq ^ m₀ ≤ P.Wq ^ (P.mu - M') := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hW1
      have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
      have : ((m₀ + M' : ℕ) : ℝ) ≤ P.M0 := by
        have : m₀ + M' ≤ P.M0 := by omega
        exact_mod_cast this
      push_cast at this
      linarith
    linarith
  -- assemble as in `binom_bound`
  have hfac := pow_div_factorial_le M' hmu
  have hE := hP.eq154
  have e1 : (exp 1 * P.gam0 / P.mu) ^ P.mu = exp P.mu * P.Wq ^ P.mu := by
    rw [show exp 1 * P.gam0 / P.mu = exp 1 * P.Wq by unfold gam0; field_simp,
      mul_rpow (exp_pos 1).le hW0.le, exp_one_rpow]
  have e2 : P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) =
      P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := by
    unfold gam0
    rw [rpow_sub hW0, rpow_natCast, mul_pow]
    field_simp
  have hB0 : 0 ≤ x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| := by
    positivity
  calc (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial) *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
      = (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|) := by ring
    _ ≤ P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) :=
        mul_le_mul hd hB2 hB0 (rpow_nonneg hW0.le _)
    _ = P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := e2
    _ ≤ P.Wq ^ P.mu * (1.1 / √(2 * π * P.mu) * exp P.mu) :=
        mul_le_mul_of_nonneg_left hfac (rpow_nonneg hW0.le _)
    _ = 1.1 / √(2 * π * P.mu) * (exp 1 * P.gam0 / P.mu) ^ P.mu := by rw [e1]; ring
    _ ≤ 0.01 * exp P.G := hE

end MData

end Matveev
