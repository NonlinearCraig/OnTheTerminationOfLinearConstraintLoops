module

public import Matveev.Baker.QFormula
public import Matveev.Baker.Values
public import Matveev.HeightArith
public import Matveev.Liouville

/-!
# Heights of the values of Baker's auxiliary function

Blueprint B3b, second half (Baker, Ch. 2, Lemma 3). With `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`
(`Matveev/Baker/Values.lean`), we bound the height of `ξ` term by term:

* `h(γ_{j,r}) ≤ D log 2 + D log j_r + D log jₙ + h(β_r)`,
* `h(τ_j) ≤ h(Q_j(l)) + Σ_r m_r h(γ_{j,r}) + Σ_r l j_r h(α_r) + l jₙ h(αₙ)`,
* `h(ξ) ≤ D log #S + Σ_j (D log |p(j)| + h(τ_j))`,

and deduce the Liouville lower bound `log |f_{m₀, m}(l)| ≥ Σ_r m_r log |ℓ_r| − h(ξ)` whenever
`f_{m₀, m}(l) ≠ 0`. (Here `h` denotes `Height.logHeight₁`, which is `D` times the absolute
height.) The height of the polynomial value `Q_j(l)` is bounded separately, from the explicit
formula for `Q` (`logHeight₁_eval_Q_le`).

These bounds add the heights of all the terms of `ξ`, which is too weak for Baker's parameters
(it loses a factor `#S`). The sharp bound, proved place by place, is
`Matveev.Baker.AlgData.logHeight₁_ξ_le_places` in `Matveev/Baker/ValuesPlaces.lean`.
-/

@[expose] public section

open Height Real Polynomial NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} (A : AlgData K N)

theorem logHeight₁_γ_le (j : Idx N) (r : Fin N) :
    logHeight₁ (A.γ j r) ≤ totalWeight K * log 2 + totalWeight K * log (j.2.1 r) +
      (totalWeight K * log j.2.2 + logHeight₁ (A.β r)) := by
  unfold γ
  refine (logHeight₁_add_le _ _).trans ?_
  gcongr
  · exact logHeight₁_natCast_le _
  · exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_natCast_le _) _)

theorem logHeight₁_τ_le (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.τ j m₀ m l) ≤ logHeight₁ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) +
      ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) +
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) +
      ((l * j.2.2 : ℕ) : ℝ) * logHeight₁ A.αn := by
  unfold τ
  have h1 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * ∏ r, A.γ j r ^ m r)
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
  have h2 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) (∏ r, A.γ j r ^ m r)
  have h3 := logHeight₁_mul_le (∏ r, A.α r ^ (l * j.2.1 r)) (A.αn ^ (l * j.2.2))
  have h4 : logHeight₁ (∏ r, A.γ j r ^ m r) ≤ ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h5 : logHeight₁ (∏ r, A.α r ^ (l * j.2.1 r)) ≤
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h6 := logHeight₁_pow A.αn (l * j.2.2)
  linarith

omit A in
/-- Height of the explicit form of `Q_{c,k,m}(x)`:
`h(Σ_{μ ≤ m} C(m,μ) k^{(μ)} c^{m−μ} x^{k−μ}) ≤ D log (m+1) + Σ_μ (D log(C(m,μ) k^{(μ)}) +
(m − μ) h(c) + (k − μ) h(x))`, where `k^{(μ)} = k(k−1)⋯(k−μ+1)`. -/
theorem logHeight₁_Qsum_le (c x : K) (k m : ℕ) :
    logHeight₁ (∑ μ ∈ Finset.range (m + 1),
        ((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ)) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  gcongr with μ hμ
  calc logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ))
      ≤ logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := logHeight₁_mul_le _ _
    _ ≤ logHeight₁ ((m.choose μ * k.descFactorial μ : ℕ) : K) + logHeight₁ (c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := by gcongr; exact logHeight₁_mul_le _ _
    _ ≤ _ := by
        rw [logHeight₁_pow, logHeight₁_pow]
        gcongr
        exact logHeight₁_natCast_le _

omit A in
/-- Height of the polynomial value `Q_{c,k,m}(x)`, via the explicit formula `eval_Q`. -/
theorem logHeight₁_eval_Q_le (c x : K) (k m : ℕ) :
    logHeight₁ ((Q c k m).eval x) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  rw [eval_Q]
  exact logHeight₁_Qsum_le c x k m

theorem logHeight₁_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.ξ S p m₀ m l) ≤ totalWeight K * log S.card +
      ∑ j ∈ S, (totalWeight K * log (p j).natAbs + logHeight₁ (A.τ j m₀ m l)) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  gcongr with j hj
  exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_intCast_le _) _)

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 3, Liouville part.** If `f_{m₀, m}(l) ≠ 0`, then
`log |f_{m₀, m}(l)| ≥ Σ_r m_r log |ℓ_r| − h(ξ)`. -/
theorem log_norm_f_natCast_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hf : (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    ∑ r, (m r : ℝ) * log ‖ℓ r‖ - logHeight₁ (A.ξ S p m₀ m l) ≤
      log ‖(A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  rw [f_natCast hℓ hℓn hrel] at hf ⊢
  have hP : ∏ r, ℓ r ^ m r ≠ 0 := left_ne_zero_of_mul hf
  have hξ : σ (A.ξ S p m₀ m l) ≠ 0 := right_ne_zero_of_mul hf
  have hfac : ∀ r, ℓ r ^ m r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp hP r (Finset.mem_univ r)
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hξ), norm_prod,
    log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hfac r))]
  simp only [norm_pow, log_pow]
  linarith [neg_logHeight₁_le_log_norm σ (A.ξ S p m₀ m l)]

end Matveev.Baker.AlgData
