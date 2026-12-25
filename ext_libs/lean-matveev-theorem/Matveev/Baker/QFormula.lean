module

public import Matveev.Baker.AuxFunction

/-!
# Explicit formula for the polynomials `Q_{c,k,m}`

The polynomial `Q c k m` (defined in `Matveev.Baker.AuxFunction` by `Q_0 = X^k` and
`Q_{m+1} = Q_m' + c Q_m`) satisfies `(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. By the
Leibniz rule it is given explicitly by

`Q_{c,k,m}(z) = Σ_{μ=0}^{m} C(m, μ) · k(k-1)⋯(k-μ+1) · c^{m-μ} · z^{k-μ}`.

We prove this (`Q_eq_sum`) by induction on `m`, and deduce the evaluated form `eval_Q`.
Note that when `μ > k` the descending factorial `k.descFactorial μ` vanishes, so the truncated
subtraction in the exponent `k - μ` is harmless.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker

variable {R : Type*} [CommRing R]

/-- Explicit formula: `Q_{c,k,m} = Σ_{μ ≤ m} C(m,μ) · k^{(μ)} · c^{m-μ} · X^{k-μ}`, where `k^{(μ)}`
is the descending factorial. -/
theorem Q_eq_sum (c : R) (k m : ℕ) :
    Q c k m = ∑ μ ∈ Finset.range (m + 1),
      C (((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * X ^ (k - μ) := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [Q, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul_X_pow]
    -- split each shifted term of the target via Pascal's rule
    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1)))
            * X ^ (k - (μ + 1)) =
          C ((((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ)) * ((k - μ : ℕ) : R))
            * X ^ (k - μ - 1) +
          C (((m.choose (μ + 1) * k.descFactorial (μ + 1) : ℕ) : R) * c ^ (m - μ))
            * X ^ (k - (μ + 1)) := by
      intro μ _
      rw [show k - μ - 1 = k - (μ + 1) by omega, Nat.choose_succ_succ', Nat.add_sub_add_right,
        ← add_mul, ← C_add]
      congr 2
      rw [Nat.descFactorial_succ]
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      add_assoc]
    congr 1
    -- the `c · Q_m` part
    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [zero_mul, Nat.cast_zero, map_zero, Nat.choose_zero_right,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_one, one_mul, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]

/-- Evaluated form of `Q_eq_sum`. -/
theorem eval_Q (c x : R) (k m : ℕ) : (Q c k m).eval x =
    ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : R) * c ^ (m - μ) * x ^ (k - μ) := by
  simp [Q_eq_sum, eval_finsetSum]

end Matveev.Baker
