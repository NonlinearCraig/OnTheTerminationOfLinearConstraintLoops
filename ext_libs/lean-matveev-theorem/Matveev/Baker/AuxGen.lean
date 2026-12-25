module

public import Matveev.Baker.AuxFunction

/-!
# Baker's auxiliary function with general polynomial factors

Blueprint C4 (Baker, *Transcendental Number Theory*, Ch. 3, §3). Chapter 3 replaces the factor
`z₀^{λ₀}` of Chapter 2 by `Δ(z₀ + λ₋₁; h)^{λ₀+1}`. We allow an arbitrary polynomial factor
`F_i` for each term `i` of an arbitrary finite index set, with frequency multi-index
`lam i = ((λ_r)_r, λₙ)`:

`f_{m₀, m}(z) = Σ_{i ∈ S} p(i) · Q_{c_i, F_i, m₀}(z) · ∏_r (γ_{i,r} ℓ_r)^{m_r} · e^{z W_i}`,

where `Q_{c, F, 0} = F`, `Q_{c, F, m+1} = Q_{c,F,m}' + c Q_{c,F,m}` (`QP`), so that
`(d/dz)^m (F(z) e^{cz}) = Q_{c,F,m}(z) e^{cz}`, and `γ`, `c`, `W`, `P` are those of
`AuxFunction.lean` evaluated at the frequency `lam i`. Chapter 2's function is the case
`F_j = X^{j₀}` (`QP_X_pow`).

* `hasDerivAt_fG`: the diagonal chain rule `f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`.
* `iteratedDeriv_fG_eq_zero` (exact zeros, as in Chapter 2) and `norm_iteratedDeriv_fG_le`
  (**small values**: if `|f_{m'}(z)| ≤ ε` for all orders `≤ T`, then
  `|f_m^{(k)}(z)| ≤ (N+1)^k ε` for `k + |m| ≤ T`; Baker's (7)).
* `QP_eq_sum`: `Q_{c,F,m} = Σ_{μ ≤ m} C(m, μ) c^{m−μ} F^{(μ)}`.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker

section QP

variable {R : Type*} [CommRing R]

/-- `Q_{c, F, m}`: `(d/dz)^m (F(z) e^{cz}) = Q_{c,F,m}(z) e^{cz}`. -/
noncomputable def QP (c : R) (F : R[X]) : ℕ → R[X]
  | 0 => F
  | m + 1 => derivative (QP c F m) + C c * QP c F m

/-- Chapter 2's polynomials are the case `F = X^k`. -/
lemma QP_X_pow (c : R) (k : ℕ) : ∀ m, QP c (X ^ k) m = Q c k m
  | 0 => rfl
  | m + 1 => by simp only [QP, Q, QP_X_pow c k m]

lemma QP_map {S : Type*} [CommRing S] (φ : R →+* S) (c : R) (F : R[X]) :
    ∀ m, (QP c F m).map φ = QP (φ c) (F.map φ) m
  | 0 => rfl
  | m + 1 => by
    simp only [QP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      QP_map φ c F m]

/-- **Explicit formula** (Leibniz): `Q_{c,F,m} = Σ_{μ ≤ m} C(m, μ) c^{m−μ} F^{(μ)}`. -/
theorem QP_eq_sum (c : R) (F : R[X]) (m : ℕ) :
    QP c F m = ∑ μ ∈ Finset.range (m + 1),
      C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ] F := by
  induction m with
  | zero => simp [QP]
  | succ m ih =>
    rw [QP, ih, derivative_sum, Finset.mul_sum]
    simp only [derivative_C_mul, ← Function.iterate_succ_apply' derivative]
    -- Pascal's rule on the shifted terms of the target
    have h1 : ∀ μ ∈ Finset.range (m + 1),
        C ((((m + 1).choose (μ + 1) : ℕ) : R) * c ^ (m + 1 - (μ + 1))) *
            derivative^[μ + 1] F =
          C ((m.choose μ : R) * c ^ (m - μ)) * derivative^[μ + 1] F +
          C ((m.choose (μ + 1) : R) * c ^ (m - μ)) * derivative^[μ + 1] F := by
      intro μ _
      rw [Nat.choose_succ_succ', Nat.add_sub_add_right, ← add_mul, ← C_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib,
      add_assoc]
    congr 1
    -- the `c · Q_m` part
    conv_rhs => rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    conv_lhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, Function.iterate_zero_apply, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hμ' : μ < m := Finset.mem_range.mp hμ
      rw [show m - μ = m - (μ + 1) + 1 by omega, pow_succ, ← mul_assoc, ← C_mul]
      congr 2
      ring
    · rw [← mul_assoc, ← C_mul, pow_succ, mul_comm c]

end QP

namespace Data

variable {N : ℕ} (D : Data N) {ι : Type*} (S : Finset ι) (p : ι → ℂ) (F : ι → Polynomial ℂ)
  (lam : ι → (Fin N → ℕ) × ℕ)

/-- The `i`-th term of the general `f_{m₀, m}`. -/
noncomputable def termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m * Complex.exp (z * D.W (0, lam i))

/-- Baker's general auxiliary function on the diagonal:
`f_{m₀, m}(z) = Σ_{i ∈ S} p(i) · termG i m₀ m z`. -/
noncomputable def fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ S, p i * D.termG F lam i m₀ m z

theorem hasDerivAt_termG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.termG F lam i m₀ m)
      (D.termG F lam i (m₀ + 1) m z + ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z) z := by
  have h1 := (QP (D.c (0, lam i)) (F i) m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W (0, lam i)))
      (Complex.exp (z * D.W (0, lam i)) * (1 * D.W (0, lam i))) z :=
    ((hasDerivAt_id z).mul_const (D.W (0, lam i))).cexp
  refine ((h1.mul_const (D.P (0, lam i) m)).mul h2).congr_deriv ?_
  have hsum : ∑ r, D.termG F lam i m₀ (m + Pi.single r 1) z =
      (QP (D.c (0, lam i)) (F i) m₀).eval z * D.P (0, lam i) m *
        Complex.exp (z * D.W (0, lam i)) * ∑ r, D.γ (0, lam i) r * D.ℓ r := by
    simp only [termG, P_add_single]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]
  simp only [termG, QP, eval_add, eval_mul, eval_C, W]
  ring

/-- **The diagonal chain rule**: `f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`. -/
theorem hasDerivAt_fG (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.fG S p F lam m₀ m)
      (D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun i _ ↦
    (D.hasDerivAt_termG F lam i m₀ m z).const_mul (p i)
  refine h.congr_deriv ?_
  simp only [fG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_fG (m₀ : ℕ) (m : Fin N → ℕ) : Differentiable ℂ (D.fG S p F lam m₀ m) :=
  fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).differentiableAt

theorem deriv_fG (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.fG S p F lam m₀ m) =
      fun z ↦ D.fG S p F lam (m₀ + 1) m z + ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_fG S p F lam m₀ m z).deriv

lemma iteratedDeriv_succ_fG (k m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    iteratedDeriv (k + 1) (D.fG S p F lam m₀ m) z =
      iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z +
        ∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z := by
  have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.fG S p F lam m₀' m') z := fun _ _ ↦
    (Differentiable.contDiff (D.differentiable_fG S p F lam _ _)).contDiffAt
  have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z :=
    (Differentiable.contDiff
      (Differentiable.fun_sum fun r _ ↦ D.differentiable_fG S p F lam _ _)).contDiffAt
  rw [iteratedDeriv_succ', D.deriv_fG]
  change iteratedDeriv k
    (D.fG S p F lam (m₀ + 1) m + fun z ↦ ∑ r, D.fG S p F lam m₀ (m + Pi.single r 1) z) z = _
  rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _]

/-- **Iterated chain rule, vanishing form** (as in Chapter 2). -/
theorem iteratedDeriv_fG_eq_zero {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.fG S p F lam m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.fG S p F lam m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG, ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

/-- **Iterated chain rule, small-values form** (Baker, Ch. 3, (7)). If `|f_{m₀', m'}(z)| ≤ ε`
for every total order `m₀' + Σ m'_r ≤ T`, then `|f_{m₀, m}^{(k)}(z)| ≤ (N+1)^k ε` whenever
`k + m₀ + Σ m_r ≤ T`. -/
theorem norm_iteratedDeriv_fG_le {z : ℂ} {T : ℕ} {ε : ℝ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → ‖D.fG S p F lam m₀ m z‖ ≤ ε) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      ‖iteratedDeriv k (D.fG S p F lam m₀ m) z‖ ≤ ((N : ℝ) + 1) ^ k * ε := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero, pow_zero, one_mul]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    rw [iteratedDeriv_succ_fG]
    refine (norm_add_le _ _).trans ?_
    have h1 := ih (m₀ + 1) m (by omega)
    have h2 : ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖ ≤
        N * (((N : ℝ) + 1) ^ k * ε) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
          ≤ ∑ _r : Fin N, ((N : ℝ) + 1) ^ k * ε :=
            Finset.sum_le_sum fun r _ ↦ ih m₀ _ (by rw [sum_add_single]; omega)
        _ = N * (((N : ℝ) + 1) ^ k * ε) := by simp
    calc ‖iteratedDeriv k (D.fG S p F lam (m₀ + 1) m) z‖ +
          ‖∑ r, iteratedDeriv k (D.fG S p F lam m₀ (m + Pi.single r 1)) z‖
        ≤ ((N : ℝ) + 1) ^ k * ε + N * (((N : ℝ) + 1) ^ k * ε) := add_le_add h1 h2
      _ = ((N : ℝ) + 1) ^ (k + 1) * ε := by ring

end Data

end Matveev.Baker
