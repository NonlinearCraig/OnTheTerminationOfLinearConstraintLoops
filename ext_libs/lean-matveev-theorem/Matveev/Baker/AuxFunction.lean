module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Baker's auxiliary function, on the diagonal

Blueprint `docs/blueprint/baker-ch2.md`, design decision 1. Baker's auxiliary function

`Φ(z₀, z₁, …, z_N) = Σ_j p(j) z₀^{j₀} e^{c_j z₀} ∏_{r} exp(γ_{j,r} ℓ_r z_r)`

(with `c_j = jₙ β₀` and `γ_{j,r} = j_r + jₙ β_r`) is only ever differentiated and evaluated on the
diagonal `z₀ = ⋯ = z_N = z`. We therefore define the diagonal values of its partial derivatives
directly as one-variable functions:

`f_{m₀, m}(z) = Σ_j p(j) · Q_{c_j, j₀, m₀}(z) · ∏_r (γ_{j,r} ℓ_r)^{m_r} · exp(z W_j)`,

where `W_j = c_j + Σ_r γ_{j,r} ℓ_r`, and the polynomial `Q_{c,k,m}` is characterized by
`(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. We define it by the recursion
`Q_{m+1} = Q_m' + c Q_m`.

The only calculus fact needed is the **diagonal chain rule** (`hasDerivAt_f`):

`f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`.

Indexing: Baker's `α₁, …, αₙ₋₁` correspond to `r : Fin N` (so `N = n − 1`); an index
`j : Idx N` is `(j₀, (j_r)_r, jₙ)`.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker

/-- Index of a term of the auxiliary function: `(j₀, (j_r)_{r < N}, jₙ)`. -/
abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ

/-- The transcendental data: logarithms `ℓ_r` and the coefficients `β_r`, `β₀` of the assumed
relation `log αₙ = β₀ + Σ_r β_r ℓ_r`. -/
structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ

variable {N : ℕ} (D : Data N)

namespace Data

/-- `γ_{j,r} = j_r + jₙ β_r`. -/
def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r

/-- `c_j = jₙ β₀`. -/
def c (j : Idx N) : ℂ := j.2.2 * D.β₀

/-- The frequency `W_j = c_j + Σ_r γ_{j,r} ℓ_r` of the `j`-th term on the diagonal. -/
def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r

/-- The factor `∏_r (γ_{j,r} ℓ_r)^{m_r}` produced by differentiating in `z₁, …, z_N`. -/
noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r

end Data

/-- The polynomial `Q_{c,k,m}` with `(d/dz)^m (z^k e^{cz}) = Q_{c,k,m}(z) e^{cz}`. -/
noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m

namespace Data

/-- The `j`-th term of `f_{m₀, m}`. -/
noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)

/-- `f_{m₀, m}(z) = Σ_{j ∈ S} p(j) · term_j(z)`: the partial derivative
`∂_{z₀}^{m₀} ∏_r ∂_{z_r}^{m_r} Φ` evaluated at `(z, …, z)`. -/
noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z

lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Derivative of a single term. -/
theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring

/-- **The diagonal chain rule**: `f_{m₀, m}' = f_{m₀+1, m} + Σ_r f_{m₀, m + e_r}`. -/
theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt

theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv

lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']

/-- **Iterated chain rule, vanishing form.** If every `f_{m₀', m'}` with total order
`m₀' + Σ m'_r ≤ T` vanishes at `z`, then the `k`-th derivative of `f_{m₀, m}` vanishes at `z`
whenever `k + m₀ + Σ m_r ≤ T`. This is how Baker's Lemma 4 turns vanishing of the partial
derivatives into zeros of high multiplicity of the one-variable functions. -/
theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

end Data

end Matveev.Baker
