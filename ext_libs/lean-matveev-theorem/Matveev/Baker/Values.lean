module

public import Matveev.Baker.AuxFunction

/-!
# Values of Baker's auxiliary function at integers

Blueprint B3b, first half (Baker, Ch. 2, proof of Lemma 3). We put the algebraic data in a
field `K` with an embedding `σ : K →+* ℂ`: numbers `α_r, αₙ, β_r, β₀ ∈ K`, and logarithms
`ℓ_r, ℓₙ` with `exp ℓ_r = σ α_r`, `exp ℓₙ = σ αₙ`, satisfying the assumed linear relation

`ℓₙ = σ β₀ + Σ_r σ β_r · ℓ_r`.

Then, at a natural number `l`, the value of `f_{m₀, m}` (with integer coefficients `p`) splits
as a transcendental factor that does not depend on the term, times an element of `K`:

`f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`,
`ξ = Σ_j p(j) · Q_{jₙβ₀, j₀, m₀}(l) · ∏_r γ_{j,r}^{m_r} · ∏_r α_r^{l j_r} · αₙ^{l jₙ} ∈ K`.

All the arithmetic of Baker's Lemmas 2 and 3 is about `ξ`.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker

lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (k : ℕ) :
    ∀ m, (Q c k m).map φ = Q (φ c) k m
  | 0 => by simp [Q]
  | m + 1 => by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      Q_map φ c k m]

/-- The algebraic data of Baker's argument in a field `K`. -/
structure AlgData (K : Type*) [Field K] (N : ℕ) where
  α : Fin N → K
  αn : K
  β : Fin N → K
  β₀ : K

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) (σ : K →+* ℂ)

namespace AlgData

/-- The transcendental data obtained from `A` via `σ` and chosen logarithms `ℓ_r`. -/
def toData (ℓ : Fin N → ℂ) : Data N := ⟨ℓ, fun r ↦ σ (A.β r), σ A.β₀⟩

/-- `γ_{j,r} = j_r + jₙ β_r ∈ K`. -/
def γ (j : Idx N) (r : Fin N) : K := j.2.1 r + j.2.2 * A.β r

/-- The algebraic part of the `j`-th term of `f_{m₀, m}` at `l ∈ ℕ`. -/
noncomputable def τ (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * (∏ r, A.γ j r ^ m r) *
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))

/-- The algebraic number `ξ` with `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`. -/
noncomputable def ξ (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ j ∈ S, (p j : K) * A.τ j m₀ m l

variable {A σ}
variable {ℓ : Fin N → ℂ} {ℓn : ℂ} (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
  (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
include hℓ hℓn hrel

omit hℓ hℓn in
/-- On the diagonal, the frequency of the `j`-th term is `Σ_r j_r ℓ_r + jₙ ℓₙ`. -/
lemma W_eq (j : Idx N) : (A.toData σ ℓ).W j = ∑ r, (j.2.1 r : ℂ) * ℓ r + j.2.2 * ℓn := by
  simp only [Data.W, Data.c, Data.γ, toData, hrel, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (j.2.2 : ℂ) * σ (A.β r) * ℓ r = j.2.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

/-- `exp(l W_j) = σ(∏_r α_r^{l j_r} · αₙ^{l jₙ})`. -/
lemma exp_natCast_mul_W (j : Idx N) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W j) =
      σ ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) := by
  rw [W_eq hrel, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum, map_mul,
    map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← hℓ r, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  · rw [← hℓn, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf

omit hℓ hℓn hrel in
lemma γ_toData (j : Idx N) (r : Fin N) : (A.toData σ ℓ).γ j r = σ (A.γ j r) := by
  simp [Data.γ, γ, toData]

/-- **Structure of a term at an integer**: `term_j(l) = (∏_r ℓ_r^{m_r}) · σ(τ_j)`. -/
theorem term_natCast (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).term j m₀ m l = (∏ r, ℓ r ^ m r) * σ (A.τ j m₀ m l) := by
  have hc : (A.toData σ ℓ).c j = σ (j.2.2 * A.β₀) := by simp [Data.c, toData]
  have hQ : (Q ((A.toData σ ℓ).c j) j.1 m₀).eval (l : ℂ) =
      σ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) := by
    rw [hc, ← Q_map, ← map_natCast σ l, eval_map_apply]
  have hP : (A.toData σ ℓ).P j m = σ (∏ r, A.γ j r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.term, hQ, hP, exp_natCast_mul_W hℓ hℓn hrel, τ]
  simp only [map_mul]
  ring

/-- **Structure of `f_{m₀, m}` at an integer**: `f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ)`. -/
theorem f_natCast (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξ S p m₀ m l) := by
  simp only [Data.f, term_natCast hℓ hℓn hrel, ξ, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- If the logarithms `ℓ_r` are nonzero, `f_{m₀, m}(l) = 0` if and only if `ξ = 0`. -/
theorem f_natCast_eq_zero_iff (hℓ0 : ∀ r, ℓ r ≠ 0) (S : Finset (Idx N)) (p : Idx N → ℤ)
    (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l = 0 ↔ A.ξ S p m₀ m l = 0 := by
  rw [f_natCast hℓ hℓn hrel, mul_eq_zero, map_eq_zero]
  exact or_iff_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r))

end AlgData

end Matveev.Baker
