module

public import Matveev.Baker.AuxGen
public import Matveev.Baker.Values

/-!
# Values of the general auxiliary function at integers: algebraic proxies and their error

Blueprint C5, first part (Baker, *Transcendental Number Theory*, Ch. 3, proof of Lemmas 4 and 5).
In Chapter 3 there is no exact linear relation: one only assumes that
`ℓ̃ₙ = σ β₀ + Σ_r σ(β_r) ℓ_r` is close to the logarithm `ℓₙ` of `σ αₙ`. On the diagonal the
frequency of the term `i` (with `lam i = ((λ_r)_r, λₙ)`) is

`W_i = Σ_r λ_r ℓ_r + λₙ ℓ̃ₙ = W°_i + λₙ (ℓ̃ₙ − ℓₙ)`,  `W°_i = Σ_r λ_r ℓ_r + λₙ ℓₙ`

(`W_eq_gen`), and `e^{l W°_i} = σ(∏_r α_r^{l λ_r} αₙ^{l λₙ})`. Hence, at an integer `l`,

`f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) · σ(ξ) + Σ_i p(i) · (proxy term) · (e^{l λₙ (ℓ̃ₙ − ℓₙ)} − 1)`

(`fG_natCast_eq`), where the **proxy** `ξ = Σ_i p(i) τ_i ∈ K` (`ξG`) is Chapter 2's `ξ` with the
polynomial `Q_{c_i, F_i, m₀}` in place of `Q_{c_i, j₀, m₀}`. When the relation is exact the error
vanishes. `norm_fG_natCast_sub_le` bounds the error with `|e^z − 1| ≤ |z| e^{|z|}`.
-/

@[expose] public section

open Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) {ι : Type*} (S : Finset ι)
  (p : ι → ℤ) (F : ι → Polynomial K) (lam : ι → (Fin N → ℕ) × ℕ)

/-- The algebraic part (proxy) of the `i`-th term at `l ∈ ℕ`. -/
noncomputable def τG (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (QP ((lam i).2 * A.β₀) (F i) m₀).eval (l : K) * (∏ r, A.γ (0, lam i) r ^ m r) *
    ((∏ r, A.α r ^ (l * (lam i).1 r)) * A.αn ^ (l * (lam i).2))

/-- The proxy `ξ = Σ_i p(i) τ_i ∈ K` for `f_{m₀, m}(l)`. -/
noncomputable def ξG (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ i ∈ S, (p i : K) * A.τG F lam i m₀ m l

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- `W_i = Σ_r λ_r ℓ_r + λₙ ℓ̃ₙ` with `ℓ̃ₙ = σ β₀ + Σ_r σ(β_r) ℓ_r`. -/
lemma W_eq_gen (lam' : (Fin N → ℕ) × ℕ) :
    (A.toData σ ℓ).W (0, lam') =
      ∑ r, (lam'.1 r : ℂ) * ℓ r + lam'.2 * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) := by
  simp only [Data.W, Data.c, Data.γ, toData, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (lam'.2 : ℂ) * σ (A.β r) * ℓ r = lam'.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

/-- **The frequencies are bounded by the logarithms alone**: for `lam'` in the box,
`|W| ≤ (N+1) L Bℓ` if `|ℓ_r| ≤ Bℓ` and `|ℓ̃ₙ| ≤ Bℓ`, where `ℓ̃ₙ = σ β₀ + Σ_r σ(β_r) ℓ_r`. -/
lemma norm_W_le_of_logs {L : ℕ} {Bℓ : ℝ} (hℓc : ∀ r, ‖ℓ r‖ ≤ Bℓ)
    (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ) {lam' : (Fin N → ℕ) × ℕ}
    (hlam : (∀ r, lam'.1 r ≤ L) ∧ lam'.2 ≤ L) :
    ‖(A.toData σ ℓ).W (0, lam')‖ ≤ (N + 1) * L * Bℓ := by
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  rw [W_eq_gen]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (lam'.1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(lam'.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast hlam.1 r) (hℓc r) (norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = N * (L * Bℓ) := by simp
  have hn : ‖(lam'.2 : ℂ) * (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)‖ ≤ L * Bℓ := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hlam.2) hlt (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith

variable (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
include hℓ hℓn

/-- `e^{l W_i} = σ(∏_r α_r^{l λ_r} αₙ^{l λₙ}) · e^{l λₙ (ℓ̃ₙ − ℓₙ)}`. -/
lemma exp_natCast_mul_W_gen (lam' : (Fin N → ℕ) × ℕ) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W (0, lam')) =
      σ ((∏ r, A.α r ^ (l * lam'.1 r)) * A.αn ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen, map_mul, map_prod, map_pow, ← hℓn]
  have hα : ∀ r, σ (A.α r) ^ (l * lam'.1 r) = Complex.exp ((l : ℂ) * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← hℓ r, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp ℓn ^ (l * lam'.2) = Complex.exp ((l : ℂ) * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  simp only [map_pow, hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring

omit hℓ hℓn in
lemma QP_eval_natCast (lam' : (Fin N → ℕ) × ℕ) (Fi : Polynomial K) (m₀ l : ℕ) :
    (QP ((A.toData σ ℓ).c (0, lam')) (Fi.map σ) m₀).eval (l : ℂ) =
      σ ((QP (lam'.2 * A.β₀) Fi m₀).eval (l : K)) := by
  have hc : (A.toData σ ℓ).c (0, lam') = σ (lam'.2 * A.β₀) := by simp [Data.c, toData]
  rw [hc, ← QP_map, ← map_natCast σ l, eval_map_apply]

omit S p in
/-- **One term at an integer**: `term_i(l) = (∏_r ℓ_r^{m_r}) σ(τ_i) e^{l λₙ (ℓ̃ₙ − ℓₙ)}`. -/
theorem termG_natCast_eq (i : ι) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).termG (fun i ↦ (F i).map σ) lam i m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l) *
        Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  have hP : (A.toData σ ℓ).P (0, lam i) m = σ (∏ r, A.γ (0, lam i) r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.termG, QP_eval_natCast, hP, exp_natCast_mul_W_gen hℓ hℓn, τG]
  simp only [map_mul]
  ring

/-- **Values at integers: proxy plus error.**
`f_{m₀, m}(l) = (∏_r ℓ_r^{m_r}) σ(ξ)`
`  + Σ_i p(i) (∏_r ℓ_r^{m_r}) σ(τ_i) (e^{l λₙ (ℓ̃ₙ − ℓₙ)} − 1)`. -/
theorem fG_natCast_eq (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l) +
        ∑ i ∈ S, (p i : ℂ) * ((∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)) *
          (Complex.exp ((l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1) := by
  have hterm := fun i (_ : i ∈ S) ↦ termG_natCast_eq F lam hℓ hℓn i m₀ m l
  rw [Data.fG, Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi], ξG, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_intCast]
  ring

/-- **The proxy error.** If every `z_i = l λₙ (ℓ̃ₙ − ℓₙ)` has `|z_i| ≤ 1`, then
`|f_{m₀, m}(l) − (∏_r ℓ_r^{m_r}) σ(ξ)| ≤ Σ_i |p(i)| |∏_r ℓ_r^{m_r} σ(τ_i)| · 2|z_i|`. -/
theorem norm_fG_natCast_sub_le (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hz : ∀ i ∈ S, ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤ 1) :
    ‖(A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (fun i ↦ (F i).map σ) lam m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG S p F lam m₀ m l)‖ ≤
      ∑ i ∈ S, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG F lam i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖) := by
  rw [fG_natCast_eq S p F lam hℓ hℓn, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_mul]
  gcongr
  exact Complex.norm_exp_sub_one_le (hz i hi)

end Matveev.Baker.AlgData
