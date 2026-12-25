module

public import Matveev.Baker.ExtrapCh3

/-!
# Baker's Chapter 3: the proxies at the points `l/k`

Blueprint C9c. At `z = l/k` and order `0` the auxiliary function is
`f(l/k) = Σ_i p(i) F_i(l/k) e^{(l/k) W_i}`, and with `ω_r = e^{ℓ_r/k}`, `ωₙ = e^{ℓₙ/k}`

`e^{(l/k) W_i} = ∏_r ω_r^{l λ_r} · ωₙ^{l λₙ} · e^{(l/k) λₙ (ℓ̃ₙ − ℓₙ)}`.

So `f(l/k)` is the **proxy**

`ξ'(l) = Σ_i p(i) F_i(l/k) ∏_r ω_r^{l λ_r} ωₙ^{l λₙ}`     (`ξFrac`)

plus an error. The proxy makes sense in any field containing the `ω`'s; in the number field `K'`
of `k`-th roots (`rootField`, C9a) it is algebraic, and every embedding maps it to the proxy
built from the images (`map_ξFrac`). Note that at order `0` the `β`'s do not appear.

* `fG_frac_eq`: `f(l/k) = ξ'_ℂ(l) + Σ_i p(i) F_i(l/k) ω^{l λ_i} (e^{(l/k) λₙ (ℓ̃ₙ − ℓₙ)} − 1)`;
* `norm_fG_frac_sub_le`: with `|p| ≤ P`, `|ℓ_r|, |ℓₙ| ≤ B_ℓ`, `|ℓ̃ₙ − ℓₙ| ≤ δ'` and
  `(l/k) L δ' ≤ 1`, the error is at most
  `#box · P · 2^{(⌈l/k⌉ + L₋₁ + h + 1)(L+1)} e^{(l/k)(N+1) L B_ℓ} · 2 (l/k) L δ'`.
-/

@[expose] public section

open Polynomial Finset

namespace Matveev.Baker

/-- **The proxy at `l/k`**: `ξ'(l) = Σ_i p(i) F_i(l/k) ∏_r ω_r^{l λ_r} ωₙ^{l λₙ}`. -/
noncomputable def ξFrac {N : ℕ} {K' : Type*} [Field K'] (S : Finset (Idx3 N)) (p : Idx3 N → ℤ)
    (h k l : ℕ) (ω : Fin N → K') (ωn : K') : K' :=
  ∑ i ∈ S, (p i : K') * (F3 K' h i).eval ((l : K') / k) *
    ((∏ r, ω r ^ (l * (lam3 i).1 r)) * ωn ^ (l * (lam3 i).2))

/-- Embeddings map the proxy to the proxy of the images. -/
lemma map_ξFrac {N : ℕ} {K' : Type*} [Field K'] [CharZero K'] (τ : K' →+* ℂ)
    (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) (ω : Fin N → K') (ωn : K') :
    τ (ξFrac S p h k l ω ωn) = ξFrac S p h k l (fun r ↦ τ (ω r)) (τ ωn) := by
  unfold ξFrac
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hF : τ ((F3 K' h i).eval ((l : K') / k)) = (F3 ℂ h i).eval ((l : ℂ) / k) := by
    rw [← eval₂_hom, ← eval_map, F3, F3, map_bakerF, map_div₀, map_natCast, map_natCast]
  simp only [map_mul, map_intCast, map_prod, map_pow, hF]

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
  {ℓn : ℂ}

/-- `e^{(l/k) W_i} = ∏_r ω_r^{l λ_r} ωₙ^{l λₙ} · e^{(l/k) λₙ (ℓ̃ₙ − ℓₙ)}` with `ω = e^{ℓ/k}`. -/
lemma exp_frac_mul_W (lam' : (Fin N → ℕ) × ℕ) (k l : ℕ) :
    Complex.exp ((l : ℂ) / k * (A.toData σ ℓ).W (0, lam')) =
      ((∏ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r)) * Complex.exp (ℓn / k) ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) / k * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen]
  have hα : ∀ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r) =
      Complex.exp ((l : ℂ) / k * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp (ℓn / k) ^ (l * lam'.2) = Complex.exp ((l : ℂ) / k * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  simp only [hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring

/-- **Values at `l/k`: proxy plus error** (order `0`). -/
theorem fG_frac_eq (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) =
      ξFrac S p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) +
        ∑ i ∈ S, (p i : ℂ) * (F3 ℂ h i).eval ((l : ℂ) / k) *
          ((∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
            Complex.exp (ℓn / k) ^ (l * (lam3 i).2)) *
          (Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) -
            1) := by
  rw [Data.fG, ξFrac, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Data.termG, exp_frac_mul_W (ℓn := ℓn)]
  simp only [QP, Data.P, Pi.zero_apply, pow_zero, prod_const_one, mul_one]
  ring

/-- **The error at `l/k`.** If `|p| ≤ P` on the box, `|ℓ_r|, |ℓₙ| ≤ B_ℓ`,
`|ℓ̃ₙ − ℓₙ| ≤ δ'` and `(l/k) L δ' ≤ 1`, then `|f(l/k) − ξ'_ℂ(l)|` is at most
`#box · P · 2^{(⌈l/k⌉ + L₋₁ + h + 1)(L+1)} e^{(l/k)(N+1) L B_ℓ} · 2 (l/k) L δ'`. -/
theorem norm_fG_frac_sub_le {La L h k l : ℕ} (p : Idx3 N → ℤ) {P Bℓ δ' : ℝ}
    (hp : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ P) (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ')
    (hsmall : (l : ℝ) / k * L * δ' ≤ 1) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) -
        ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ ≤
      (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
        Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ'))) := by
  rw [fG_frac_eq (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hi0, hlr, hln⟩ := mem_box.mp hi2
  have hx0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hxn : ‖(l : ℂ) / k‖ = (l : ℝ) / k := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  -- the polynomial factor
  have hF : ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ ≤ 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) := by
    have := norm_eval_QP_bakerF_le 0 ((l : ℂ) / k) h i.1 (i.2.1 + 1) 0 (C := 1) (R := (l : ℝ) / k)
      (norm_zero.trans_le zero_le_one) le_rfl hxn.le
    simp only [QP, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, zero_add,
      one_mul] at this
    refine this.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_)
    exact Nat.mul_le_mul (by omega) (by omega)
  -- the exponential factor
  have hW : ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
      Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ ≤ Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) := by
    have e : (∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
        Complex.exp (ℓn / k) ^ (l * (lam3 i).2) =
        Complex.exp ((l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn)) := by
      have ex : (l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn) =
          ∑ r, ((l * (lam3 i).1 r : ℕ) : ℂ) * (ℓ r / k) +
            ((l * (lam3 i).2 : ℕ) : ℂ) * (ℓn / k) := by
        push_cast
        rw [mul_add, Finset.mul_sum]
        congr 1
        · exact sum_congr rfl fun r _ ↦ by ring
        · ring
      rw [ex, Complex.exp_add, Complex.exp_sum]
      simp only [Complex.exp_natCast_mul]
    rw [e]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, hxn]
    refine mul_le_mul_of_nonneg_left ?_ hx0
    have hs : ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖((lam3 i).1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
            refine sum_le_sum fun r _ ↦ ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul (by exact_mod_cast hlr r) (hℓB r) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖((lam3 i).2 : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hln) hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    calc ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r + ((lam3 i).2 : ℂ) * ℓn‖
        ≤ N * (L * Bℓ) + L * Bℓ := (norm_add_le _ _).trans (add_le_add hs hn)
      _ = (N + 1) * L * Bℓ := by ring
  -- the small factor
  have hz : ‖(l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤
      (l : ℝ) / k * L * δ' := by
    rw [norm_mul, norm_mul, hxn, Complex.norm_natCast]
    gcongr
    exact_mod_cast hln
  have hexp := Complex.norm_exp_sub_one_le (hz.trans hsmall)
  rw [norm_mul, norm_mul, norm_mul]
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
  calc ‖(p i : ℂ)‖ * ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ *
        ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
          Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ *
        ‖Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1‖
      ≤ P * 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
          Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) * (2 * ((l : ℝ) / k * L * δ')) := by
        gcongr
        · exact hp i hi
        · exact hexp.trans (by gcongr)
    _ = _ := by ring

end AlgData

end Matveev.Baker
