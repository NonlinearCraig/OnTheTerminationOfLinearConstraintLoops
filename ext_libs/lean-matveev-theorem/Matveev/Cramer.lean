module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Complex.Basic

/-!
# Eliminating dependent logarithms by Cramer's rule ([M] §21, `1 < r < n`)

Blueprint M6b2d. Given `ℓ : ι → ℂ`, a set `S` of indices on which `ℓ` is linearly independent,
and `k = #Sᶜ` linearly independent integer relations `m_i` (`Σ_j m_{i,j} ℓ_j = 0`), every
`Λ = Σ_j b_j ℓ_j` has an integer multiple `Δ Λ = Σ_{j ∈ S} b'_j ℓ_j`, where `Δ ≠ 0` is the minor
of the relations on the columns `Sᶜ` (Cramer's rule). With weights `A_j > 0`,
`|m_{i,j}| A_j ≤ X_i` and `|b_j| A_j ≤ X_b`:

* `|Δ| ∏_{j ∉ S} A_j ≤ k! ∏ X_i`;
* `|b'_j| A_j ∏_{j ∉ S} A_j ≤ (k + 1)! X_b ∏ X_i`.

This is [M]'s (21.6) and the bound on `|b'|_A` with the Leibniz bound `k!` in place of Hadamard's
`k^{k/2}` (`abs_det_mul_prod_le`).
-/

@[expose] public section

open Finset

namespace Matveev

/-- A weighted Leibniz bound: if `|N i j| u_i ≤ v_j`, then `|det N| ∏ u ≤ (card m)! ∏ v`. -/
lemma abs_det_mul_prod_le {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m ℝ)
    (u v : m → ℝ) (hu : ∀ i, 0 ≤ u i) (h : ∀ i j, |N i j| * u i ≤ v j) :
    |N.det| * ∏ i, u i ≤ (Fintype.card m).factorial * ∏ j, v j := by
  have hσ : ∀ σ : Equiv.Perm m,
      |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i ≤ ∏ j, v j := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| = |∏ i, N (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, ← Equiv.prod_comp σ u, abs_prod, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ ↦ mul_nonneg (abs_nonneg _) (hu _)) fun i _ ↦ h (σ i) i
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i, N (σ i) i| * ∏ i, u i
      ≤ (∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)|) * ∏ i, u i :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (prod_nonneg fun i _ ↦ hu i)
    _ = ∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ i, u i := sum_mul ..
    _ ≤ ∑ _σ : Equiv.Perm m, ∏ j, v j := sum_le_sum fun σ _ ↦ hσ σ
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- **Cramer elimination** (see the module docstring). -/
theorem cramer_reduction {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ℓ : ι → ℂ) (S : Finset ι) (hind : LinearIndependent ℤ (fun j : S ↦ ℓ j))
    (m : κ → ι → ℤ) (hm : LinearIndependent ℤ m) (hrel : ∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0)
    (hcard : Fintype.card κ = Fintype.card {j // j ∉ S})
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (X : κ → ℝ) (hX0 : ∀ i, 0 ≤ X i)
    (hX : ∀ i j, (|m i j| : ℝ) * A j ≤ X i)
    (b : ι → ℤ) (Xb : ℝ) (hXb : 0 ≤ Xb) (hb : ∀ j, (|b j| : ℝ) * A j ≤ Xb) :
    ∃ (Δ : ℤ) (b' : ι → ℤ), Δ ≠ 0 ∧ (∀ j, j ∉ S → b' j = 0) ∧
      (∑ j, (b' j : ℂ) * ℓ j = Δ * ∑ j, (b j : ℂ) * ℓ j) ∧
      (|Δ| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ i, X i ∧
      (∀ j, (|b' j| : ℝ) * A j * ∏ j ∈ Sᶜ, A j ≤
        (Fintype.card κ + 1).factorial * Xb * ∏ i, X i) ∧
      (∀ j, (∀ i, m i j = 0) → b' j = Δ * b j) := by
  classical
  let e : κ ≃ {j // j ∉ S} := Fintype.equivOfCardEq hcard
  let N : Matrix {j // j ∉ S} {j // j ∉ S} ℤ := fun j j' ↦ m (e.symm j') j
  let bc : {j // j ∉ S} → ℤ := fun j ↦ b j
  set Δ := N.det with hΔdef
  let z : {j // j ∉ S} → ℤ := N.cramer bc
  have hz : ∀ j : {j // j ∉ S}, ∑ j', m (e.symm j') j * z j' = Δ * b j := by
    intro j
    have := congrFun (Matrix.mulVec_cramer N bc) j
    simpa [Matrix.mulVec, dotProduct, N, bc] using this
  let b' : ι → ℤ := fun j ↦ Δ * b j - ∑ j', z j' * m (e.symm j') j
  -- products over the complement
  have hprodc : ∀ f : ι → ℝ, ∏ j ∈ Sᶜ, f j = ∏ j : {j // j ∉ S}, f j := fun f ↦
    prod_subtype Sᶜ (fun x ↦ by simp) f
  have hcardc : Fintype.card {j // j ∉ S} = Fintype.card κ := hcard.symm
  have hXe : ∏ j' : {j // j ∉ S}, X (e.symm j') = ∏ i, X i := Equiv.prod_comp e.symm X
  have hΩc0 : 0 ≤ ∏ j ∈ Sᶜ, A j := prod_nonneg fun j _ ↦ (hA j).le
  -- the weighted determinant bound for a matrix whose columns are bounded by `v`
  have hdet : ∀ (M : Matrix {j // j ∉ S} {j // j ∉ S} ℤ) (v : {j // j ∉ S} → ℝ),
      (∀ j j', (|M j j'| : ℝ) * A j ≤ v j') →
      (|M.det| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ j', v j' := by
    intro M v hM
    have h1 := abs_det_mul_prod_le ((Int.castRingHom ℝ).mapMatrix M) (fun j ↦ A j) v
      (fun j ↦ (hA j).le) (fun j j' ↦ by simpa using hM j j')
    rw [← RingHom.map_det, hcardc] at h1
    rw [hprodc]
    simpa using h1
  have hΔ : (|Δ| : ℝ) * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * ∏ i, X i := by
    rw [← hXe]
    exact hdet N (fun j' ↦ X (e.symm j')) fun j j' ↦ hX _ _
  -- Cramer: `|z_{j'}| X_{j'} ∏_{Sᶜ} A ≤ k! X_b ∏ X`
  have hzb : ∀ j', |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j ≤
      (Fintype.card κ).factorial * Xb * ∏ i, X i := by
    intro j'
    have h1 := hdet (N.updateCol j' bc) (Function.update (fun j'' ↦ X (e.symm j'')) j' Xb)
      (by
        intro j j''
        rw [Matrix.updateCol_apply]
        by_cases hj : j'' = j'
        · subst hj; simpa [bc] using hb j
        · simpa [hj, N] using hX (e.symm j'') j)
    rw [← Matrix.cramer_apply] at h1
    rw [prod_update_of_mem (mem_univ j'), sdiff_singleton_eq_erase] at h1
    have h2 : X (e.symm j') * ∏ j'' ∈ univ.erase j', X (e.symm j'') = ∏ i, X i := by
      rw [mul_prod_erase _ (fun j'' ↦ X (e.symm j'')) (mem_univ j'), hXe]
    have h3 := mul_le_mul_of_nonneg_left h1 (hX0 (e.symm j'))
    calc |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j
        = X (e.symm j') * ((|N.cramer bc j'| : ℝ) * ∏ j ∈ Sᶜ, A j) := by ring
      _ ≤ X (e.symm j') * ((Fintype.card κ).factorial *
            (Xb * ∏ j'' ∈ univ.erase j', X (e.symm j''))) := h3
      _ = (Fintype.card κ).factorial * Xb *
            (X (e.symm j') * ∏ j'' ∈ univ.erase j', X (e.symm j'')) := by ring
      _ = _ := by rw [h2]
  refine ⟨Δ, b', ?_, ?_, ?_, hΔ, ?_, ?_⟩
  · -- `Δ ≠ 0`, from the independence of the relations and of `ℓ` on `S`
    intro hΔ0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hΔ0
    let v : ι → ℤ := fun j ↦ ∑ j', y j' * m (e.symm j') j
    have hvc : ∀ j, j ∉ S → v j = 0 := by
      intro j hj
      have := congrFun hy ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, N] at this
      simpa [v, mul_comm] using this
    have hvsum : ∑ j, (v j : ℂ) * ℓ j = 0 := by
      simp only [v, Int.cast_sum, Int.cast_mul, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j' _ ↦ ?_
      simp_rw [mul_assoc, ← mul_sum, hrel, mul_zero]
    have hvS : ∀ j, v j = 0 := by
      have hsum' : ∑ j : S, v j • ℓ j = 0 := by
        rw [sum_coe_sort S (fun j ↦ v j • ℓ j), ← hvsum]
        rw [← sum_subset (subset_univ S) (fun j _ hj ↦ by simp [hvc j hj])]
        simp [zsmul_eq_mul]
      have := Fintype.linearIndependent_iff.mp hind (fun j ↦ v j) hsum'
      intro j
      by_cases hj : j ∈ S
      · exact this ⟨j, hj⟩
      · exact hvc j hj
    apply hy0
    have hcomb : ∑ i, y (e i) • m i = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hvS j]
      exact Fintype.sum_equiv e _ _ fun i ↦ by simp
    have := Fintype.linearIndependent_iff.mp hm (fun i ↦ y (e i)) hcomb
    funext j'
    simpa using this (e.symm j')
  · intro j hj
    have := hz ⟨j, hj⟩
    simp only [b']
    rw [← this]
    simp [mul_comm]
  · have h2 : ∑ j, ((∑ j', z j' * m (e.symm j') j : ℤ) : ℂ) * ℓ j = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun j' _ ↦ ?_
      simp_rw [mul_assoc, ← mul_sum, hrel, mul_zero]
    calc ∑ j, (b' j : ℂ) * ℓ j
        = ∑ j, ((Δ : ℂ) * ((b j : ℂ) * ℓ j) -
            ((∑ j', z j' * m (e.symm j') j : ℤ) : ℂ) * ℓ j) :=
          sum_congr rfl fun j _ ↦ by simp only [b']; push_cast; ring
      _ = _ := by rw [sum_sub_distrib, h2, sub_zero, mul_sum]
  · intro j
    have hj1 : |(b' j : ℝ)| * A j ≤ |(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j') := by
      have e1 : |(b' j : ℝ)| ≤ |(Δ : ℝ)| * |(b j : ℝ)| + ∑ j', |(z j' : ℝ)| * |(m (e.symm j') j : ℝ)| := by
        simp only [b']
        push_cast
        refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul]) ?_)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
      calc |(b' j : ℝ)| * A j
          ≤ (|(Δ : ℝ)| * |(b j : ℝ)| + ∑ j', |(z j' : ℝ)| * |(m (e.symm j') j : ℝ)|) * A j :=
            mul_le_mul_of_nonneg_right e1 (hA j).le
        _ = |(Δ : ℝ)| * (|(b j : ℝ)| * A j) + ∑ j', |(z j' : ℝ)| * (|(m (e.symm j') j : ℝ)| * A j) := by
            rw [add_mul, sum_mul]; congr 1 <;> [ring; exact sum_congr rfl fun _ _ ↦ by ring]
        _ ≤ |(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j') := by
            gcongr with j' _
            · exact hb j
            · exact hX _ _
    have hsum : (∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j ≤
        Fintype.card κ * ((Fintype.card κ).factorial * Xb * ∏ i, X i) := by
      rw [sum_mul]
      calc ∑ j', |(z j' : ℝ)| * X (e.symm j') * ∏ j ∈ Sᶜ, A j
          ≤ ∑ _j' : {j // j ∉ S}, ((Fintype.card κ).factorial * Xb * ∏ i, X i) :=
            sum_le_sum fun j' _ ↦ hzb j'
        _ = _ := by rw [sum_const, card_univ, hcardc, nsmul_eq_mul]
    have hΔ' : |(Δ : ℝ)| * Xb * ∏ j ∈ Sᶜ, A j ≤ (Fintype.card κ).factorial * Xb * ∏ i, X i := by
      have := mul_le_mul_of_nonneg_right hΔ hXb
      linarith
    calc |(b' j : ℝ)| * A j * ∏ j ∈ Sᶜ, A j
        ≤ (|(Δ : ℝ)| * Xb + ∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j :=
          mul_le_mul_of_nonneg_right hj1 hΩc0
      _ = |(Δ : ℝ)| * Xb * ∏ j ∈ Sᶜ, A j + (∑ j', |(z j' : ℝ)| * X (e.symm j')) * ∏ j ∈ Sᶜ, A j := by
          ring
      _ ≤ (Fintype.card κ).factorial * Xb * ∏ i, X i +
            Fintype.card κ * ((Fintype.card κ).factorial * Xb * ∏ i, X i) := add_le_add hΔ' hsum
      _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  · intro j hj
    simp [b', hj]

end Matveev
