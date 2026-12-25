module

public import Mathlib.NumberTheory.NumberField.House

/-!
# Siegel's lemma with rational integer unknowns over a number field

Let `K` be a number field of degree `D = [K : ℚ]`, and let `a : α → β → 𝓞 K` be a system
of `M = #α` linear equations in `N = #β` unknowns with algebraic integer coefficients
whose houses are bounded by `A`. If `M * D < N`, then there is a nonzero vector of
*rational integers* `x : β → ℤ` with `∑ j, a i j * x j = 0` for every `i` and
`|x j| ≤ (N * max 1 (C_K * A)) ^ (M * D / (N - M * D))`,
where `C_K = Matveev.siegelConst K` depends only on `K` (through the fixed integral basis
`NumberField.RingOfIntegers.basis K`).

This is the form needed in Baker's construction of the auxiliary function, where the
coefficients `p(λ)` must be rational integers.

The proof expands each coefficient in the integral basis: every equation over `𝓞 K`
becomes `D` equations over `ℤ`, whose coefficients are bounded by
`NumberField.house.basis_repr_norm_le_const_mul_house`, and then applies
`Int.Matrix.exists_ne_zero_int_vec_norm_le`.
-/

@[expose] public section

open NumberField Module Matrix Finset

namespace Matveev

variable (K : Type*) [Field K] [NumberField K]

attribute [local instance] Matrix.seminormedAddCommGroup

/-- There is a constant bounding the coordinates of an algebraic integer in the integral
basis `RingOfIntegers.basis K` by its house. -/
theorem exists_abs_basis_repr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)),
      |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ C * house (x : K) := by
  classical
  have remark := NumberField.house.basis_repr_norm_le_const_mul_house K
  simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at remark
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (x : 𝓞 K) i,
      |((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℝ)| ≤
        C * house (algebraMap (𝓞 K) K x) := ⟨_, remark⟩
  refine ⟨max C 1, by positivity, fun x k => ?_⟩
  have := hC x ((NumberField.equivReindex K).symm k)
  simp only [Equiv.apply_symm_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))

/-- A constant `C_K > 0`, depending only on `K` (and the integral basis
`RingOfIntegers.basis K`), such that every coordinate of `x : 𝓞 K` in that basis is at most
`C_K * house x` in absolute value. -/
noncomputable def siegelConst : ℝ := Classical.choose (exists_abs_basis_repr_le K)

theorem siegelConst_pos : 0 < siegelConst K :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).1

theorem abs_basis_repr_le (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ siegelConst K * house (x : K) :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).2 x k

/-- **Siegel's lemma** with rational integer unknowns and coefficients in `𝓞 K`.
With `M = #α` equations, `N = #β` unknowns, `D = [K : ℚ]` and `M * D < N`, there is a
nonzero `x : β → ℤ` with `∑ j, a i j * x j = 0` for all `i` and
`|x j| ≤ (N * max 1 (C_K * A)) ^ (M * D / (N - M * D))`. -/
theorem exists_ne_zero_int_vec_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → 𝓞 K) {A : ℝ} (hA : ∀ i j, house (a i j : K) ≤ A)
    (hMN : Fintype.card α * finrank ℚ K < Fintype.card β) :
    ∃ x : β → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, (a i j : K) * x j = 0) ∧
      ∀ j, (|x j| : ℝ) ≤ ((Fintype.card β : ℝ) * max 1 (siegelConst K * A)) ^
        (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
  classical
  let b := RingOfIntegers.basis K
  have hN : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hMN
  have hcard : Fintype.card (α × Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card α * finrank ℚ K := by
    rw [Fintype.card_prod, ← finrank_eq_card_basis b, RingOfIntegers.rank]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hM | hM
  · -- no equations: take a standard basis vector
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hM
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
    refine ⟨Pi.single j₀ 1, ?_, fun i => isEmptyElim i, fun j => ?_⟩
    · intro h
      have := congrFun h j₀
      simp at this
    · simp only [hM, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
  · let B : Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ := fun p j => b.repr (a p.1 j) p.2
    obtain ⟨t, ht0, htB, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B
      (by rw [hcard]; exact hMN) (by rw [hcard]; exact Nat.mul_pos hM finrank_pos)
    rw [hcard] at htn
    refine ⟨t, ht0, fun i => ?_, fun j => ?_⟩
    · have h1 : ∑ j, t j • a i j = 0 := by
        apply b.repr.injective
        ext k
        have := congrFun htB (i, k)
        simp only [mulVec, dotProduct, Pi.zero_apply, B] at this
        rw [map_sum, sum_apply, map_zero, FunLike.coe_zero, Pi.zero_apply,
          ← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, smul_apply, smul_eq_mul, mul_comm]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, map_zsmul, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_comm]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hM
      obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
      have hA0 : 0 ≤ A := (house_nonneg _).trans (hA i₀ j₀)
      have hCA : 0 ≤ siegelConst K * A := mul_nonneg (siegelConst_pos K).le hA0
      have hB : ‖B‖ ≤ siegelConst K * A := by
        rw [Matrix.norm_le_iff hCA]
        intro p j
        rw [Int.norm_eq_abs]
        change |((b.repr (a p.1 j) p.2 : ℤ) : ℝ)| ≤ _
        exact (abs_basis_repr_le K (a p.1 j) p.2).trans
          (mul_le_mul_of_nonneg_left (hA p.1 j) (siegelConst_pos K).le)
      have he : 0 ≤ (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
        apply div_nonneg (Nat.cast_nonneg _)
        rw [sub_nonneg]
        exact_mod_cast hMN.le
      calc (|t j| : ℝ) = ‖t j‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖t‖ := norm_le_pi_norm t j
        _ ≤ _ := htn
        _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) _ he
          gcongr

end Matveev
