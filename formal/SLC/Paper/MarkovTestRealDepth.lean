import SLC.Paper.MarkovTestField
import SLC.Paper.Transfer

/-! # Transfer of deterministic depth thresholds from ℚ to ℝ -/

namespace SLC.Markov
open AffineThreshold Transfer
noncomputable section

variable {I : Type} {n m k : ℕ}

private theorem row_cast {u : I → (Fin n → ℚ) →ₗ[ℚ] ℚ}
    {v : I → (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (eq : ∀ i x, v i (up x) = (u i x : ℝ)) :
    ∃ A : I → Fin n → ℚ, ratRows A = u ∧ realRows A = v := by
  let A (i : I) (j : Fin n) := u i (Pi.single j 1)
  have rat : ratRows A = u := by
    funext i
    apply LinearMap.ext
    intro x
    have e : ∑ j, x j • (Pi.single j 1 : Fin n → ℚ) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have h := congrArg (u i) e
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa [ratRows, Chain.row_apply, A, mul_comm] using h
  refine ⟨A, rat, ?_⟩
  funext i
  apply LinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply vanish (realRows A i - v i) _ y
  intro x
  rw [LinearMap.sub_apply, eq, realRows, row_up]
  exact sub_eq_zero.mpr (congrArg Rat.cast (congrArg (fun f => f i x) rat))

theorem depth_realLoop (P : Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) :
    (castLoop ℝ P).Depth k ↔ P.Depth k := by
  let Q := castLoop ℝ P
  let e := columns ℚ (Fin n)
  let f := columns ℝ (Fin n)
  have left : ∀ i x, Q.left f i (up x) = (P.left e i x : ℝ) := by
    rintro (i | ⟨j, _|_⟩) x
    · exact castLoop_guard _ _ _ _
    · change -(Q.F (up x) j) = ((-(P.F x j) : ℚ) : ℝ)
      rw [Rat.cast_neg, ← castLoop_update]
      rfl
    · exact castLoop_update _ _ _ _
  have right : ∀ i x, Q.right f i (up x) = (P.right e i x : ℝ) := by
    rintro (i | ⟨j, _|_⟩) x
    · exact Rat.cast_zero.symm
    · rfl
    · exact (Rat.cast_neg _).symm
  have rhs : realRhs (P.rhs e) = Q.rhs f := by
    funext i
    rcases i with i | ⟨j, _|_⟩
    · rfl
    · rfl
    · exact Rat.cast_neg _
  obtain ⟨A, a, c⟩ := row_cast left
  obtain ⟨B, b, d⟩ := row_cast right
  have h := Transfer.rank_iff A B (P.rhs e) hk
  rw [a, b, c, d, rhs, P.graph e, Q.graph f] at h
  exact h.symm

end
end SLC.Markov
