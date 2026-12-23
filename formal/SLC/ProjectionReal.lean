import SLC.Projection
import SLC.Paper.SignsCover

/-!
# Real feasibility from a finite rational projection

A separating multiplier for the real system would contradict the
inequality it satisfies on the dense set of projected rational points.
-/

namespace SLC.Projection

theorem real {I X Y : Type} [Fintype I] [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℝ Y]
    (A : I → X →ₗ[ℚ] ℚ) (B : I → Y →ₗ[ℝ] ℝ) (T : Finset (I → ℚ))
    (spec : ∀ c : I → ℚ, (∃ x, ∀ i, c i ≤ A i x) ↔ ∀ w ∈ T, (∑ i, w i * c i) ≤ 0)
    (lift : ∀ x, ∃ y, ∀ i, B i y = (A i x : ℝ)) (c : I → ℝ)
    (h : ∀ w ∈ T, (∑ i, (w i : ℝ) * c i) ≤ 0) : ∃ y, ∀ i, c i ≤ B i y := by
  classical
  by_contra no
  obtain ⟨z,hz,zero,pos⟩ := (Paper.farkas B c).mp no
  let rows (w : ↥T) (i : I) := -w.val i
  let dual (_ _ : Unit) (i : I) := -z i
  have cov (q : I → ℚ) (hq : ∀ w, 0 ≤ ∑ i, rows w i * q i) :
      ∃ g : Unit, ∀ l : Unit, 0 ≤ ∑ i, dual g l i * (q i : ℝ) := by
    obtain ⟨x,hx⟩ := (spec q).mpr fun w hw => by
      simpa only [rows,neg_mul,Finset.sum_neg_distrib,neg_nonneg] using hq ⟨w,hw⟩
    obtain ⟨y,hy⟩ := lift x
    refine ⟨(),fun _ => ?_⟩
    simp only [dual,neg_mul,Finset.sum_neg_distrib,neg_nonneg]
    refine (Finset.sum_le_sum ?_).trans_eq (zero y)
    intro i _
    rw [hy i]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx i) (hz i)
  have hc (w : ↥T) : ((0:ℚ) : ℝ) ≤ ∑ i, (rows w i : ℝ) * c i := by
    simpa only [Rat.cast_zero,rows,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib,neg_nonneg]
      using h w.val w.property
  obtain ⟨g,hg⟩ := Paper.dense_cover rows (fun _ => 0) dual (fun _ _ => 0) cov c hc
  exact pos.not_ge (by
    simpa only [dual,neg_mul,Finset.sum_neg_distrib,neg_nonneg] using hg ())

end SLC.Projection
