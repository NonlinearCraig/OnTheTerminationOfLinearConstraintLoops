import SLC.ProjectionReal
import SLC.FlowCast

/-!
# Removing the local flow weights over both fields

The multiplier set is chosen over the rationals before the masses and
the time horizon. Every resulting row is a linear inequality in the two
mass vectors. The very same rows work over the reals.
-/
namespace SLC.FlowRows
open Bellman Finset

variable {r : ℕ} (A : Model ℚ r)

/-- The two systems differ only by casting rational coefficients. -/
def Tests {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : Finset (Row A → ℚ)) (x y : V K r) : Prop :=
  ∀ w ∈ T, (∑ i : Row A, (w i : K) *
    (before (liftModel K A) i x + after (liftModel K A) i y)) ≤ 0

theorem project :
    ∃ T : Finset (Row A → ℚ), (∀ m n, Flow A m n ↔ Tests A T m n) ∧
      (∀ m n, Flow (liftModel ℝ A) m n ↔ Tests A T m n) := by
  obtain ⟨T,nn,cancel,spec⟩ := Projection.certificates (lhs A)
  refine ⟨T,fun m n => ?_,fun m n => ?_⟩
  · rw [flow_iff,spec]
    unfold Tests
    simp only [Rat.cast_id]
    rfl
  · rw [flow_iff]
    constructor
    · rintro ⟨x,hx⟩ w hw
      refine le_trans ?_ (cancel_cast A w (cancel w hw) x).le
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j)
        (Rat.cast_nonneg.mpr (nn w hw j))
    · exact Projection.real (lhs A) (lhs (liftModel ℝ A)) T spec
        (fun x => ⟨up A x,lhs_cast A x⟩) _

end SLC.FlowRows
