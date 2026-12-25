import SLC.Paper.SaturatedRows
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-! # The rank of the complementary projector is constant at every real point. -/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {l r s : ℕ} {B : Type} [Field B] [CharZero B]

private theorem rank_of_square (U : Matrix (Fin s) (Fin s) B)
    (a : B) (ne : a ≠ 0) (sq : U * U = a • U)
    (tr : U.trace = a * r) : U.rank = r := by
  have proj : LinearMap.IsProj (LinearMap.range U.mulVecLin) (a⁻¹ • U).toLin' := by
    constructor
    · intro v
      refine ⟨a⁻¹ • v, ?_⟩
      change U *ᵥ (a⁻¹ • v) = (a⁻¹ • U) *ᵥ v
      rw [mulVec_smul, smul_mulVec]
    · rintro _ ⟨x, rfl⟩
      change (a⁻¹ • U) *ᵥ U *ᵥ x = U *ᵥ x
      rw [smul_mulVec, mulVec_mulVec, sq, smul_mulVec, inv_smul_smul₀ ne]
  have e := proj.trace
  rw [trace_toLin'_eq, trace_smul, smul_eq_mul, tr, inv_mul_cancel_left₀ ne,
    Matrix.finrank_range_mulVecLin] at e
  exact (Nat.cast_injective (R := B) e).symm

variable {F : Type} [Field F] {D : Matrix (Fin r) (Fin s) F[X]} {g h : F[X]}
    {K : Matrix (Fin s) (Fin s) F[X]}

theorem Reduction.rank (q : Reduction D g K h) (f : F[X] →+* B) (ne : f h ≠ 0) :
    ((Q K h).map f).rank = r := by
  have p := q.acts (L := D) (fun _ => Iff.rfl)
  have e : (Q K h).map f = f h • (1 : Matrix (Fin s) (Fin s) B) - K.map f := by
    ext i j
    simp [Q, Matrix.one_apply, apply_ite f]
  apply rank_of_square _ (f h) ne
  · rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, p.square_map f,
      sub_self, sub_zero, smul_sub]
  · have tr := congrArg f q.trace
    rw [AddMonoidHom.map_trace, map_mul, map_sub, map_natCast, map_natCast] at tr
    rw [e, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, tr]
    ring

end
end SLC.Saturated
