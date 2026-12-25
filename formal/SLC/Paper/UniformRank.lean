import SLC.Paper.UniformPrograms

/-! Every nonsingular basis of either program has order at most r+1.
In particular the polynomial estimates for fixed bases do not acquire
a factor linear in the total number of columns in their bit widths. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated
open PencilBasis (liftQ)
noncomputable section

variable {s k r n d H : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {F : Type} [Field F]

omit [Fintype I] in
theorem rank_add (A B : Matrix I J F) : (A+B).rank ≤ A.rank + B.rank := by
  have he : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x,rfl⟩
    change (A+B) *ᵥ x ∈ _
    rw [add_mulVec]
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  apply (Submodule.finrank_mono he).trans
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem rank_sub (A : Matrix I J F) (B : Block I J k) :
    (A.submatrix B.row B.col).rank ≤ A.rank := by
  classical
  let U : Matrix (Fin k) I F := Matrix.of fun i j => if B.row i = j then 1 else 0
  let V : Matrix J (Fin k) F := Matrix.of fun i j => if i = B.col j then 1 else 0
  have eq : A.submatrix B.row B.col = U * A * V := by
    ext i j
    simp [U,V,Matrix.mul_apply,ite_mul,mul_ite]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem block_order (P : Program I J) (B : Block I J k) (f : ℤ[X] →+* F)
    (ne : f (P.den B) ≠ 0) : k ≤ (P.mat.map f).rank := by
  have he : ((P.matrix B).map f).rank = k := by
    rw [rank_of_isUnit,Fintype.card_fin]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [show ((P.matrix B).map f).det = f (P.matrix B).det from (RingHom.map_det f _).symm]
    exact isUnit_iff_ne_zero.mpr ne
  exact he.symm.le.trans (rank_sub (P.mat.map f) B)

variable (R : Matrix (Fin s) (Fin s) ℤ[X]) (v : Fin s → ℤ) (f : ℤ[X] →+* F)

theorem phi_rank :
    ((phiLP R v).mat.map f).rank ≤ (R.map f).rank + 1 := by
  let U : Matrix (Option (Fin s)) (Fin s) F :=
    Matrix.of fun i j => if i = some j then 1 else 0
  let w : Option (Fin s) → F := fun i => Option.elim i 1 (fun _ => 0)
  let t : Fin s → F := fun _ => 1
  have eq : (phiLP R v).mat.map f = U * R.map f + Matrix.vecMulVec w t := by
    ext i j
    cases i <;> simp [phiLP,U,w,t,Matrix.mul_apply,ite_mul,Matrix.vecMulVec]
  rw [eq]
  exact (rank_add _ _).trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_vecMulVec_le _ _))

theorem eta_rank :
    ((etaLP R).mat.map f).rank ≤ (R.map f).rank + 1 := by
  let V : Matrix (Fin s) (Option (Fin s)) F :=
    Matrix.of fun i j => Option.elim j 1 (fun l => if i = l then 1 else 0)
  have eq : (etaLP R).mat.map f = (phiLP R 0).mat.map f * V := by
    ext i j
    cases j <;> simp [etaLP,V,Matrix.mul_apply,mul_ite]
  rw [eq]
  exact (rank_mul_le_left _ _).trans (phi_rank R 0 f)

def atReal (t : ℝ) := (eval₂RingHom (Rat.castHom ℝ) t).comp liftQ

theorem normalized_rank {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]} {L : Matrix (Fin n) (Fin s) ℚ[X]}
    (p : Normalization K h c U a d H) (t : ℝ) (fib : Fiber L r K h (Rat.castHom ℝ) t) :
    ((Q U a).map (atReal t)).rank ≤ r := by
  let e := eval₂RingHom (Rat.castHom ℝ) t
  have he : (Q U a).map (atReal t) =
      (e (C c) • (1 : Matrix (Fin s) (Fin s) ℝ)) * (Q K h).map e := by
    change ((Q U a).map liftQ).map e = _
    rw [p.complement,Matrix.smul_mul,Matrix.one_mul]
    ext i j
    simp
  rw [he]
  exact (rank_mul_le_right _ _).trans_eq fib.rank

end
end SLC.Uniform
