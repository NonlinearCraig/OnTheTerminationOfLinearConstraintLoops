import SLC.Paper.IntegerLiftPrimitive

/-! A nonzero column minor suffices. Its normalized content is the modulus. -/

namespace SLC.IntegerLift
open Polynomial Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : Matrix κ ι ℤ[X]) (I : κ → ι)

noncomputable def determinant : ℤ[X] := (E.submatrix id I).det

noncomputable def modulus : ℕ := (determinant E I).content.natAbs

omit [Fintype ι] [DecidableEq ι] in
theorem modulus_eq : (modulus E I : ℤ) = (determinant E I).content := by
  rw [modulus,Int.natCast_natAbs,Int.abs_eq_normalize,normalize_content]

omit [Fintype ι] [DecidableEq ι] in
theorem modulus_pos (nz : (E.submatrix id I).det ≠ 0) : 0 < modulus E I := by
  exact Int.natAbs_pos.mpr (mt content_eq_zero_iff.mp nz)

omit [Fintype ι] [DecidableEq ι] in
theorem modulus_gcd : (modulus E I : ℤ) =
    (range ((determinant E I).natDegree+1)).gcd (determinant E I).coeff := by
  rw [modulus_eq]
  exact content_eq_gcd_range_succ _

omit [Fintype ι] [DecidableEq ι] in
theorem modulus_empty [IsEmpty κ] : modulus E I = 1 := by
  simp [modulus,determinant,Matrix.det_isEmpty]

noncomputable def includeCols : Matrix ι κ ℤ[X] :=
  Matrix.of fun i j => if i = I j then 1 else 0

omit [Fintype κ] [DecidableEq κ] in
theorem select_cols : E * includeCols I = E.submatrix id I := by
  ext i j : 2
  simp [Matrix.mul_apply,includeCols,mul_ite]

omit [Fintype ι] [DecidableEq ι] in
theorem scalar_matrix (p : ℤ[X]) (w : Word κ ℤ) (i : κ) :
    run (p • (1 : Matrix κ κ ℤ[X])) w i = act p (w i) := by
  unfold run
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem minor_lift (k : ℕ) (d : Word κ ℤ) :
    ∃ y : Word ι ℤ, Agree k (run E y) ((modulus E I : ℤ) • d) := by
  let G := E.submatrix id I
  choose w hw using fun i => primitive_block (isPrimitive_primPart (determinant E I)) k (d i)
  refine ⟨run (includeCols I * G.adjugate) w,?_⟩
  have e : E * (includeCols I * G.adjugate) =
      determinant E I • (1 : Matrix κ κ ℤ[X]) := by
    rw [← Matrix.mul_assoc,select_cols]
    exact Matrix.mul_adjugate G
  rw [← run_mul,e,modulus_eq]
  intro i t ht
  rw [scalar_matrix]
  have a : act (determinant E I) (w i) =
      (determinant E I).content • act (determinant E I).primPart (w i) := by
    conv_lhs => rw [eq_C_content_mul_primPart (determinant E I)]
    rw [act_mul,Module.End.mul_apply,act_C]
  rw [a,Pi.smul_apply,hw i t ht]
  rfl

end SLC.IntegerLift
