import SLC.Paper.RecurrenceProjectionDegree
import SLC.Paper.PencilBasis

/-!
# Lemma 66 for rational linear matrix pencils

The row basis of the transpose gives a factorization of P with a split
right factor. Its order equals the rank over the fraction field of ℚ[X].
The projection has degree at most m+1 and its multiplier at most m+2r,
where m is the number of equations and r is the generic rank.
-/

namespace SLC.RecurrenceProjection

open Matrix Polynomial PencilBasis

noncomputable section

variable {m n r : ℕ}

def order (P : Matrix (Fin m) (Fin n) ℚ[X]) : ℕ := (P.map toField).rank

private theorem inverse_of_basis {E : Matrix (Fin r) (Fin m) ℚ[X]}
    {U : Matrix (Fin r) (Fin n) ℚ[X]} {V : Matrix (Fin n) (Fin r) ℚ[X]}
    {P : Matrix (Fin n) (Fin m) ℚ[X]} (hE : E = U*P) (hP : P = V*E)
    {J : Fin r → Fin m} (nz : (E.submatrix id J).det ≠ 0) : U*V = 1 := by
  have e : (U*V)*E = E := by rw [Matrix.mul_assoc,← hP,← hE]
  have h : (U*V) * E.submatrix id J = E.submatrix id J := by
    have eq := congrArg (fun N => N.submatrix id J) e
    simpa only [submatrix_mul (U*V) E id id J Function.bijective_id,submatrix_id_id] using eq
  have eq := congrArg (fun M => M * (E.submatrix id J).adjugate) h
  simp only [Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,Matrix.mul_one] at eq
  ext i j : 1
  exact mul_left_cancel₀ nz (congrArg (fun M => M i j) eq)

private theorem basis_order {E : Matrix (Fin r) (Fin m) ℚ[X]}
    {U : Matrix (Fin r) (Fin n) ℚ[X]} {V : Matrix (Fin n) (Fin r) ℚ[X]}
    {P : Matrix (Fin m) (Fin n) ℚ[X]} (hE : E = U*Pᵀ) (hP : Pᵀ = V*E)
    {J : Fin r → Fin m} (nz : (E.submatrix id J).det ≠ 0) : order P = r := by
  have rank := (independent_of_minor
    (mapped_minor toField (IsFractionRing.injective ℚ[X] Qz) nz)).rank_matrix
  rw [Fintype.card_fin] at rank
  have e : order P = (Pᵀ.map toField).rank :=
    (Matrix.rank_transpose (P.map toField)).symm
  rw [e,← rank]
  apply le_antisymm
  · rw [hP,Matrix.map_mul]
    exact Matrix.rank_mul_le_right _ _
  · rw [hE,Matrix.map_mul]
    exact Matrix.rank_mul_le_right _ _

theorem degree_delta (A B : Matrix (Fin m) (Fin n) ℚ)
    (J : Fin r → Fin m) (I : Fin r → Fin n) :
    ((pencil A B).submatrix J I).det.natDegree ≤ r := by
  simpa only [mul_one] using degree_minor (P := pencil A B)
    (fun i j => degree_linear (A i j) (B i j)) J I

theorem lemma66 (A B : Matrix (Fin m) (Fin n) ℚ) :
    let P := pencil A B
    let r := order P
    BoundedProjection P r (m+1) (m+2*r) := by
  obtain ⟨r,E,U,V,hE,hP,dE,dU,dV,J,nz⟩ := rational_factorization Aᵀ Bᵀ
  change E = U * (pencil A B)ᵀ at hE
  change (pencil A B)ᵀ = V * E at hP
  have h : pencil A B = Eᵀ * Vᵀ := by
    rw [← transpose_mul,← hP,transpose_transpose]
  have inv : Vᵀ * Uᵀ = 1 := by
    rw [← transpose_mul,inverse_of_basis hE hP nz,transpose_one]
  dsimp only
  rw [basis_order hE hP nz,show m+2*r = r*1 + (m+r*1) by omega]
  exact of_factorization Eᵀ Vᵀ Uᵀ h inv (fun i j => dE j i) (fun i j => dV j i) (fun i j => dU j i)

/-- A direct form with the selected minor. It holds even if the selected
determinant vanishes. The recurrence application picks a nonzero one. -/
theorem for_minor (A B : Matrix (Fin m) (Fin n) ℚ)
    (J : Fin (order (pencil A B)) → Fin m) (I : Fin (order (pencil A B)) → Fin n) :
    ∃ R Z, Projects (pencil A B) R Z ((pencil A B).submatrix J I).det ∧
      (∀ i j, (R i j).natDegree ≤ m+1) ∧
      (∀ i j, (Z i j).natDegree ≤ m+2*order (pencil A B)) ∧
      ((pencil A B).submatrix J I).det.natDegree ≤ order (pencil A B) := by
  obtain ⟨R,hR,h⟩ := lemma66 A B
  obtain ⟨Z,ok,hZ⟩ := h J I
  exact ⟨R,Z,ok,hR,hZ,degree_delta A B J I⟩

theorem lemma66_integer (A B : Matrix (Fin m) (Fin n) ℤ) :
    let P := pencil A B
    let r := genericRank P
    BoundedProjection (P.map liftQ) r (m+1) (m+2*r) := by
  change BoundedProjection ((pencil A B).map liftQ) (order ((pencil A B).map liftQ)) _
    (m+2*order ((pencil A B).map liftQ))
  rw [cast_pencil]
  exact lemma66 _ _

/-- The distinguished scale coordinate of the free projection vanishes. -/
theorem Projects.scale {P : Matrix (Fin m) (Fin n) ℚ[X]} {R : Matrix (Fin n) (Fin n) ℚ[X]}
    {Z : Matrix (Fin n) (Fin m) ℚ[X]} {δ : ℚ[X]} (h : Projects P R Z δ)
    (i : Fin m) (t : Fin n) (row : ∀ j, P i j = if j = t then X-1 else 0) (j : Fin n) :
    (1-R) t j = 0 := by
  have e := congrArg (fun M => M i j) h.free.1
  have hz : (X : ℚ[X])-1 ≠ 0 := by
    intro eq
    have z := congrArg (Polynomial.eval 0) eq
    simp at z
  simp only [Matrix.mul_apply,row,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Matrix.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left hz

end
end SLC.RecurrenceProjection
