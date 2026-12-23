import SLC.Paper.PencilBasisRight
import SLC.Paper.PencilBasisMinor

/-! The rational row-basis factorization, including a nonzero minor.
The zero-rank case uses the determinant of the empty square matrix. -/

namespace SLC.PencilBasis

open Polynomial Matrix Module

variable {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)

theorem rational_factorization :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℚ[X])
      (U : Matrix (Fin r) (Fin s) ℚ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      E = U * pencil A B ∧ pencil A B = V * E ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      ∃ J : Fin r → Fin n, (E.submatrix id J).det ≠ 0 := by
  classical
  obtain ⟨κ,pick,inj,span,ind⟩ := exists_linearIndependent' ℚ (modSlope A B)
  letI : Fintype κ := Fintype.ofInjective pick inj
  obtain ⟨U,hu,du⟩ := left_factor A B pick
  obtain ⟨V,hv,dv⟩ := right_factor A B pick span
  obtain ⟨J,hJ⟩ := basis_minor A B pick ind
  let E := rows A B pick
  let r := Fintype.card (Idx A B (κ := κ))
  let e : Fin r ≃ Idx A B (κ := κ) := (Fintype.equivFin _).symm
  refine ⟨r,E.submatrix e id,U.submatrix e id,V.submatrix id e,?_,?_,
    fun i j => degree_rows A B pick (e i) j, fun i j => du (e i) j, fun i j => dv i (e j),
    J ∘ e,?_⟩
  · unfold E
    rw [hu,submatrix_mul U _ e id id Function.bijective_id,submatrix_id_id]
  · rw [submatrix_mul_equiv V E id e id,submatrix_id_id]
    exact hv
  · change ((E.submatrix id J).submatrix e e).det ≠ 0
    rw [det_submatrix_equiv_self]
    exact hJ

end SLC.PencilBasis
