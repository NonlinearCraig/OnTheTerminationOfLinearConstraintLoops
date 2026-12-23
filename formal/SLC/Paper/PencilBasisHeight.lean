import SLC.Paper.PencilBasisReplace
import SLC.Paper.PencilBasis

/-!
# Lemma 34 with bounded integral entries

Only the constant block is replaced. The constant change-of-basis
matrix preserves the degree-one bound on the reverse multiplier.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

variable {s n H : ℕ} {A B : Matrix (Fin s) (Fin n) ℤ}

private theorem transfer_minor {ι : Type} [DecidableEq ι] [Fintype ι]
    {L : Matrix ι (Fin n) ℚ[X]} {E : Matrix ι (Fin n) ℤ[X]} {D : Matrix ι ι ℚ[X]}
    (eq : L = D * E.map liftQ) {J : ι → Fin n} (hJ : (L.submatrix id J).det ≠ 0) :
    (E.submatrix id J).det ≠ 0 := by
  intro h
  apply hJ
  have e := congrArg liftQ h
  rw [RingHom.map_det,map_zero] at e
  change ((E.submatrix id J).map liftQ).det = 0 at e
  rw [eq,submatrix_mul D _ id id J Function.bijective_id,det_mul,submatrix_map,e,mul_zero]

private theorem reverse_degree {ι : Type} [Fintype ι]
    {V : Matrix (Fin s) ι ℚ[X]} {D : Matrix ι ι ℚ[X]}
    (hv : ∀ i j, (V i j).natDegree ≤ 1) (hd : ∀ i j, (D i j).natDegree ≤ 0) (i j) :
    ((V*D) i j).natDegree ≤ 1 := by
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  exact fun k _ => natDegree_mul_le.trans (Nat.add_le_add (hv i k) (hd k j))

theorem bounded_basis (h : Bounded A B H) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℤ[X])
      (U : Matrix (Fin r) (Fin s) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      E = U * pencil A B ∧ (pencil A B).map liftQ = V * E.map liftQ ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      (∀ i j k, ((U i j).coeff k).natAbs ≤ multBound n H) ∧
      (∀ i j k, ((E i j).coeff k).natAbs ≤ rowBound s n H) ∧
      ∃ J : Fin r → Fin n, (E.submatrix id J).det ≠ 0 := by
  classical
  obtain ⟨u,hu⟩ := small_constants h
  obtain ⟨κ,pick,inj,span,ind⟩ := exists_linearIndependent' ℚ (modSlope (overQ A) (overQ B))
  letI : Fintype κ := Fintype.ofInjective pick inj
  obtain ⟨V,hv,dv⟩ := right_factor (overQ A) (overQ B) pick span
  obtain ⟨J,hJ⟩ := basis_minor (overQ A) (overQ B) pick ind
  obtain ⟨D,eq,dd⟩ := constant_change pick hu
  have nz := transfer_minor eq hJ
  let E := smallE A B pick u
  let U := smallU A B pick u
  let r := Fintype.card (Both A B κ)
  let e : Fin r ≃ Both A B κ := (Fintype.equivFin _).symm
  refine ⟨r,E.submatrix e id,U.submatrix e id,(V*D).submatrix id e,?_,?_,
    fun i j => smallE_degree pick hu (e i) j,fun i j => smallU_degree pick hu (e i) j,
    fun i j => reverse_degree dv dd i (e j), fun i j k => smallU_height pick hu (e i) j k,
    fun i j k => smallE_height pick hu h (e i) j k,J ∘ e,?_⟩
  · change (U * pencil A B).submatrix e id = _
    rw [submatrix_mul U _ e id id Function.bijective_id,submatrix_id_id]
  · rw [← submatrix_map,submatrix_mul_equiv (V*D) (E.map liftQ) id e id,
      submatrix_id_id,Matrix.mul_assoc,cast_pencil]
    exact hv.trans (congrArg (V * ·) eq)
  · change ((E.submatrix id J).submatrix e e).det ≠ 0
    rw [det_submatrix_equiv_self]
    exact nz

end
end SLC.PencilBasis
