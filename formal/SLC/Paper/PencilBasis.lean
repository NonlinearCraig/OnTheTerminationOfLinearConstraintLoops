import SLC.Paper.PencilBasisClear
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lemma 34, polynomial row basis

The generic rank is the rank over the fraction field of ℚ[X]. The theorem
contains both matrix identities, the identity UV = 1, the three degree
estimates, independence over that field and a nonzero column minor.
This is an existence proof. It does not estimate coefficient bit sizes
or the cost of finding the matrices.
-/

namespace SLC.PencilBasis

open Polynomial Matrix

noncomputable section

abbrev Qz := FractionRing ℚ[X]
def toField : ℚ[X] →+* Qz := algebraMap ℚ[X] Qz

variable {r s n : ℕ}

def generic (M : Matrix (Fin s) (Fin n) ℤ[X]) := (M.map liftQ).map toField
def genericRank (M : Matrix (Fin s) (Fin n) ℤ[X]) := (generic M).rank

theorem independent_of_minor {R : Type} [CommRing R] [IsDomain R]
    {E : Matrix (Fin r) (Fin n) R} {J : Fin r → Fin n}
    (h : (E.submatrix id J).det ≠ 0) : LinearIndependent R E.row := by
  have hi : LinearIndependent R (E.submatrix id J).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  apply Matrix.vecMul_injective_iff.mp
  intro a b hab
  apply (Matrix.vecMul_injective_iff.mpr hi)
  exact funext fun i => congrFun hab (J i)

theorem mapped_minor {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f)
    {E : Matrix (Fin r) (Fin n) R} {J : Fin r → Fin n}
    (h : (E.submatrix id J).det ≠ 0) : ((E.map f).submatrix id J).det ≠ 0 := by
  intro hz
  apply h
  apply hf
  rw [RingHom.map_det,map_zero]
  rw [submatrix_map] at hz
  exact hz

theorem generic_independent {E : Matrix (Fin r) (Fin n) ℤ[X]} {J : Fin r → Fin n}
    (h : (E.submatrix id J).det ≠ 0) : LinearIndependent Qz (generic E).row :=
  independent_of_minor (mapped_minor toField (IsFractionRing.injective ℚ[X] Qz)
    (mapped_minor liftQ liftQ_injective h))

theorem UV {E : Matrix (Fin r) (Fin n) ℤ[X]} {M : Matrix (Fin s) (Fin n) ℤ[X]}
    {U : Matrix (Fin r) (Fin s) ℤ[X]} {V : Matrix (Fin s) (Fin r) ℚ[X]}
    (hE : E = U*M) (hM : M.map liftQ = V*E.map liftQ) {J : Fin r → Fin n}
    (hJ : (E.submatrix id J).det ≠ 0) : U.map liftQ * V = 1 := by
  have hi := independent_of_minor (mapped_minor liftQ liftQ_injective hJ)
  have h : (U.map liftQ * V) * E.map liftQ = (1 : Matrix (Fin r) (Fin r) ℚ[X]) * E.map liftQ := by
    rw [Matrix.mul_assoc,← hM,← Matrix.map_mul,← hE,Matrix.one_mul]
  ext i j : 1
  have eq : vecMul ((U.map liftQ * V).row i) (E.map liftQ) =
      vecMul ((1 : Matrix (Fin r) (Fin r) ℚ[X]).row i) (E.map liftQ) :=
    congrArg (fun P => Matrix.row P i) h
  exact congrFun (Matrix.vecMul_injective_iff.mpr hi eq) j

theorem exact_rank {E : Matrix (Fin r) (Fin n) ℤ[X]} {M : Matrix (Fin s) (Fin n) ℤ[X]}
    {U : Matrix (Fin r) (Fin s) ℤ[X]} {V : Matrix (Fin s) (Fin r) ℚ[X]}
    (hE : E = U*M) (hM : M.map liftQ = V*E.map liftQ) {J : Fin r → Fin n}
    (hJ : (E.submatrix id J).det ≠ 0) : genericRank M = r := by
  have h := (generic_independent hJ).rank_matrix
  rw [Fintype.card_fin] at h
  have hm : generic M = V.map toField * generic E := by
    unfold generic
    rw [hM,Matrix.map_mul]
  have he : generic E = generic U * generic M := by
    unfold generic
    rw [hE,Matrix.map_mul,Matrix.map_mul]
  rw [genericRank,← h]
  apply le_antisymm
  · rw [hm]
    exact Matrix.rank_mul_le_right _ _
  · rw [he]
    exact Matrix.rank_mul_le_right _ _

theorem lemma34 (A B : Matrix (Fin s) (Fin n) ℤ) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℤ[X])
      (U : Matrix (Fin r) (Fin s) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      genericRank (pencil A B) = r ∧ r ≤ s ∧ r ≤ n ∧
      E = U * pencil A B ∧ (pencil A B).map liftQ = V * E.map liftQ ∧
      U.map liftQ * V = 1 ∧ LinearIndependent Qz (generic E).row ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      ∃ J : Fin r → Fin n, (E.submatrix id J).det ≠ 0 := by
  obtain ⟨r,E,U,V,hE,hM,de,du,dv,J,hJ⟩ := integral_factorization A B
  have h := exact_rank hE hM hJ
  refine ⟨r,E,U,V,h,?_,?_,hE,hM,UV hE hM hJ,generic_independent hJ,de,du,dv,J,hJ⟩
  · rw [← h,genericRank]
    simpa using (generic (pencil A B)).rank_le_card_height
  · rw [← h,genericRank]
    simpa using (generic (pencil A B)).rank_le_card_width

end
end SLC.PencilBasis
