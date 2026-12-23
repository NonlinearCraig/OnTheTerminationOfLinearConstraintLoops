import SLC.Paper.SaturatedNecessary
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lemma 22 and Theorem 24 in the generic rank convention

The independent original rows have exactly the rank of the pencil over
the fraction field. A primitive factorization has the universal divisibility
property of the gcd of the numerator entries.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {n r s : ℕ} {F : Type} [Field F]
  {L : Matrix (Fin n) (Fin s) F[X]} {D : Matrix (Fin r) (Fin s) F[X]}
  {g h : F[X]} {K : Matrix (Fin s) (Fin s) F[X]}

theorem Reduction.gcd_iff (q : Reduction D g K h) (a : F[X]) :
    a ∣ g ↔ ∀ i j, a ∣ numerator D i j := by
  constructor
  · intro div i j
    rw [q.numer, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left div _
  · intro div
    obtain ⟨w, hw⟩ := q.primitive
    have eq : g = ∑ i, ∑ j, w i j * numerator D i j := by
      rw [q.numer]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ g, ← Finset.mul_sum, hw, mul_one]
    rw [eq]
    exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (div i j) _

def genericRank (L : Matrix (Fin n) (Fin s) F[X]) :=
  (L.map (algebraMap F[X] (FractionRing F[X]))).rank

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem Selected.generic_rank (sel : Selected L D) : genericRank L = r := by
  let E := FractionRing F[X]
  let f : F[X] →+* E := algebraMap _ _
  have inj : Function.Injective f := IsFractionRing.injective _ _
  have ne : f (gram D).det ≠ 0 := (map_ne_zero_iff f inj).mpr sel.independent.gram_ne
  have gr : ((gram D).map f).rank = r := by
    rw [rank_of_isUnit, Fintype.card_fin]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      change (f.mapMatrix (gram D)).det ≠ 0
      rw [← RingHom.map_det]
      exact ne))
  have dr : (D.map f).rank = r := by
    apply le_antisymm (rank_le_height _)
    rw [gram, Matrix.map_mul] at gr
    exact gr.symm.le.trans (Matrix.rank_mul_le_left _ _)
  change (L.map f).rank = r
  apply le_antisymm
  · let U := L * (Dᵀ * (gram D).adjugate)
    have e : (gram D).det • L = U * D := by
      have hz := (numerator_acts sel.same).kill
      rw [numerator, raw, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
        sub_eq_zero] at hz
      exact hz
    have eq : L.map f = (f (gram D).det)⁻¹ • U.map f * D.map f := by
      rw [Matrix.smul_mul, ← Matrix.map_mul, ← e]
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, inv_mul_cancel_left₀ ne]
    rw [eq]
    exact (Matrix.rank_mul_le_right _ _).trans_eq dr
  · choose pick hp using sel.rows
    let T : Matrix (Fin r) (Fin n) E := Matrix.of fun i => Pi.single (pick i) 1
    have eq : D.map f = T * L.map f := by
      apply Matrix.ext
      intro i j
      simp [T, Matrix.mul_apply, Pi.single_apply, ite_mul, hp]
    rw [eq] at dr
    exact dr.symm.le.trans (Matrix.rank_mul_le_right _ _)

/-- The generic rank condition alone suffices to run the saturation construction. -/
theorem lemma22_generic (L : Matrix (Fin n) (Fin s) F[X]) (lt : genericRank L < s)
    (e : F →+* ℝ) :
    ∃ D : Matrix (Fin (genericRank L)) (Fin s) F[X], ∃ g K h,
      Selected L D ∧ Reduction D g K h ∧ Acts L K h ∧ ∀ t, Fiber L (genericRank L) K h e t := by
  obtain ⟨r, _, D, sel⟩ := select L
  have eq := sel.generic_rank
  subst r
  obtain ⟨g, K, h, red, p, fib⟩ := lemma22 sel lt e
  exact ⟨D, g, K, h, sel, red, p, fib⟩

end
end SLC.Saturated
