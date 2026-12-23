import SLC.Paper.SaturatedValues
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Prod

/-!
# Gram adjugate and primitive numerator in Lemma 22

The determinant, adjugate, common factor, and coprimality witness are
constructed over the original coefficient field. No generic evaluation
or continuity argument is needed for the projector identities.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

private theorem bezout {I A : Type} [Fintype I] [EuclideanDomain A] (v : I → A)
    (s : Finset I) :
    ∃ g, (∀ i ∈ s, g ∣ v i) ∧ ∃ w : I → A, ∑ i, w i * v i = g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, 0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g, dvd, w, e⟩ := ih
    refine ⟨EuclideanDomain.gcd g (v i), ?_, fun j => EuclideanDomain.gcdA g (v i) * w j +
      if j = i then EuclideanDomain.gcdB g (v i) else 0, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact EuclideanDomain.gcd_dvd_right _ _
      · exact (EuclideanDomain.gcd_dvd_left _ _).trans (dvd j h)
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, e, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, EuclideanDomain.gcd_eq_gcd_ab]
      rw [mul_comm g, mul_comm (v i)]

variable {l r s : ℕ} {F : Type} [Field F]

def gram (D : Matrix (Fin r) (Fin s) F[X]) := D * Dᵀ
def numerator (D : Matrix (Fin r) (Fin s) F[X]) :=
  raw D (gram D).adjugate (gram D).det

theorem numerator_trace (D : Matrix (Fin r) (Fin s) F[X]) :
    (numerator D).trace = (gram D).det * ((s : F[X]) - r) := by
  rw [numerator, raw, trace_sub, trace_mul_cycle, gram, Matrix.mul_adjugate,
    trace_smul, trace_smul, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul, ← mul_sub]

theorem numerator_acts {L : Matrix (Fin l) (Fin s) F[X]}
    {D : Matrix (Fin r) (Fin s) F[X]} (same : ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0) :
    Acts L (numerator D) (gram D).det := by
  apply raw_acts same _ (Matrix.mul_adjugate (gram D))
  rw [adjugate_transpose, gram, transpose_mul, transpose_transpose]

/-- A factorization with a Bézout witness characterizes the common
factor of the entries up to multiplication by a nonzero constant. -/
structure Reduction (D : Matrix (Fin r) (Fin s) F[X]) (g : F[X])
    (K : Matrix (Fin s) (Fin s) F[X]) (h : F[X]) : Prop where
  nonzero : g ≠ 0
  numer : numerator D = g • K
  denom : (gram D).det = g * h
  primitive : Primitive K

variable {D : Matrix (Fin r) (Fin s) F[X]} {g h : F[X]}
    {K : Matrix (Fin s) (Fin s) F[X]}

theorem Reduction.acts {L : Matrix (Fin l) (Fin s) F[X]} (q : Reduction D g K h)
    (same : ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0) : Acts L K h := by
  have p := numerator_acts same
  rw [q.numer, q.denom] at p
  exact p.descend q.nonzero

theorem Reduction.trace (q : Reduction D g K h) : K.trace = h * ((s : F[X]) - r) := by
  have e := numerator_trace D
  rw [q.numer, trace_smul, smul_eq_mul, q.denom, mul_assoc] at e
  exact mul_left_cancel₀ q.nonzero e

theorem Reduction.flip (q : Reduction D g K h) : Reduction D (-g) (-K) (-h) := by
  obtain ⟨w, eq⟩ := q.primitive
  refine ⟨neg_ne_zero.mpr q.nonzero, by rw [q.numer, neg_smul, smul_neg, neg_neg],
    by rw [q.denom, neg_mul_neg], fun i j => -w i j, ?_⟩
  simp only [Matrix.neg_apply, neg_mul_neg, eq]

theorem reduce [CharZero F] (D : Matrix (Fin r) (Fin s) F[X])
    (lt : r < s) (ne : (gram D).det ≠ 0) : ∃ g K h, Reduction D g K h := by
  have diff : ((s : F) - r) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne')
  let inv : F[X] := C ((s : F) - r)⁻¹
  have one : ((s : F[X]) - r) * inv = 1 := by
    rw [show ((s : F[X]) - r) = C ((s : F) - r) by simp, ← C_mul, mul_inv_cancel₀ diff, C_1]
  obtain ⟨g, divs, w, e⟩ := bezout (fun p : Fin s × Fin s => numerator D p.1 p.2)
    Finset.univ
  choose Y hy using fun i j => divs (i,j) (Finset.mem_univ _)
  let K : Matrix (Fin s) (Fin s) F[X] := Matrix.of Y
  have num : numerator D = g • K := Matrix.ext fun i j => hy i j
  have de : (gram D).det = g * (K.trace * inv) := by
    rw [← mul_assoc, ← smul_eq_mul g K.trace, ← trace_smul, ← num, numerator_trace, mul_assoc,
      one, mul_one]
  have ng : g ≠ 0 := left_ne_zero_of_mul (de ▸ ne)
  refine ⟨g, K, K.trace * inv, ng, num, de, fun i j => w (i,j), ?_⟩
  rw [Fintype.sum_prod_type, num] at e
  apply mul_left_cancel₀ ng
  rw [mul_one, Finset.mul_sum]
  simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul] at e ⊢
  simpa only [mul_left_comm g] using e

end
end SLC.Saturated
