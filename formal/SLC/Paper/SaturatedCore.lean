import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith

/-!
# Lemma 22. Algebraic identities before and after removing a common factor

The algebra works over a domain. The selected rows are used through
equality of the two polynomial solution spaces. The Gram adjugate is
used through its defining product identity and symmetry.
-/

namespace SLC.Saturated

open Matrix
noncomputable section

variable {l r s : ℕ} {A : Type} [CommRing A]
  {L : Matrix (Fin l) (Fin s) A} {D : Matrix (Fin r) (Fin s) A}
  {K : Matrix (Fin s) (Fin s) A} {h : A}

/-- Polynomial projector with a possibly nonconstant scalar denominator. -/
structure Acts (L : Matrix (Fin l) (Fin s) A) (K : Matrix (Fin s) (Fin s) A)
    (h : A) : Prop where
  symm : Kᵀ = K
  kill : L * K = 0
  fixes : ∀ v, L *ᵥ v = 0 → K *ᵥ v = h • v

theorem Acts.square (p : Acts L K h) : K * K = h • K := by
  ext i j
  have e : L *ᵥ (fun a => K a j) = 0 := by
    funext a
    exact congrArg (fun M => M a j) p.kill
  exact congrFun (p.fixes _ e) i

theorem Acts.flip (p : Acts L K h) : Acts L (-K) (-h) := by
  refine ⟨by rw [transpose_neg, p.symm], by rw [Matrix.mul_neg, p.kill, neg_zero], ?_⟩
  intro v hv
  rw [neg_mulVec, p.fixes v hv, neg_smul]

/-- Clearing a row relation over the fraction field gives a relation
of this form over the original domain. -/
def RowsSpan (D : Matrix (Fin r) (Fin s) A) (L : Matrix (Fin l) (Fin s) A) : Prop :=
  ∀ i, ∃ (a : A) (w : Fin r → A), a ≠ 0 ∧ a • L i = w ᵥ* D

theorem same_kernel [NoZeroDivisors A] (span : RowsSpan D L)
    (select : ∀ i, ∃ j, D i = L j) (v : Fin s → A) :
    D *ᵥ v = 0 ↔ L *ᵥ v = 0 := by
  constructor
  · intro e
    funext i
    obtain ⟨a, w, ne, row⟩ := span i
    have z : a * (L i ⬝ᵥ v) = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, row, ← dotProduct_mulVec, e, dotProduct_zero]
    exact (mul_eq_zero.mp z).resolve_left ne
  · intro e
    funext i
    obtain ⟨j, h⟩ := select i
    change D i ⬝ᵥ v = 0
    rw [h]
    exact congrFun e j

def raw (D : Matrix (Fin r) (Fin s) A) (C : Matrix (Fin r) (Fin r) A) (a : A) :
    Matrix (Fin s) (Fin s) A := a • 1 - (Dᵀ * C) * D

theorem raw_acts (same : ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0)
    {C : Matrix (Fin r) (Fin r) A} {a : A}
    (sym : Cᵀ = C) (adj : (D * Dᵀ) * C = a • (1 : Matrix (Fin r) (Fin r) A)) :
    Acts L (raw D C a) a := by
  have kill : D * raw D C a = 0 := by
    rw [raw, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, adj, Matrix.smul_mul, Matrix.one_mul, sub_self]
  constructor
  · rw [raw, transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_mul,
      sym, transpose_transpose, Matrix.mul_assoc]
  · ext i j
    have z : D *ᵥ (fun t => raw D C a t j) = 0 := by
      funext t
      exact congrArg (fun M => M t j) kill
    exact congrFun ((same _).mp z) i
  · intro v e
    rw [raw, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, (same _).mpr e,
      mulVec_zero, sub_zero]

theorem Acts.descend [NoZeroDivisors A]
    {g : A} (ng : g ≠ 0) (p : Acts L (g • K) (g * h)) : Acts L K h := by
  constructor
  · have e := p.symm
    rw [transpose_smul] at e
    ext i j
    exact mul_left_cancel₀ ng (congrArg (fun M => M i j) e)
  · have e := p.kill
    rw [Matrix.mul_smul] at e
    ext i j
    exact (mul_eq_zero.mp (show g * (L * K) i j = 0 from
      congrArg (fun M => M i j) e)).resolve_left ng
  · intro v hv
    have e := p.fixes v hv
    rw [smul_mulVec, ← smul_smul] at e
    funext i
    exact mul_left_cancel₀ ng (congrFun e i)

/-- Numerator after removing a common factor has a Bézout identity. -/
def Primitive (K : Matrix (Fin s) (Fin s) A) : Prop :=
  ∃ w : Fin s → Fin s → A, ∑ i, ∑ j, w i j * K i j = 1

end
end SLC.Saturated
