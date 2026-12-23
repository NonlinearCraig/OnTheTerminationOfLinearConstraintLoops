import SLC.Paper.SignsFrozenDefs

/-! Verification of the frozen-sum matrix, uniformly for fields and integer grids. -/

namespace SLC.Separations
open Finset

namespace Freeze

variable {d r : ℕ}

theorem A (u : Fin r → Row d) (i : Fin r) (j : Fin d) :
    (rows u).A i j = (u i).2.1 j := by
  change (∑ k, (u i).2.1 k * Rows.unitVec j k) + (∑ k, (u i).2.2 k * (0 : Vec d) k) = _
  simp [Rows.unitVec,mul_ite]

theorem B (u : Fin r → Row d) (i : Fin r) (j : Fin d) :
    (rows u).B i j = (u i).2.2 j := by
  change (∑ k, (u i).2.1 k * (0 : Vec d) k) + (∑ k, (u i).2.2 k * Rows.unitVec j k) = _
  simp [Rows.unitVec,mul_ite]

variable {K : Type} [CommRing K]

theorem eval_join (P Q : Loop) (t : ℤ) (v : Vec P.dim) (w : Vec Q.dim)
    (x : Fin (P.dim+Q.dim+1) → K) :
    (∑ j, (join P Q t v w j : K) * x j) =
      (t : K) * x 0 + ((∑ j, (v j : K) * leftPart P Q x j) +
        ∑ j, (w j : K) * rightPart P Q x j) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [join, leftPart, rightPart, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right]

end Freeze

open Freeze

/-- Each edge preserves the first scale h, and the complementary scale
s−h is then preserved too. At zero scale both blocks are homogeneous. -/
theorem scaled_frozen {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P Q : Loop) (s : K) (x y : Fin (P.dim+Q.dim+1) → K) :
    Scaled (frozen P Q) s x y ↔
      0 ≤ x 0 ∧ x 0 ≤ s ∧ y 0 = x 0 ∧
      Scaled P (x 0) (leftPart P Q x) (leftPart P Q y) ∧
      Scaled Q (s-x 0) (rightPart P Q x) (rightPart P Q y) := by
  have rhs {d r : ℕ} (u : Fin r → Row d) (i) : (rows u).rhs i = (u i).1 := rfl
  unfold Scaled
  simp only [rhs, frozen, Freeze.A, Freeze.B, Fin.forall_fin_add,
    specs, Fin.append_left, Fin.append_right]
  simp [Fin.forall_fin_succ, eval_join]
  constructor
  · rintro ⟨⟨h0,h1,h2,h3⟩,p,q⟩
    exact ⟨h0,h1,le_antisymm h3 h2,fun i => by linarith only [p i],
      fun j => by linarith only [q j]⟩
  · rintro ⟨h0,h1,h,p,q⟩
    exact ⟨⟨h0,h1,h.ge,h.le⟩,fun i => by linarith only [p i],
      fun j => by linarith only [q j]⟩


/-- The extra coefficients are 0, 1, −1 and signed copies of input
right-hand sides. The maximum magnitude therefore does not grow above H. -/
theorem frozen_bounded_entries {P Q : Loop} {H : ℕ} (h : 1 ≤ H)
    (hp : BoundedEntries P H) (hq : BoundedEntries Q H) :
    BoundedEntries (frozen P Q) H := by
  have rhs {d r : ℕ} (u : Fin r → Row d) (i) : (rows u).rhs i = (u i).1 := rfl
  simp only [BoundedEntries, frozen, Freeze.A, Freeze.B, rhs, Fin.forall_fin_succ]
  simp only [Fin.forall_fin_add, specs, Fin.append_left, Fin.append_right]
  simp [Fin.forall_fin_succ, join, h, fun i => (hp i).1,
    fun i => (hp i).2.1, fun i => (hp i).2.2, fun i => (hq i).1,
    fun i => (hq i).2.1, fun i => (hq i).2.2]

end SLC.Separations
