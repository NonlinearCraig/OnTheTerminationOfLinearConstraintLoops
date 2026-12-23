import SLC.Paper.PencilBasisLeading

/-! Both the constant and linear residuals use the same constant basis.
Consequently the reverse multiplier has degree at most one. -/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

variable {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)
  {κ : Type} [Fintype κ] (pick : κ → Fin s)

def reverseRow (p q : ConstIdx A B → ℚ) (c : κ → ℚ) : Idx A B (κ := κ) → ℚ[X] :=
  Sum.elim (fun l => C (p l) + C (q l)*X) (fun l => C (c l))

private theorem expand_vector {D : Matrix (Fin s) (Fin n) ℚ}
    {p : ConstIdx A B → ℚ} {c : κ → ℚ} {i : Fin s}
    (hp : ∑ k, p k • constant A B k = D.row i - ∑ l, c l • D.row (pick l)) (j : Fin n) :
    C (D i j) = (∑ k, C (p k)*C (constant A B k j)) + ∑ l, C (c l)*C (D (pick l) j) := by
  have h := congrFun (sub_eq_iff_eq_add.mp hp.symm) j
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row_apply] at h
  rw [h,map_add,map_sum,map_sum]
  simp only [map_mul]

theorem reverse_identity {p q : ConstIdx A B → ℚ} {c : κ → ℚ} {i : Fin s}
    (hp : ∑ k, p k • constant A B k = A.row i - ∑ l, c l • A.row (pick l))
    (hq : ∑ k, q k • constant A B k = B.row i - ∑ l, c l • B.row (pick l)) (j : Fin n) :
    pencil A B i j = ∑ k, reverseRow A B p q c k * rows A B pick k j := by
  rw [Fintype.sum_sum_type]
  simp only [rows,reverseRow,pencil,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  rw [expand_vector A B pick hp j,expand_vector A B pick hq j]
  simp only [add_mul,mul_add,Finset.sum_mul,Finset.sum_add_distrib]
  have central :
      (∑ k, C (q k)*X*C (constant A B k j)) =
        ∑ k, C (q k)*C (constant A B k j)*X :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [central]
  simp only [mul_assoc]
  ring

theorem right_factor
    (hs : Submodule.span ℚ (Set.range (modSlope A B ∘ pick)) =
      Submodule.span ℚ (Set.range (modSlope A B))) :
    ∃ V : Matrix (Fin s) (Idx A B (κ := κ)) ℚ[X],
      pencil A B = V * rows A B pick ∧ ∀ i j, (V i j).natDegree ≤ 1 := by
  choose c hc hd using residuals A B pick hs
  choose p hp using fun i => constant_span A B (hc i)
  choose q hq using fun i => constant_span A B (hd i)
  refine ⟨Matrix.of (fun i => reverseRow A B (p i) (q i) (c i)),?_,?_⟩
  · ext i j : 1
    exact reverse_identity A B pick (hp i) (hq i) j
  · rintro i (j|j)
    · exact degree_linear _ _
    · simp [reverseRow]

end
end SLC.PencilBasis
