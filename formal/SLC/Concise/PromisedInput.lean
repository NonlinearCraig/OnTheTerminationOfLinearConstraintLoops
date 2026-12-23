import SLC.Concise.CommonTheorem

/-! # A computable promise reduction to the ordinary input encoding

Equality of the decoded matrices, including right hand sides, transfers
the statement about all real fibres. Agreement on integer runs alone
would not suffice here.
-/

namespace SLC.CommonMatrix
open Isolation Bit Coding

variable {n r : ℕ}

theorem roundtrip (P : Rows n r) : system P.toInput = P := by
  have a : (system P.toInput).lhs = P.lhs := by
    funext i
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change (∑ j, vec n (pick (matrixCode P.A) i.val) j * x j) +
      (∑ j, vec n (pick (matrixCode P.B) i.val) j * y j) = P.lhs i (x,y)
    rw [matrix_code,matrix_code,P.lhs_eq]
  have c : (system P.toInput).rhs = P.rhs := vec_code P.rhs
  exact (show system P.toInput = Rows.mk (system P.toInput).lhs (system P.toInput).rhs
    from rfl).trans (congrArg₂ Rows.mk a c)

def Promised (z : Input) : Prop :=
  ∃ (M : Fin z.1 → Vec z.1) (C : ℝ) (i : Fin z.1), 0 ≤ C ∧
    CloseTo M C (FE (system z)) ∧ Segment (FE (system z)) i ∧
    Binary (system z) ∧ Free (system z) i

theorem Two.reduce {M : Fin n → Vec n} {P : ℕ → Rows n r} {i : Fin n}
    (h : Two M P i) {α : Type} [Primcodable α] {A : α → Prop} (ha : Pi2 A) :
    ∃ f : α → Input, Computable f ∧
      (∀ x, ∃ p, f x = (P p).toInput) ∧
      ∀ x, Promised (f x) ∧ (A x ↔ ¬NT (f x)) := by
  obtain ⟨g,hg,red⟩ := h.2.2.2.2 ha
  obtain ⟨C,hc,all⟩ := h.2.1
  refine ⟨_,h.1.primitive.to_comp.comp hg,fun x => ⟨g x,rfl⟩,?_⟩
  intro x
  refine ⟨⟨M,C,i,hc,?_⟩,(red x).trans (not_congr (P (g x)).decode_nt.symm)⟩
  change CloseTo M C (FE (system (P (g x)).toInput)) ∧
    Segment (FE (system (P (g x)).toInput)) i ∧ Binary (system (P (g x)).toInput) ∧
    Free (system (P (g x)).toInput) i
  rw [roundtrip]
  exact all (g x)

/-- A Π₂⁰ upper bound on arbitrary inputs and promise-preserving hardness.
Every reduction lands in the very same one-coefficient family. -/
theorem two_complete :
    Pi2 (fun z => ¬NT z) ∧
    ∃ (n r : ℕ) (M : Fin n → Vec n) (P : ℕ → Rows n r) (i : Fin n), Two M P i ∧
      ∀ {α : Type} [Primcodable α] {A : α → Prop}, Pi2 A →
      ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
        ∀ x, Promised (f x) ∧ (A x ↔ ¬NT (f x)) := by
  obtain ⟨n,r,_,M,P,i,h,_⟩ := same_matrix (Q := 1) (b := 2) (fun _ _ => .reject)
  exact ⟨termination_upper,n,r,M,P,i,h,fun a => h.reduce a⟩

end SLC.CommonMatrix
