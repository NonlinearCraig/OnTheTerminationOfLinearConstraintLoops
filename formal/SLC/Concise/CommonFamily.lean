import SLC.Concise.CommonMatrix
import SLC.Concise.Bit

/-! # The single coefficient and bit survive the common-matrix embedding -/

namespace SLC.CommonMatrix
open Isolation Bit Separations.Sync

variable {n d r s : ℕ}

private theorem distinct (i : Fin n) (j : Fin d) : Fin.castAdd d i ≠ Fin.natAdd n j := by
  intro h
  have e := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at e
  omega

theorem free_left (P : Rows n r) (Q : Rows d s) (i : Fin n) (h : Free P i) :
    Free (join P Q) (Fin.castAdd d i) := by
  obtain ⟨a,b,hab,ea,eb,c,e⟩ := h
  refine ⟨Fin.castAdd s a,Fin.castAdd s b,fun u => hab (Fin.castAdd_inj.mp u),?_,?_,?_,?_⟩
  · simp [join,ea]
  · simp [join,eb]
  · rw [Fin.forall_fin_add]
    constructor
    · intro j
      simpa [join,diag,Rows.unitVec] using c j
    · intro j
      simp [join,diag,Rows.unitVec,distinct]
  · rw [Fin.forall_fin_add]
    constructor
    · intro j
      simpa [join,diag] using e j
    · intro j _ _
      simp [join,diag]

/-- Stating the index conditions by value avoids transports of the padded dimensions. -/
structure Single (P : ℕ → Rows n r) : Prop where
  entry : ∃ (i₀ : Fin r) (j₀ : Fin n), i₀.val = 0 ∧ j₀.val = 0 ∧
    (∀ p, (P p).A i₀ j₀ = (p : ℤ)) ∧
    ∀ p, (P p).rhs = (P 0).rhs ∧ (P p).B = (P 0).B ∧
      ∀ i j, ¬(i = i₀ ∧ j = j₀) → (P p).A i j = (P 0).A i j
  primitive : Primrec fun p => (P p).toInput

theorem assemble (P : ℕ → Rows n r) (i₀ : Fin r) (j₀ : Fin n)
    (hi : i₀.val = 0) (hj : j₀.val = 0)
    (v : ∀ p, (P p).A i₀ j₀ = (p : ℤ))
    (f : ∀ p, (P p).rhs = (P 0).rhs ∧ (P p).B = (P 0).B ∧
      ∀ i j, ¬(i = i₀ ∧ j = j₀) → (P p).A i j = (P 0).A i j) :
    Single P := by
  refine ⟨⟨i₀,j₀,hi,hj,v,f⟩,?_⟩
  cases r with
  | zero => exact Fin.elim0 i₀
  | succ r =>
    cases n with
    | zero => exact Fin.elim0 j₀
    | succ n =>
      have a : i₀ = 0 := Fin.ext hi
      have b : j₀ = 0 := Fin.ext hj
      subst i₀ j₀
      exact one_entry_pr P v f

theorem single_left {P : ℕ → Rows (n+1) (r+1)} (h : Family.Matrices P) (Q : Rows d s) :
    Single (fun p => join (P p) Q) := by
  refine assemble _ (Fin.castAdd s 0) (Fin.castAdd d 0) rfl rfl ?_ ?_
  · intro p
    simp [join,diag,h.value]
  · intro p
    refine ⟨?_,?_,?_⟩
    · simp [join,(h.fixed p).1]
    · simp [join,(h.fixed p).2.1]
    · rw [Fin.forall_fin_add]
      constructor
      · intro i
        rw [Fin.forall_fin_add]
        constructor
        · intro j
          simpa [join,diag] using (h.fixed p).2.2 i j
        · intro j _
          simp [join,diag]
      · intro i
        rw [Fin.forall_fin_add]
        constructor <;> intro j _ <;> simp [join,diag]

end SLC.CommonMatrix
