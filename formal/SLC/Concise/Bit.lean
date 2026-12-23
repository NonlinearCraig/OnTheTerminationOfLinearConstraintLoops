import SLC.Concise.BitCompiler

/-! # Theorem 65, the two-successor family

The same parameter occurs in a single entry of the current-state matrix.
For every integer source the real target fibre is empty or a unit segment.
The constant, the integral comparison matrix and the segment coordinate are
independent of the parameter. The completeness proof uses the fixed universal
machine and the verified trial compiler from Theorem 9.
-/

namespace SLC.Bit

open Grid Isolation

variable {v m d k r : ℕ} (S : System v m d k) (R : Rows (size m d) r)

/-- Integer runs of the actual matrix system project and lift exactly. -/
theorem simulation {l : Fin m → Bool} (eq : ∀ x y, FE R x y ↔ Body S l x y) (p : ℕ) :
    Nontermination (compile S R p).Step ↔ Nontermination ((S.withCode p).Step 1) := by
  have e : (compile S R p).Step = fun x y => Edge S l p (cast x) (cast y) := by
    funext x y
    apply propext
    rw [cast_iff,compile_iff S R eq]
  rw [e]
  exact nt_iff S l p

/-- A binary system that simulates the source yields a one-bit matrix family. -/
theorem of_system (hb : S.G.Binary)
    (sim : ∀ p, Nontermination ((S.withCode p).Step 1) ↔ Source.SomeDivergence p) :
    ∃ (r : ℕ) (P : ℕ → Rows (size m d) (r+1)), Family.Matrices P ∧
      (∀ p, CloseTo (matrix S) (radius S) (FE (P p)) ∧
        Segment (FE (P p)) eta ∧ Binary (P p) ∧ Free (P p) eta) ∧
      Family.SigmaComplete (fun p => Nontermination (P p).Step) ∧
      Family.PiComplete (fun p => ¬Nontermination (P p).Step) := by
  obtain ⟨l,hl⟩ := color hb
  obtain ⟨r,R,hR,eq⟩ := body S l
  have h := matrices S R
  have red : Source.SomeDivergence ≤₀ (fun p => Nontermination (compile S R p).Step) :=
    ⟨id, Computable.id, fun p => ((simulation S R eq p).trans (sim p)).symm⟩
  have σ : Family.SigmaComplete (fun p => Nontermination (compile S R p).Step) :=
    ⟨Coding.uniform_upper.preimage
      ⟨_, h.primitive.to_comp,fun p => (compile S R p).decode_nt.symm⟩,
      fun hq => (Source.hardness hq).trans red⟩
  refine ⟨r+2,compile S R,h,fun p => ?_,σ,σ.complement⟩
  have seg : Segment (FE (compile S R p)) eta := by
    rw [compile_iff S R eq p]
    exact segment hl p
  refine ⟨?_,seg,binary_of_segment seg,free S R hR p⟩
  rw [compile_iff S R eq p]
  exact deviation S l p

/-- Theorem 65(ii), with all structural and complexity conclusions on one family. -/
theorem two_successors :
    ∃ (n r : ℕ) (P : ℕ → Rows (n+1) (r+1)) (M : Fin (n+1) → Vec (n+1))
      (C : ℝ) (i : Fin (n+1)), Family.Matrices P ∧ 0 ≤ C ∧
      (∀ p, CloseTo M C (FE (P p)) ∧ Segment (FE (P p)) i ∧ Binary (P p) ∧ Free (P p) i) ∧
      Family.SigmaComplete (fun p => Nontermination (P p).Step) ∧
      Family.PiComplete (fun p => ¬Nontermination (P p).Step) := by
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,hu⟩ := Universal.exists_pair
  let P : TrialProgram.Program R L (Fintype.card (TrialProgram.Cell R)) :=
    ⟨M,pc,i,j,hu.1,(Fintype.equivFin _).symm⟩
  let G := PhysicalRows.graph P.a (TrialController.graph P)
  have sim (p : ℕ) : Nontermination ((G.system.withCode p).Step 1) ↔ Source.SomeDivergence p :=
    (Family.nt_iff G.system p).symm.trans (Repeated.simulation P hu p)
  obtain ⟨r,Q,q,all,h,s⟩ := of_system G.system G.binary sim
  exact ⟨_,r,Q,matrix G.system,radius G.system,eta,q,radius_nonneg _,all,h,s⟩

end SLC.Bit
