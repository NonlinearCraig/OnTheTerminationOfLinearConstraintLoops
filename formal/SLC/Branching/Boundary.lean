import SLC.Branching.Test
import SLC.Concise.CommonBits

/-!
# Theorem 65. The two families and their branching tests

Every nonempty real fibre above an integer source in the hard family
gives exactly two distinct integer endpoints. The reduction to ordinary
input codes, the finite tests and the bounded tape simulation are stated
together. The PSPACE class assertions require further work.
-/
namespace SLC.Branching
open SLC.Bit SLC.Isolation SLC.CommonMatrix SLC.BoundedGraph SLC.BoundedGraph.Tape
open SLC.Coding

variable {n r : ℕ}

/-- This predicate refers to all real fibres over integer sources. -/
def Endpoints (P : Rows n r) (i : Fin n) : Prop :=
  ∀ x : Vec n, (∃ y, FE P (Bit.cast x) y) →
    ∃ a : Vec n, a i = 0 ∧ a ≠ a + Rows.unitVec i ∧
      ∀ y, P.Step x y ↔ y = a ∨ y = a + Rows.unitVec i

theorem endpoints {P : Rows n r} {i : Fin n} (seg : Segment (FE P) i) :
    Endpoints P i := by
  intro x hx
  obtain ⟨a,ha,all⟩ := seg x hx
  have top : (a + Rows.unitVec i) i = 1 := by simp [Rows.unitVec,ha]
  have side (j) (h : j ≠ i) : (a + Rows.unitVec i) j = a j := by
    simp [Rows.unitVec,Ne.symm h]
  refine ⟨a,ha,fun eq => ?_,fun y => ?_⟩
  · have := congrFun eq i
    omega
  rw [Bit.cast_iff,all]
  simp only [Bit.cast]
  norm_cast
  constructor
  · rintro ⟨lo,hi,s⟩
    rcases (show y i = 0 ∨ y i = 1 by omega) with h|h
    · exact Or.inl (funext fun j => if e : j = i then by subst j; exact h.trans ha.symm else s j e)
    · refine Or.inr (funext fun j => ?_)
      by_cases e : j = i
      · subst j
        exact h.trans top.symm
      · exact (s j e).trans (side j e).symm
  · rintro (rfl|rfl)
    · exact ⟨ha.ge,by omega,fun _ _ => rfl⟩
    · exact ⟨by omega,top.le,side⟩

/-- The fixed comparison matrix and the two tests work in one dimension
chosen before either the input tape or the natural parameter. -/
theorem boundary65 {Q b : ℕ} (T : Machine Q b) :
    Pi2 (fun z => ¬NT z) ∧
    ∃ (n r t : ℕ) (M : Fin n → Vec n) (P : ℕ → Rows n r) (i : Fin n),
      Two M P i ∧
      (∀ p, Successors.check (P p) 3 = false ∧ Endpoints (P p) i) ∧
      (∀ {α : Type} [Primcodable α] {A : α → Prop}, Pi2 A →
        ∃ f : α → Input, Computable f ∧ (∀ x, ∃ p, f x = (P p).toInput) ∧
          ∀ x, Promised (f x) ∧ (A x ↔ ¬NT (f x))) ∧
      ∀ (s : ℕ) (init : Config Q b s), ∃ R : Rows n t,
        One M R (Reset.Accepts (Next T) (End T) init) ∧
        Successors.check R 2 = false ∧ Height R (4*relax Q b s) ∧
        4*relax Q b s < (2 : ℤ)^coeffBits Q b s ∧
        (¬Reset.Accepts (Next T) (End T) init ↔ ¬NT R.toInput) := by
  obtain ⟨n,r,t,M,P,i,h,ht⟩ := fixed_dimension T
  refine ⟨termination_upper,n,r,t,M,P,i,h,?_,fun ha => h.reduce ha,?_⟩
  · intro p
    obtain ⟨C,_,g⟩ := h.2.1
    exact ⟨(Successors.binary _).mpr (g p).2.2.1,endpoints (g p).2.1⟩
  · intro s init
    obtain ⟨R,one,bits⟩ := ht s init
    exact ⟨R,one,(Successors.functional R).mpr (fun {x y z} => one.1 x y z),bits⟩

end SLC.Branching
