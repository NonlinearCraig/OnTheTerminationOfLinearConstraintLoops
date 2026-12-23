import SLC.Paper.ChainComplete
import SLC.Paper.ChainSubset
import SLC.Paper.SaturatedUpper

/-! # Corollary 21 on finite covers and disjunctive transition invariants

One semantic trace decides all four queries on rational data. The same
Subset Sum transformation works for both predicates over either field.
The complexity of producing the trace is a separate obligation.
-/

namespace SLC.CoverDecision
open Chain Saturated
variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I] {n s : ℕ}

def Both (K : Type) [Field K] [LinearOrder K] [Module K X]
    (E : X → X → Prop) (target : Prop) : Prop :=
  (HasCover K E ↔ target) ∧ (HasDTI K E ↔ target)

theorem via_depth (A B : I → X →ₗ[K] K) (c : I → K) {P : Prop}
    (h : (∃ k a b, Rank (K := K) (Edge A B c) (k+1) a b) ↔ P) :
    Both K (Edge A B c) P := by
  have depth : HasRanking K (Edge A B c) ↔ P := by
    refine Iff.trans ?_ h
    constructor
    · rintro ⟨d,hd,a,b,cert⟩
      cases d with
      | zero => omega
      | succ k => exact ⟨k,a,b,cert⟩
    · rintro ⟨k,a,b,cert⟩
      exact ⟨k+1,Nat.succ_pos _,a,b,cert⟩
  obtain ⟨l,r⟩ := theorem19 A B c
  exact ⟨l.trans depth,r.symm.trans depth⟩

theorem tests (A B : Fin s → Fin n → K) (c : Fin s → K) {v : Bool}
    (h : Test A B c true ↔ v = true) : Both K (relation A B c) (v = true) := by
  apply via_depth
  refine Iff.trans ?_ h
  change _ ↔ ∃ d a b, Rank (K := K) (relation A B c) d a b
  constructor
  · rintro ⟨k,a,b,cert⟩
    exact ⟨k+1,a,b,cert⟩
  · rintro ⟨k,a,b,cert⟩
    refine ⟨k,a,b,?_⟩
    intro x y e
    obtain ⟨i,hi,u⟩ := cert x y e
    exact ⟨i,Nat.lt_succ_of_lt hi,u⟩

theorem common_trace (A B : Fin s → Fin n → ℚ) (c : Fin s → ℚ) :
    ∃ k ≤ s, ∃ v, Run (Rat.castHom ℝ) n true (A+B) B c k v ∧
      Both ℚ (relation A B c) (v = true) ∧
      Both ℝ (relation (fun i j => (A i j : ℝ)) (fun i j => (B i j : ℝ))
        (fun i => (c i : ℝ))) (v = true) := by
  obtain ⟨k,hk,v,hv,q,r⟩ := theorem27_rat A B c true
  exact ⟨k,hk,v,hv,tests _ _ _ q,tests _ _ _ r⟩

open Transfer Chain.Cone SubsetRows SubsetRows.Depth

theorem reduction (J : Fields.Instance) :
    Both ℚ (Edge (ratRows (left (U J) (V J) (H J))) (ratRows (right (V J))) rhs)
        (¬ Fields.Solvable J) ∧
    Both ℝ (Edge (realRows (left (U J) (V J) (H J))) (realRows (right (V J)))
        (realRhs rhs)) (¬ Fields.Solvable J) := by
  obtain ⟨a,b,_⟩ := theorem29_reduction J
  exact ⟨via_depth _ _ _ a,via_depth _ _ _ b⟩

end SLC.CoverDecision
