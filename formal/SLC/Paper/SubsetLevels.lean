import SLC.Paper.SubsetClasses

/-!
# The ten differences in Theorem 39

Indices 0, 1, 2, 3, 4 denote C₁ through C₅. The first gap after
the lower index gives a witness for every higher index. The fifth
entry of the witness table is unreachable under i < j.
-/

namespace SLC.SubsetRows

open Separations

def level : Fin 5 → Set Loop := ![C1, C2, C3, C4, C5]

def witness : Fin 5 → Loop :=
  ![⟨1,3,mat1⟩, ⟨2,6,mat2⟩, ⟨2,5,mat3⟩, ⟨1,3,mat4⟩, ⟨1,3,mat4⟩]

theorem level_strict : StrictMono level := by
  obtain ⟨a,b,c,d⟩ := strict_inclusions
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem adjacent (i : Fin 4) : witness i.castSucc ∈ level i.succ \ level i.castSucc := by
  fin_cases i
  · exact witness1
  · exact witness2
  · exact witness3
  · exact witness4

theorem witness_between {i j : Fin 5} (h : i < j) : witness i ∈ level j \ level i := by
  have hi : i ≠ Fin.last 4 := Fin.lt_last_iff_ne_last.mp (h.trans_le (Fin.le_last j))
  have hw := adjacent (i.castPred hi)
  rw [Fin.castSucc_castPred] at hw
  have le : (i.castPred hi).succ ≤ j := h
  exact ⟨level_strict.monotone le hw.1, hw.2⟩

theorem mem_level (I : FiniteInstance) (i : Fin 5) : I.toLoop ∈ level i ↔ ¬I.Yes := by
  obtain ⟨a,b,c,d,e⟩ := I.five
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

def IsProduct (mul : Loop → Loop → Loop) : Prop :=
  ∀ (P Q : Loop) i, mul P Q ∈ level i ↔ P ∈ level i ∨ Q ∈ level i

def IsSum (add : Loop → Loop → Loop) : Prop :=
  ∀ (P Q : Loop) i, add P Q ∈ level i ↔ P ∈ level i ∧ Q ∈ level i

theorem pairs_of_laws {mul add : Loop → Loop → Loop} (hm : IsProduct mul) (ha : IsSum add)
    (I J : FiniteInstance) (i j : Fin 5) (h : i < j) :
    add (mul I.toLoop (witness i)) J.toLoop ∈ level j \ level i ↔ I.Yes ∧ ¬J.Yes :=
  FiniteInstance.difference I J (witness_between h) (mem_level I i) (mem_level J i)
    (mem_level J j) (hm _ _ i) (hm _ _ j) (ha _ _ i) (ha _ _ j)

end SLC.SubsetRows
