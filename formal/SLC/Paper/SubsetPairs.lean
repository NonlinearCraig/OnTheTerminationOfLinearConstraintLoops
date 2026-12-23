import SLC.Paper.SubsetLevels
import SLC.Paper.SubsetEncoding
import SLC.Paper.SeparationProduct
import SLC.Paper.DualSum

/-!
# Concrete reductions for all ten class differences of Theorem 39

A single formula constructs the output loop. Its result depends on the
lower level only. The second index selects the decision question.
-/

namespace SLC.SubsetRows

open Separations

theorem product_laws : IsProduct product := by
  intro P Q i
  fin_cases i
  · exact product_C1 P Q
  · exact product_C2 P Q
  · exact product_C3 P Q
  · exact product_C4 P Q
  · exact product_C5 P Q

theorem frozen_laws : IsSum frozen := by
  intro P Q i
  fin_cases i
  · exact frozen_C1 P Q
  · exact frozen_C2 P Q
  · exact frozen_C3 P Q
  · exact frozen_C4 P Q
  · exact frozen_C5 P Q

def pairLoop (I J : FiniteInstance) (i : Fin 5) : Loop :=
  frozen (product I.toLoop (witness i)) J.toLoop

/-- The reduction is semantic. The cost of the compiler in a
polynomial-time computational model is a separate matter. -/
theorem pairs (I J : FiniteInstance) (i j : Fin 5) (h : i < j) :
    pairLoop I J i ∈ level j \ level i ↔ I.Yes ∧ ¬J.Yes :=
  pairs_of_laws product_laws frozen_laws I J i j h

private theorem witness_size (i : Fin 5) :
    (witness i).dim ≤ 2 ∧ (witness i).rows ≤ 6 ∧ BoundedEntries (witness i) 7 := by
  unfold BoundedEntries
  fin_cases i <;> decide

/-- Dimension and row counts of the compiled pair instance. -/
theorem pair_size (I J : FiniteInstance) (i : Fin 5) :
    2 * (pairLoop I J i).dim ≤ I.n*I.n + I.n + J.n*J.n + J.n + 14 ∧
    (pairLoop I J i).rows ≤ 4 * (I.n*I.n + J.n*J.n) + 40 := by
  obtain ⟨d,r,_⟩ := witness_size i
  obtain ⟨idim,irows⟩ := dimensions I.n
  obtain ⟨jdim,jrows⟩ := dimensions J.n
  change 2 * (dimension I.n + (witness i).dim + dimension J.n + 1) ≤ _ ∧
      4 + (count I.n + (witness i).rows + count J.n) ≤ _
  unfold dimension count
  omega

theorem FiniteInstance.entries (I : FiniteInstance) {b : ℕ} (hb : I.Fits b)
    {H : ℕ} (hH : 2 ^ FiniteInstance.width I.n b ≤ H+1) : BoundedEntries I.toLoop H := by
  intro i
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_of_lt_succ ((I.entry_bound hb i none).trans_le hH)
  · intro j
    change ((asRows I.data).A i j).natAbs ≤ _
    rw [asRows_A]
    exact Nat.le_of_lt_succ ((I.entry_bound hb i (some (.inl j))).trans_le hH)
  · intro j
    change ((asRows I.data).B i j).natAbs ≤ _
    rw [asRows_B]
    exact Nat.le_of_lt_succ ((I.entry_bound hb i (some (.inr j))).trans_le hH)

/-- The two gadgets and the fixed separating witness preserve a linear
bit bound on entries, including the copied right hand sides. -/
theorem pair_entries (I J : FiniteInstance) (i : Fin 5) (b : ℕ)
    (hi : I.Fits b) (hj : J.Fits b) :
    BoundedEntries (pairLoop I J i) (2^(6*(I.n+J.n)+b+3)-1) := by
  let H := 2^(6*(I.n+J.n)+b+3)-1
  have big : 2^3 ≤ (2 : ℕ)^(6*(I.n+J.n)+b+3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have seven : 7 ≤ H := by unfold H; omega
  have lift (s : ℕ) (hs : s ≤ I.n + J.n) : 2 ^ FiniteInstance.width s b ≤ H+1 := by
    apply le_trans (Nat.pow_le_pow_right (n := 2) (j := 6*(I.n+J.n)+b+3)
      (by decide) (by unfold FiniteInstance.width; omega))
    unfold H
    omega
  have coeff : BoundedEntries (witness i) H := by
    intro r
    obtain ⟨a,b',c'⟩ := (witness_size i).2.2 r
    exact ⟨a.trans seven,fun j => (b' j).trans seven,fun j => (c' j).trans seven⟩
  exact frozen_bounded_entries ((show 1 ≤ 7 by decide).trans seven)
    (product_bounded_entries (I.entries hi (lift I.n (by omega))) coeff)
    (J.entries hj (lift J.n (by omega)))

end SLC.SubsetRows
