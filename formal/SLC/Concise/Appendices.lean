import SLC.Paper.RegularSigns65
import SLC.Paper.RecurrenceProjectionRational
import SLC.Paper.ThreeClockTheorem
import SLC.Paper.SmallRowsUniversal

/-!
# Numbering in Appendices A and B of the concise edition

The original names are kept usable for readers comparing the two editions.
The projection lemmas cover existence, identities, degrees and coefficient
heights. No time bound for a factorization program is part of those types.
-/

namespace SLC.Edition61

alias lemma69 := SLC.RegularSigns.Windows.lemma65
alias lemma70_projection := SLC.RecurrenceProjection.lemma66
alias lemma70_bits := SLC.RecurrenceProjection.lemma66_rational_bits

open RC3 RC3.GraphCode
open RC3.SmallRows (Axis guarded N offset)

/-- Both assertions of Theorem 71. The small-coefficient promise is
spelled out on the decoded matrices, with integer branching at every
source. The partial decision procedure may diverge off the promise. -/
theorem theorem71 :
    (Fintype.card Axis = 13 ∧ Fintype.card {i : Axis // guarded i} = 10 ∧
      N.comp N = 0 ∧ Nonempty (Module.Basis (Fin 3) ℤ (LinearMap.range N)) ∧
      (∀ g, Valid g → (∀ i < g.2.2.length, ∀ c j, Small (offset (read g i c).2 j)) ∧
        Numeric g (g.1,0) (g.1,0) ∧ Numeric g (g.2.1,0) (g.2.1,0) ∧
        Numeric g (g.2.1,0) (g.1,0)) ∧
      ¬ ∃ T : Input → Prop, ComputablePred T ∧ ∀ g, Valid g → (T g ↔ Mutual13 g)) ∧
    ¬ ∃ D : Coding.Input →. Bool, Partrec D ∧
      ∀ x, (∀ i j, |(Coding.system x).A i j| ≤ 3) →
        (∀ i j, |(Coding.system x).B i j| ≤ 3) →
        (∀ i, |(Coding.system x).rhs i| ≤ 1) →
        SmallRows.Binary (Coding.system x).Step →
        (¬ Coding.NT x → true ∈ D x) ∧ (Coding.NT x → false ∈ D x) := by
  refine ⟨theorem67_first,?_⟩
  rintro ⟨D,hD,h⟩
  exact undecidable_on_promise ⟨D,hD,fun x hx => h x hx.1.1 hx.1.2.1 hx.1.2.2 hx.2⟩

end SLC.Edition61
