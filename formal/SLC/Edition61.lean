import SLC.IntegerResults

/-!
# Integer termination in the 61-page concise branching edition

These statements give a short review path through Sections 1–3 and
Corollary 16. All witnesses below come from the original constructions.
In particular the same family carries the simulation, the restrictions
on the input and the conclusions about certificates and depth.
-/

namespace SLC.Edition61

open Consequences

section RationalData

variable {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (c : Fin r → ℚ)

/-- The exact test used in the uniform upper bound, at the original
integer starting vector and the original rational inequalities. -/
theorem test_at_start (z : Vec d) (n : ℕ) :
    Coding.cert (clearRows A B c).toInput (Coding.vecCode z) n ↔
      PathFrom (rationalStep A B c) z n := by
  rw [Coding.cert_iff]
  change PathFrom (Coding.system (clearRows A B c).toInput).Step
    (Coding.vec d (Coding.vecCode z)) n ↔ _
  rw [Coding.vec_code, rational_code]

/-- The witness z is shared by all horizons. -/
theorem integer_run :
    Nontermination (rationalStep A B c) ↔
      ∃ z : Vec d, ∀ n, Coding.cert (clearRows A B c).toInput (Coding.vecCode z) n := by
  rw [nontermination_iff]
  exact exists_congr fun z => forall_congr' fun n => (test_at_start A B c z n).symm

end RationalData

/-- The unrestricted conclusions of Theorem 1(i) and Corollary 16,
including the nonenumerability assertion for each side. -/
theorem integer_classification :
    Family.SigmaComplete Coding.NT ∧
    Family.PiComplete (fun p => ¬ Coding.NT p) ∧
    Family.PiComplete InputGap ∧
    (¬ REPred Coding.NT) ∧ (¬ REPred fun p => ¬ Coding.NT p) := by
  obtain ⟨_, _, _, h⟩ := theorem9
  exact ⟨theorem1_integer.1, theorem1_integer.2, corollary16.1, general_neither_re h⟩

/-- One choice of dimension, row count and parameterized matrices.
The specification includes binary branching, unbounded finite lengths,
opposite displacements, acyclicity, finer-grid fixed points and the two
many-one completeness properties. -/
theorem same_family :
    ∃ (n m : ℕ) (P : ℕ → Rows (n+1) (m+1)),
      Family.Specification P ∧
      (∀ p, Nontermination (P p).Step ↔ Source.SomeDivergence p) ∧
      (∀ p, ¬ Ranking.HasDepth (P p).Step) ∧
      Family.PiComplete (fun p => Gap (P p)) ∧
      (¬ Certifiable fun p => Nontermination (P p).Step) ∧
      (¬ Certifiable fun p => ¬ Nontermination (P p).Step) := by
  obtain ⟨n, m, P, h, sim⟩ := Repeated.realization
  exact ⟨n, m, P, h, sim, fun p => (h.members p).no_depth,
    family_gap_complete h, family_no_certificates h⟩

end SLC.Edition61
