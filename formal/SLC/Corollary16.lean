import SLC.Consequences
import SLC.Theorem9

namespace SLC
open Consequences

/-- Both assertions hold on one family with the restrictions of Theorem 9. -/
theorem corollary16 :
    Family.PiComplete InputGap ∧ ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)),
      Family.Specification A ∧ Family.PiComplete fun p => Gap (A p) := by
  obtain ⟨n,m,A,h⟩ := theorem9
  exact ⟨general_gap_complete h,n,m,A,h,family_gap_complete h⟩

theorem no_certificates :
    (¬Certifiable Coding.NT) ∧ (¬Certifiable fun z => ¬Coding.NT z) ∧
    ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)), Family.Specification A ∧
      (¬Certifiable fun p => Nontermination (A p).Step) ∧
      (¬Certifiable fun p => ¬Nontermination (A p).Step) := by
  obtain ⟨n,m,A,h⟩ := theorem9
  obtain ⟨yes,no⟩ := general_no_certificates h
  exact ⟨yes,no,n,m,A,h,family_no_certificates h⟩

end SLC
