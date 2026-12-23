import SLC.TrialBuild
import SLC.TrialReport
import SLC.PhysicalRows

/-!
# Theorems 9 and 1(i) for the 54-page manuscript

One finite register machine, one finite controller and one pair of
matrix dimensions work for all parameter values. Both directions of
the simulation use the same guarded edge relation.
-/
namespace SLC

namespace Repeated
open SLC.TrialProgram (Program Cell)
open SLC.TrialController (Hub graph)
open SLC.Physical (Edge)
open SLC.RoundMachine (IsUniversal Protocol)

variable {R L : Type} [DecidableEq R] [Fintype R] {r : ℕ} (P : Program R L r)

def protocol : Protocol (fun p => Edge P.a p (graph P)) r
    (Universal.valid P.M P.pc P.a P.f) where
  view _ := ControlVisits.view R (Hub.P : Hub L r)
  read p := ControlVisits.reads (TrialController.marked P) TrialController.onlyP
    TrialController.onlyQ (TrialReport.reports P p)
  build _ := TrialBuild.builds P (graph P) (Blocks.root .P)
    (fun _ tour k => TrialController.round P tour k k)
    (fun _ _ valid => OneTrial.complete P valid)

variable [Fintype L]

/-- Lemma 10, with an equivalence on the compiled integer matrices. -/
theorem simulation (hu : IsUniversal P.M P.pc P.a P.f) (p : ℕ) :
    Nontermination ((PhysicalRows.graph P.a (graph P)).rows p).Step ↔ Source.SomeDivergence p :=
  (PhysicalRows.rows_nontermination P.a (graph P) p).trans ((protocol P).simulation hu p)

theorem fixed (hu : IsUniversal P.M P.pc P.a P.f) :
    Family.Specification (PhysicalRows.graph P.a (graph P)).rows :=
  PhysicalRows.of_machine P.a (graph P) hu (protocol P)

/-- The universal program can be chosen before the control numbering. -/
theorem realization :
    ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)), Family.Specification A ∧
      ∀ p, Nontermination (A p).Step ↔ Source.SomeDivergence p := by
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,hu⟩ := Universal.exists_pair
  let P : Program R L (Fintype.card (Cell R)) := ⟨M,pc,i,j,hu.1,(Fintype.equivFin _).symm⟩
  exact ⟨_,_,_,fixed P hu,simulation P hu⟩

end Repeated

/-- Theorem 9. The coefficient, branching, paths, cycle, grid and
completeness assertions all concern one and the same family. -/
theorem theorem9 :
    ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)), Family.Specification A := by
  obtain ⟨n,m,A,h,_⟩ := Repeated.realization
  exact ⟨n,m,A,h⟩

/-- The integer classification of Theorem 1(i) for the uniform input
encoding. The restricted lower bounds are the two fields of Theorem 9. -/
theorem theorem1_integer :
    Family.SigmaComplete Coding.NT ∧ Family.PiComplete (fun z => ¬Coding.NT z) := by
  obtain ⟨_,_,_,h⟩ := theorem9
  exact h.uniform

end SLC
