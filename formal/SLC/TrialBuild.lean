import SLC.PhysicalReserve
import SLC.TourWord
import SLC.RoundGraph
import SLC.ControlWords
import SLC.UniversalPrefix

/-!
# From completed physical trials to an infinite run

Choose one tour for each prefix length before computing either initial
reserve. The schedule uses the actual register totals and the source
weights of these tours. Consecutive rounds agree on their entire boundary
states, including both budgets and the pulse position and velocity.
-/

namespace SLC.TrialBuild

open Physical PhysicalReserve
open TrialProgram (Program)
open RoundGraph (Plan Builds)
open ControlWords (Drives)

variable {R L V : Type} [DecidableEq R] [Fintype R] {p r : ℕ}
    (P : Program R L r) (g : V → Bool → V × Letter R) (v : V)

theorem builds
    (ctrl : ∀ w, TourWord P w → ∀ k, Drives g v (full k w) v)
    (make : ∀ e t, Universal.valid P.M P.pc P.a P.f p e t →
      ∃ s ≤ 2*e+p+t, ∃ w, TourWord P w ∧ Single P.a p e r (Pulses.capacity p e t s r) w) :
    Builds (Edge P.a p g) (Universal.valid P.M P.pc P.a P.f p) := by
  intro e he
  choose s hs trial using fun i => make e i (he i)
  choose w tours single using trial
  let A := schedule p e r s w
  let b := fun i => (v,base R A i)
  have plan : Plan (Edge P.a p g) A b := by
    refine ⟨PhysicalReserve.valid (a := P.a) (fun i _ => hs i) (fun i _ => single i),?_⟩
    intro i hi hu hz
    have tr := PhysicalReserve.realize (s := s) (w := w) hi (single i) hu hz
    have ne : full (A.waits i) (w i) ≠ [] := by
      intro h
      have len := full_length (A.waits i) (w i)
      rw [h,List.length_nil] at len
      omega
    exact ControlWords.positive (ctrl _ (tours i) (A.waits i)) tr ne
  exact ⟨b,plan.walks⟩

end SLC.TrialBuild
