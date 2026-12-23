import SLC.TrialControllerRead
import SLC.TrialSafety
import SLC.TrialCut
import SLC.OneTrial

/-!
# Extract a genuine trial from a finite tour

The initial cut is taken at the first exact Q. A potentially earlier
control visit has a viable continuation to the final exact P, so the
guarded computation already forces a zero core at that visit.
-/
namespace SLC.TrialReport
open SLC.Physical
open SLC.Blocks (Vertex)
open SLC.TrialController
open SLC.TrialProgram (Program)
open SLC.TrialCut (Leg)
open SLC.PhysicalReserve (ticks)
open List (replicate)

variable {R L : Type} {r p : ℕ} {w : List (Letter R)}

private theorem waits {a : R} {B : ℕ} {z : Core R} (m : Budgets.Mark) (i : ℕ)
    (h : Path a p B Core.zero (replicate i (wait R m 0)) z) : z = Core.zero := by
  induction i with
  | zero => exact Eq.symm h
  | succ i ih =>
    rw [List.replicate_succ] at h
    obtain ⟨_,⟨_,_,_,_,rfl⟩,tail⟩ := h
    exact ih tail

variable [DecidableEq R] [Fintype R] (P : Program R L r)
    {x : ℕ → Vertex (Hub L r) × State R}

private theorem front (h : Leg P.a p (table P) .P .Q x w)
    (safe : ∀ t, (TrialClock.read t (x w.length).2.core.timer).viable) :
    (x w.length).2.core = Core.zero ∧ ∃ i e t s,
      e ≤ (x 0).2.B.toNat ∧ Universal.valid P.M P.pc P.a P.f p e t ∧ s ≤ 2*e+p+t ∧
      w.map Letter.tick = replicate i 0 ++ ticks (Pulses.capacity p e t s r) := by
  obtain ⟨i,u,hw,rfl⟩ := firstQ P h.em h.start.1 h.last h.first
  obtain ⟨z,hz,path⟩ := trace_append.mp h.path
  have eq := waits .P i hz
  subst z
  obtain ⟨zero,e,t,s,he,ht,hs,tick⟩ := OneTrial.sound P hw path safe
  refine ⟨zero,i,e,t,s,he,ht,hs,?_⟩
  rw [List.map_append,List.map_replicate,tick]
  rfl

private theorem rear (h : Leg P.a p (table P) .Q .P x w) :
    (x w.length).2.core = Core.zero ∧ ∃ j, w.map Letter.tick = replicate j 0 ++ [-1] := by
  obtain ⟨j,rfl⟩ := firstP P h.em h.start.1 h.last h.first
  obtain ⟨z,hz,path⟩ := trace_append.mp h.path
  have eq := waits .Q j hz
  subst z
  obtain ⟨_,⟨_,_,_,_,rfl⟩,last⟩ := path
  refine ⟨Eq.symm last,j,?_⟩
  rw [List.map_append,List.map_replicate]
  rfl

theorem reports (p : ℕ) : ControlVisits.Reports P.a p (table P) .P .Q r
    (Universal.valid P.M P.pc P.a P.f p) := by
  intro x w q em tour
  have out (i) (hi : i ≤ q) (leg : Leg P.a p (table P) .P .Q x (w.take i)) :=
    front P leg (TrialSafety.q_viable P em tour.endP.2
      (by rw [List.length_take_of_le (hi.trans tour.later.le)]; exact hi.trans_lt tour.later)
      leg.last)
  have cuts := TrialCut.cut (by intro e; cases e) em tour
    (fun i hi leg => by
      simpa only [List.length_take_of_le (hi.trans tour.later.le)] using (out i hi leg).1)
    (fun i hi leg => by
      have le : i ≤ (w.drop q).length := by rw [List.length_drop]; omega
      simpa only [List.length_take_of_le le] using (rear P leg).1)
  obtain ⟨i,e,t,s,he,ht,hs,frontTime⟩ := (out q le_rfl cuts.front).2
  obtain ⟨j,backTime⟩ := (rear P cuts.back).2
  let n := Pulses.capacity p e t s r
  refine ⟨⟨e,t,s,i+(8+Reserves.growing n),3*n+j⟩,he,hs,ht,?_⟩
  rw [← List.take_append_drop q w,List.map_append,frontTime,backTime]
  simp only [RoundGraph.Trial.word,Pulses.word,ticks,← List.replicate_append_replicate,
    List.append_assoc,n]

end SLC.TrialReport
