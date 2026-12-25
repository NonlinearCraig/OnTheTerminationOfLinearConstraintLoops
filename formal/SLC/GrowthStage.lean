import SLC.GrowthStagePair
import SLC.TrialProgram

/-!
# The complete physical growing stage

No slot length is assumed in the extraction argument. Backward viability
and the exact entry state force the lengths. In the construction all
prefix bounds refer to the same final capacity.
-/

namespace SLC.GrowthStage

open Physical
open TrialClock (read src)
open Phases (Phase)
open TrialProgram (Op Store Program Label Live Rest stats)
open Reserves (growing)

variable {R L : Type} {p B n r : ℕ} {x y : Core R} {w : List (Letter R)}
    {q z : Phase} {u : Option (Label L r)} {s final : Store R} {ops : List (Op R)}

structure Landing (n : ℕ) (final : Store R) (ops : List (Op R)) (z : Phase)
    (w : List (Letter R)) (y : Core R) : Prop where
  timer : read z y.timer = src .stay (n+2*ops.length)
  regs : y.reg = enc (n+2*ops.length) final
  length : growing n + w.length = growing (n+2*ops.length)

private theorem Landing.cons {o : Op R} {v : List (Letter R)}
    (h : Landing (n+2) final ops z w y) (hn : 4 ≤ n) (hv : v.length = n+(n+1)) :
    Landing n final (o::ops) z (v++w) y := by
  have he : n + 2*(o::ops).length = n + 2 + 2*ops.length := by
    rw [List.length_cons]
    omega
  refine ⟨by rw [he]; exact h.timer, by rw [he]; exact h.regs, ?_⟩
  rw [List.length_append,hv,he,← h.length,growing_step hn]
  omega

variable [DecidableEq R] {P : Program R L r}

theorem extract (exp : Expansion (growth P) u q w z) (hv : Active P u)
    (start : Entry u q n x s) (path : Path P.a p B x w y)
    (hy : (read z y.timer).viable) :
    ∃ ops final, Rest P p B u s ops final ∧ Landing n final ops z w y := by
  induction exp generalizing x s n with
  | done =>
    have eq : x = y := path
    subst y
    exact ⟨[],s,⟨rfl,rfl⟩,start.timer,start.regs,rfl⟩
  | @more v d u q w z b i j e tail ih =>
    obtain ⟨o,ht,rfl⟩ := lookup e
    obtain ⟨mid,g,k⟩ := trace_append.mp path
    have vi := back tail k hy
    obtain ⟨ok,new,len⟩ := force_one start g vi
    obtain ⟨ops,out,run,finish⟩ := ih (active_next hv ht) new k hy
    exact ⟨o::ops,out,(TrialProgram.run_table_iff hv).mpr ⟨ok,b,u,ht,run⟩,
      finish.cons start.size len⟩

omit [DecidableEq R] in
private theorem empty_bound (a : R) (p B : ℕ) (start : Entry (none : Option (Label L r)) q n x s) :
    Bounded a p B n x [] x := by
  refine ⟨rfl, ?_⟩
  intro k y h
  have e : Path a p B x [] y := by simpa only [List.take_nil] using h
  change x = y at e
  subst y
  constructor
  · have t : read q x.timer = src .stay n := start.timer
    exact TrialClock.prefix_bound (k := 0) start.size t (by rw [List.take_zero]; rfl)
  · intro j
    simp [start.regs,enc,Machine.encode]

theorem realize (run : Rest P p B u s ops final) (hv : Active P u)
    (start : Entry u q n x s) :
    ∃ w z y, Expansion (growth P) u q w z ∧ Bounded P.a p B (n+2*ops.length) x w y ∧
      Landing n final ops z w y := by
  induction ops generalizing u s q n x with
  | nil =>
    cases u with
    | none =>
      have eq : final = s := (show [] = ([] : List (Op R)) ∧ final = s from run).2
      subst final
      exact ⟨[],q,x,.done q,empty_bound _ _ _ start,start.timer,start.regs,rfl⟩
    | some v =>
      exact False.elim (TrialProgram.Run.nonempty run hv rfl)
  | cons o ops ih =>
    cases u with
    | none =>
      have eq : o::ops = [] := (show o::ops = [] ∧ final = s from run).1
      contradiction
    | some v =>
      obtain ⟨ok,b,u,ht,tail⟩ := (TrialProgram.run_table_iff hv).mp run
      obtain ⟨mid,g,new,len⟩ := build_one u start ok
      obtain ⟨w,z,y,exp,h,finish⟩ := ih tail (active_next hv ht) new
      let D := duo o u
      refine ⟨D.actual q n ++ w,z,y,.more b _ _ (edge ht) exp,?_,finish.cons start.size len⟩
      rw [show n + 2*(o::ops).length = n + 2 + 2*ops.length by rw [List.length_cons]; omega]
      exact (g.mono (by omega)).append h

variable [Fintype R] (P : Program R L r)

/-- Extraction from any physical realization with a viable continuation. -/
theorem sound (start : read 0 x.timer = src .grow 4) (reg : x.reg = enc 4 0)
    (exp : Expansion (growth P) (some .selectE) 0 w z) (h : Path P.a p B x w y)
    (hy : (read z y.timer).viable) :
    ∃ e t s, e ≤ B ∧ Universal.valid P.M P.pc P.a P.f p e t ∧ s ≤ 2*e+p+t ∧
      (let n := Pulses.capacity p e t s r
       read z y.timer = src .stay n ∧ y.reg = enc n 0 ∧
         w.map Letter.tick = List.replicate (growing n) 0) := by
  have initial : Entry (some (Label.selectE : Label L r)) 0 4 x 0 :=
    ⟨le_rfl,fun _ => Nat.zero_lt_succ _,start,reg⟩
  obtain ⟨ops,out,run,finish⟩ := extract exp (TrialProgram.live_start P) initial h hy
  have report := TrialProgram.sound P run
  refine ⟨(stats ops).e,(stats ops).t,(stats ops).s,report.input,report.prefix_ok,report.total,?_⟩
  dsimp only
  rw [← report.capacity]
  have len := finish.length
  rw [show growing 4 = 0 from rfl,zero_add] at len
  exact ⟨finish.timer,finish.regs.trans (congrArg (enc _) report.clear),
    by rw [ticks exp,len]⟩

/-- Construct both slots of every operation, with uniform bounds through
the final bridge. The register total s is measured immediately before clearing. -/
theorem complete {e t : ℕ} (start : read 0 x.timer = src .grow 4) (reg : x.reg = enc 4 0)
    (he : e ≤ B) (hv : Universal.valid P.M P.pc P.a P.f p e t) :
    ∃ s ≤ 2*e+p+t, ∃ w z y,
      Expansion (growth P) (some .selectE) 0 w z ∧
      (let n := Pulses.capacity p e t s r
       Bounded P.a p B n x w y ∧ read z y.timer = src .stay n ∧ y.reg = enc n 0 ∧
         w.map Letter.tick = List.replicate (growing n) 0) := by
  obtain ⟨ops,run,rfl,rfl⟩ := TrialProgram.complete P he hv
  have rep := TrialProgram.sound P run
  have initial : Entry (some (Label.selectE : Label L r)) 0 4 x 0 :=
    ⟨le_rfl,fun _ => Nat.zero_lt_succ _,start,reg⟩
  obtain ⟨w,z,y,exp,bound,finish⟩ :=
    realize (P := P) (u := some .selectE) (ops := ops) (final := 0) (p := p) (B := B)
      run (TrialProgram.live_start P) initial
  refine ⟨_,rep.total,w,z,y,exp,?_⟩
  dsimp only
  rw [← rep.capacity]
  have len := finish.length
  rw [show growing 4 = 0 from rfl,zero_add] at len
  exact ⟨bound,finish.timer,finish.regs,by rw [ticks exp,len]⟩

end SLC.GrowthStage
