import SLC.PhysicalRows
import SLC.BlockWords

/-!
# The two budget coordinates of a physical execution

The controller must assign the mark of a vertex to both of its outgoing
choices. The weight ignores B and the pulse coordinates. It is used only
on guarded states, with value one off the guard so that an invalid state
cannot be an exact visit.
-/

namespace SLC.PhysicalBudgets

open SLC.Physical
open SLC.Budgets (Mark)
open SLC.RoundGraph
open Finset

variable {V R : Type} [Fintype R]

theorem weight_nonneg {x : Core R} (hg : x.Guard) : 0 ≤ x.weight := by
  have hs := sum_nonneg (s := univ) fun j _ => add_nonneg (hg.2 j).1 (hg.2 j).2
  simp only [Core.Guard,Numeric.Guard,Clocks.Clock.Guard] at hg
  unfold Core.weight
  omega

theorem weight_zero {x : Core R} (hg : x.Guard) : x.weight = 0 ↔ x = Core.zero := by
  constructor
  · intro hw
    let f (j : TrialProgram.Cell R) := (x.reg j).c + (x.reg j).r
    have hn (j) (_ : j ∈ univ) : 0 ≤ f j := add_nonneg (hg.2 j).1 (hg.2 j).2
    have sum := sum_nonneg hn
    change x.timer.clocks.A.x + x.timer.clocks.B.x + x.timer.clocks.C.x +
      x.timer.clocks.D.x + x.timer.active + x.timer.other + (∑ j, f j) = 0 at hw
    simp only [Core.Guard,Numeric.Guard,Clocks.Clock.Guard] at hg
    have hz : (∑ j, f j) = 0 := by omega
    have regs : x.reg = fun _ => ⟨0,0⟩ := by
      funext j
      have z := (sum_eq_zero_iff_of_nonneg hn).mp hz j (mem_univ j)
      have gr := hg.2 j
      unfold f at z
      exact congrArg₂ Machine.Pair.mk (by omega : (x.reg j).c = 0) (by omega : (x.reg j).r = 0)
    have clocks : x.timer.clocks = Clocks.rest := by
      have clock (z : Clocks.Clock) (a : z.v ≤ z.x ∧ -z.v ≤ z.x) (b : z.x = 0) :
          z = Clocks.origin :=
        congrArg₂ Clocks.Clock.mk b (by omega : z.v = 0)
      obtain ⟨ha,hb,hc,hd,_⟩ := hg.1
      exact congr (congr (congr (congrArg Clocks.Four.mk (clock x.timer.clocks.A ha (by omega)))
        (clock x.timer.clocks.B hb (by omega))) (clock x.timer.clocks.C hc (by omega))) (clock x.timer.clocks.D hd (by omega))
    have timer : x.timer = Machine.empty :=
      congr (congr (congrArg Machine.Timer.mk clocks)
        (by omega : x.timer.active = 0)) (by omega : x.timer.other = 0)
    exact congrArg₂ Core.mk timer regs
  · rintro rfl
    simp [Core.zero,Core.weight,Machine.empty,Clocks.rest,Clocks.origin]

noncomputable def measure (x : Core R) : ℕ := by
  classical
  exact if x.Guard then x.weight.toNat else 1

theorem measure_eq {x : Core R} (hg : x.Guard) : (measure x : ℤ) = x.weight := by
  simp [measure,hg,Int.toNat_of_nonneg (weight_nonneg hg)]

theorem measure_zero (x : Core R) : measure x = 0 ↔ x = Core.zero := by
  have h0 : (Core.zero (R := R)).Guard :=
    ⟨Numeric.guard_zero,fun _ => ⟨le_rfl,le_rfl⟩⟩
  by_cases hx : x.Guard
  · rw [← weight_zero hx, ← measure_eq hx]
    simp
  · have ne : x ≠ Core.zero := fun h => hx (h.symm ▸ h0)
    simp [measure,hx,ne]

def At (mark : V → Mark) (m : Mark) (x : V × State R) : Prop :=
  mark x.1 = m ∧ x.2.core = Core.zero

def view (R : Type) (mark : V → Mark) : View (V × State R) :=
  ⟨At mark .P,fun x => x.2.B.toNat,fun x => x.2.pulse⟩

variable (g : V → Bool → V × Letter R) (mark : V → Mark)

noncomputable def base : Budgets.Graph (V × Core R) where
  edge x y := ∃ b, (g x.1 b).1 = y.1 ∧ x.2.Guard ∧ y.2.Guard ∧
    y.2 = x.2.next (g x.1 b).2
  mark x := mark x.1
  weight x := measure x.2

def project (x : V × State R) : Budgets.State (V × Core R) :=
  ⟨(x.1,x.2.core),x.2.u,x.2.v⟩

theorem exact_iff (m : Mark) (x : V × State R) :
    (base g mark).Exact m (project x).base ↔ At mark m x := by
  simp only [Budgets.Graph.Exact,base,project,At,measure_zero]

variable {g mark}
variable (same : ∀ v b, (g v b).2.mark = mark v)
variable {a : R} {p : ℕ}

include same in
theorem step {x y : V × State R} (h : Edge a p g x y) :
    (base g mark).Step (project x) (project y) := by
  obtain ⟨b,eq,hx,hy,_,next⟩ := h
  refine ⟨⟨b,eq,hx.1,hy.1,?_⟩,hx.2.2.1,hx.2.2.2.1,hy.2.2.1,hy.2.2.2.1,?_,?_⟩
  · change y.2.core = x.2.core.next (g x.1 b).2
    rw [next]
    rfl
  · simp only [project,next,State.next,charge,Budgets.Graph.delta,base,same,measure_eq hx.1]
  · simp only [project,next,State.next,charge,Budgets.Graph.delta,base,same,measure_eq hx.1]

include same in
theorem exact_visits {x : ℕ → V × State R} (h : ∀ i, Edge a p g (x i) (x (i+1))) (t : ℕ) :
    (∃ n, t ≤ n ∧ (n : ℤ) ≤ t + (x t).2.u ∧ At mark .P (x n)) ∧
    (∃ n, t ≤ n ∧ (n : ℤ) ≤ t + (x t).2.v ∧ At mark .Q (x n)) := by
  have hs (i : ℕ) : (base g mark).Step ((project ∘ x) i) ((project ∘ x) (i+1)) :=
    step same (h i)
  obtain ⟨⟨n,tn,un,hp⟩,⟨m,tm,vm,hq⟩⟩ := Budgets.exact_visits hs t
  exact ⟨⟨n,tn,un,(exact_iff g mark _ _).mp hp⟩,⟨m,tm,vm,(exact_iff g mark _ _).mp hq⟩⟩

/-! ## Recording a finite segment without changing its control choices -/

def Emits (a : R) (p : ℕ) (g : V → Bool → V × Letter R)
    (x : ℕ → V × State R) (w : List (Letter R)) : Prop :=
  ∀ t, ∀ ht : t < w.length, ∃ b, g (x t).1 b = ((x (t+1)).1,w[t]) ∧
    State.Step a p (x t).2 w[t] (x (t+1)).2

def Chooses (g : V → Bool → V × Letter R) (v : V) (l : Letter R) (u : V) : Prop :=
  ∃ b, g v b = (u,l)

variable {x : ℕ → V × State R} {w : List (Letter R)}

theorem record {n : ℕ} (h : ∀ t < n, Edge a p g (x t) (x (t+1))) :
    ∃ w, w.length = n ∧ Emits a p g x w := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨b,eq,s⟩ := h 0 (Nat.succ_pos _)
    obtain ⟨w,hw,tail⟩ := ih (x := fun t => x (t+1)) (fun t ht => h (t+1) (by omega))
    refine ⟨(g (x 0).1 b).2 :: w,by simp [hw],?_⟩
    rintro (_|t) ht
    · exact ⟨b,Prod.ext eq rfl,s⟩
    · exact tail t (Nat.lt_of_succ_lt_succ ht)

namespace Emits

theorem traces (h : Emits a p g x w) :
    Blocks.Trace (Chooses g) (x 0).1 w (x w.length).1 ∧
    Blocks.Trace (State.Step a p) (x 0).2 w (x w.length).2 ∧
    Blocks.Trace (Core.Step a p (x 0).2.B) (x 0).2.core w (x w.length).2.core ∧
    (x w.length).2.B = (x 0).2.B := by
  induction w generalizing x with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons l w ih =>
    obtain ⟨b,c,t⟩ := h 0 (Nat.succ_pos _)
    have e : (x 1).2.B = (x 0).2.B := by rw [t.2.2.2]; rfl
    obtain ⟨ctl,full,core,B⟩ := ih (x := fun i => x (i+1))
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    change Blocks.Trace (Core.Step a p (x 1).2.B) _ _ _ at core
    rw [e] at core
    exact ⟨⟨_,⟨b,c⟩,ctl⟩,⟨_,t,full⟩,⟨_,t.core_step,core⟩,B.trans e⟩

theorem pulse (h : Emits a p g x w) (hn : 0 < w.length) :
    (x w.length).2.pulse = Pulses.run (x 0).2.pulse (w.map Letter.tick) ∧
      ∀ j ≤ w.length, 0 ≤ (Pulses.run (x 0).2.pulse ((w.map Letter.tick).take j)).Z := by
  have guard (i : ℕ) (hi : i ≤ (w.map Letter.tick).length) : 0 ≤ (x i).2.pulse.Z := by
    rw [List.length_map] at hi
    cases i with
    | zero =>
      obtain ⟨_,_,s⟩ := h 0 hn
      exact s.1.2.2.2.2
    | succ i =>
      obtain ⟨_,_,s⟩ := h i hi
      exact s.2.1.2.2.2.2
  have upd (i : ℕ) (hi : i < (w.map Letter.tick).length) :
      (x (i+1)).2.pulse = (x i).2.pulse.step (w.map Letter.tick)[i] := by
    obtain ⟨_,_,s⟩ := h i (by simpa using hi)
    rw [s.2.2.2,List.getElem_map]
    rfl
  simpa only [List.length_map] using
    pulse_of_steps (fun i => (x i).2.pulse) (w.map Letter.tick) guard upd

end Emits

/-- The finite simulation supplies only these four facts. Constancy
of B, the pulse update and all safe prefixes follow from the edge word. -/
structure Report (p r : ℕ) (valid : ℕ → ℕ → Prop) (B : ℤ)
    (w : List (Letter R)) (d : Trial) : Prop where
  input : d.e ≤ B.toNat
  registers : d.total ≤ 2*d.e + p + d.t
  trial : valid d.e d.t
  ticks : w.map Letter.tick = d.word p r

variable {r : ℕ} {valid : ℕ → ℕ → Prop}

theorem Emits.return_of_report (h : Emits a p g x w) {d : Trial}
    (back : At mark .P (x w.length)) (rep : Report p r valid (x 0).2.B w d) :
    (d.word p r).length = w.length ∧
    Return (view R mark) p r valid d (x 0) (x w.length) := by
  have len : (d.word p r).length = w.length := by rw [← rep.ticks,List.length_map]
  have hp := h.pulse (len ▸ d.positive p r)
  rw [rep.ticks] at hp
  exact ⟨len,back,congrArg Int.toNat h.traces.2.2.2,rep.input,rep.registers,rep.trial,
    hp.1,by rw [len]; exact hp.2⟩

/-- Every finite, physically realized tour from an exact P through the
first exact Q and back to the first subsequent exact P. -/
def Reports (a : R) (p : ℕ) (g : V → Bool → V × Letter R) (mark : V → Mark)
    (r : ℕ) (valid : ℕ → ℕ → Prop) : Prop :=
  ∀ (x : ℕ → V × State R) (w : List (Letter R)) (q : ℕ), Emits a p g x w →
    Tour (At mark .P) (At mark .Q) x q w.length →
    ∃ d, Report p r valid (x 0).2.B w d

include same in
theorem reads (rep : Reports a p g mark r valid) :
    Reads (Edge a p g) (view R mark) p r valid := by
  have hp : Visits (Edge a p g) (view R mark).P := by
    intro z hz
    obtain ⟨i,_,_,h⟩ := (exact_visits same hz 0).1
    exact ⟨i,h⟩
  have hq : Visits (Edge a p g) (At mark .Q) := by
    intro z hz
    obtain ⟨i,_,_,h⟩ := (exact_visits same hz 0).2
    exact ⟨i,h⟩
  apply Reads.of_tours hp hq
  intro z q n h tour
  obtain ⟨w,rfl,em⟩ := record h
  obtain ⟨d,hd⟩ := rep z w q em tour
  exact ⟨d,em.return_of_report tour.endP hd⟩

include same in
theorem of_machine [Fintype V] [DecidableEq R] {L : Type} {M : L → Register.Instr R L}
    {pc : L} {i j : R} (hu : RoundMachine.IsUniversal M pc i j)
    (rep : ∀ p, Reports a p g mark r (Universal.valid M pc i j p))
    (make : ∀ p, Builds (Edge a p g) (Universal.valid M pc i j p)) :
    Family.Specification (PhysicalRows.graph a g).rows :=
  PhysicalRows.of_machine a g hu (r := r) ⟨fun _ => view R mark,fun p => reads same (rep p),make⟩

end SLC.PhysicalBudgets
