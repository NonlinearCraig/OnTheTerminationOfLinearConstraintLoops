import SLC.TrialController
import SLC.Direct

/-!
# Backward clock safety on a finite physical tour

Only the terminal core is assumed exact. The acceleration check covers
every edge of the controller, including its internal vertices. A visit
to Q before the end has one zero-acceleration step available in the
observed suffix, so all four choices of the next clock roles are viable.
-/

namespace SLC.TrialSafety

open SLC.Physical
open SLC.Blocks (Trace Shape Vertex root compile)
open SLC.TrialController (Hub graph)
open SLC.TrialProgram (Program)
open SLC.TrialClock (read state)
open SLC.Control (SafeAll)
open SLC.Phases (Phase)
open SLC.Machine (safe_prev safe_origin)
open SLC.PhysicalBudgets (Emits)

variable {R L V H : Type} {r : ℕ}

def capAccel (a : Clocks.Four ℤ) : Prop := a.A ≤ 1 ∧ a.B ≤ 1 ∧ a.C ≤ 1 ∧ a.D ≤ 1

def Cap (e : Letter R) : Prop := capAccel e.timer.accel

def Capped (g : V → Bool → V × Letter R) : Prop := ∀ v b, Cap (g v b).2

private def ShapeCap : Shape (Letter R) → Prop
  | .single a => Cap a
  | .init a b c d e f g h =>
    Cap a ∧ Cap b ∧ Cap c ∧ Cap d ∧ Cap e ∧ Cap f ∧ Cap g ∧ Cap h
  | .slot a b c d e => Cap a ∧ Cap b ∧ Cap c ∧ Cap d ∧ Cap e

private theorem capped_compile (f : H → Bool → H × Shape (Letter R))
    (ok : ∀ h b, ShapeCap (f h b).2) : Capped (compile f) := by
  intro v b
  cases v with
  | root h =>
    have k := ok h b
    rw [compile]
    cases e : (f h b).2 <;> rw [e] at k
    · exact k
    · exact k.1
    · exact k.1
  | inside h c s =>
    have k := ok h c
    rw [compile]
    cases e : (f h c).2 <;> rw [e] at k
    · cases s <;> cases b <;> exact k
    · obtain ⟨_,a,d,i,j,l,m,n⟩ := k
      cases s <;> cases b <;> first | exact a | exact d | exact i | exact j | exact l | exact m | exact n
    · obtain ⟨_,a,d,i,j⟩ := k
      cases s <;> cases b <;> first | exact a | exact d | exact i | exact j

private theorem cap_rotate (q : Phase) (o : Numeric.Offset) :
    capAccel (Phases.physical q o).accel ↔ capAccel o.accel := by
  fin_cases q
  · rfl
  · exact ⟨fun ⟨d,a,b,c⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨d,a,b,c⟩⟩
  · exact ⟨fun ⟨c,d,a,b⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩⟩
  · exact ⟨fun ⟨b,c,d,a⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨b,c,d,a⟩⟩

private theorem cap_slot (m : TrialClock.Mode) (q : Phase) (d : Pattern R) :
    ShapeCap (shape m q d) := by
  cases m <;>
    simp only [shape,TrialClock.shape,TrialClock.pattern,Control.mapped,decorate,ShapeCap,
      Cap,Pattern.letter,cap_rotate] <;> simp only [capAccel,TrialClock.action] <;> decide

private theorem cap_init : ShapeCap (warm R TrialClock.warmup) := by
  simp only [warm,TrialClock.warmup,TrialClock.prep,ShapeCap,Cap,capAccel]
  decide

theorem cap_wait (R : Type) (m : Budgets.Mark) (t : ℤ) : Cap (wait R m t) :=
  let le : (0:ℤ) ≤ 1 := by decide
  ⟨le,le,le,le⟩

theorem cap_graph [DecidableEq R] (P : Program R L r) : Capped (graph P) := by
  apply capped_compile
  intro h b
  cases h with
  | P =>
    cases b
    · exact cap_wait R .P 0
    · exact cap_init
  | Q =>
    cases b
    · exact cap_wait R .Q 0
    · exact cap_wait R .Q (-1)
  | abc q => exact cap_slot .abc q (finish true)
  | ab q => exact cap_slot .ab q (finish false)
  | a q => exact cap_slot .a q (finish false)
  | _ => exact cap_slot _ _ _

variable {a : R} {p : ℕ} {B : ℤ} {x y : Core R} {e : Letter R} {w : List (Letter R)}
    {g : V → Bool → V × Letter R}

theorem cap_word {v u : V} (cap : Capped g) (ctl : ControlWords.Drives g v w u) :
    ∀ o ∈ w, Cap o := by
  induction w generalizing v with
  | nil => simp
  | cons o w ih =>
    obtain ⟨v',⟨b,ev⟩,rest⟩ := ctl
    intro l h
    rcases List.mem_cons.mp h with rfl|h
    · have c := cap v b
      rw [ev] at c
      exact c
    · exact ih rest _ h

theorem safe_zero : SafeAll (state (Core.zero (R := R)).timer) :=
  ⟨safe_origin,safe_origin,safe_origin,safe_origin⟩

theorem safe_step (h : Core.Step a p B x e y) (cap : Cap e)
    (hy : SafeAll (state y.timer)) : SafeAll (state x.timer) := by
  obtain ⟨⟨⟨g₁,g₂,g₃,g₄,_⟩,_⟩,_,_,_,rfl⟩ := h
  obtain ⟨a,b,c,d⟩ := cap
  obtain ⟨sa,sb,sc,sd⟩ := hy
  exact ⟨safe_prev g₁ a sa,safe_prev g₂ b sb,safe_prev g₃ c sc,safe_prev g₄ d sd⟩

theorem safe_trace (h : Trace (Core.Step a p B) x w y) (cap : ∀ o ∈ w, Cap o)
    (hy : SafeAll (state y.timer)) : SafeAll (state x.timer) := by
  induction w generalizing x with
  | nil =>
    have eq : x = y := h
    exact eq.symm ▸ hy
  | cons e w ih =>
    obtain ⟨t,step,rest⟩ := h
    exact safe_step step (cap _ List.mem_cons_self) (ih rest (fun o ho => cap _ (List.mem_cons_of_mem _ ho)))

theorem coast (h : Core.Step a p B x e y) (timer : e.timer = Numeric.wait)
    (hy : SafeAll (state y.timer)) (q : Phase) : (read q x.timer).viable := by
  have step : Numeric.Step (state x.timer) Numeric.wait (state y.timer) := by
    refine ⟨h.1.1,h.2.1.1,?_⟩
    rw [h.2.2.2.2,Core.next,timer]
    rfl
  exact Direct.after_wait step hy q

theorem viable_wait {t : ℤ}
    (h : Trace (Core.Step a p B) x (wait R .Q t :: w) Core.zero)
    (cap : ∀ o ∈ w, Cap o) (q : Phase) : (read q x.timer).viable := by
  obtain ⟨mid,step,rest⟩ := h
  exact coast step rfl (safe_trace rest cap (safe_zero (R := R))) q

variable [Fintype R]

theorem safe_at {seq : ℕ → V × State R} (c : Capped g) (em : Emits a p g seq w)
    (zero : (seq w.length).2.core = Core.zero) {i : ℕ} (hi : i ≤ w.length) :
    SafeAll (state (seq i).2.core.timer) := by
  induction hi using Nat.decreasingInduction with
  | self => rw [zero]; exact safe_zero (R := R)
  | of_succ j hj ih =>
    obtain ⟨b,h,step⟩ := em j hj
    have cap := c (seq j).1 b
    rw [h] at cap
    exact safe_step step.core_step cap ih

theorem q_viable [DecidableEq R] (P : Program R L r)
    {seq : ℕ → Vertex (Hub L r) × State R} (em : Emits a p (graph P) seq w)
    (zero : (seq w.length).2.core = Core.zero) {i : ℕ} (hi : i < w.length)
    (atQ : (seq i).1 = root .Q) (q : Phase) :
    (read q (seq i).2.core.timer).viable := by
  obtain ⟨b,h,step⟩ := em i hi
  have timer : w[i].timer = Numeric.wait := by
    have eq := congrArg (fun t => t.2.timer) h
    rw [atQ] at eq
    exact eq.symm.trans (by cases b <;> rfl)
  exact coast step.core_step timer (safe_at (cap_graph P) em zero hi) q

end SLC.TrialSafety
