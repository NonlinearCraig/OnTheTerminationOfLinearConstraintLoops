import SLC.Physical
import SLC.TypedGraph

/-!
# Compiling the physical single-edge updates

Each clock uses two integer coordinates, each register a counter and
a complement. The input bound, two budgets, position and signed velocity
are separate. Neither the controller nor its labels need any ordering.
-/

namespace SLC.PhysicalRows

open SLC.Physical
open SLC.TrialProgram (Cell)
open SLC.Budgets (Walk Cycle Mark)
open Finset

variable {V R : Type}

inductive Coord (R : Type)
  | ax | av | bx | bv | cx | cv | dx | dv
  | active | other
  | counter (j : Cell R)
  | complement (j : Cell R)
  | bound | left | right | position | velocity
  deriving Fintype

abbrev Vector (R : Type) := Coord R → ℤ

def flatten (x : State R) : Vector R
  | .ax => x.core.timer.clocks.A.x
  | .av => x.core.timer.clocks.A.v
  | .bx => x.core.timer.clocks.B.x
  | .bv => x.core.timer.clocks.B.v
  | .cx => x.core.timer.clocks.C.x
  | .cv => x.core.timer.clocks.C.v
  | .dx => x.core.timer.clocks.D.x
  | .dv => x.core.timer.clocks.D.v
  | .active => x.core.timer.active
  | .other => x.core.timer.other
  | .counter j => (x.core.reg j).c
  | .complement j => (x.core.reg j).r
  | .bound => x.B
  | .left => x.u
  | .right => x.v
  | .position => x.pulse.Z
  | .velocity => x.pulse.b

def unflatten (x : Vector R) : State R :=
  ⟨⟨⟨⟨⟨x .ax,x .av⟩, ⟨x .bx,x .bv⟩, ⟨x .cx,x .cv⟩, ⟨x .dx,x .dv⟩⟩,
      x .active,x .other⟩, fun j => ⟨x (.counter j),x (.complement j)⟩⟩,
    x .bound,x .left,x .right,⟨x .position,x .velocity⟩⟩

@[simp] theorem unflatten_flatten (x : State R) : unflatten (flatten x) = x := rfl

@[simp] theorem flatten_unflatten (x : Vector R) : flatten (unflatten x) = x := by
  funext i
  cases i <;> rfl

/-- Two signed clock inequalities, the bound on alpha, and the
ordinary nonnegativity rows. Velocity is unrestricted. -/
private def test (x : Vector R) : Coord R → ℤ
  | .ax => x .ax - x .av
  | .av => x .ax + x .av
  | .bx => x .bx - x .bv
  | .bv => x .bx + x .bv
  | .cx => x .cx - x .cv
  | .cv => x .cx + x .cv
  | .dx => x .dx - x .dv
  | .dv => x .dx + x .dv
  | .bound => x .bound - x (.counter .alpha)
  | .velocity => 0
  | i => x i

def guard (i : Coord R) : Vector R →+ ℤ :=
  AddMonoidHom.mk' (fun x => test x i) (by
    intro x y
    cases i <;> simp only [test, Pi.add_apply] <;> omega)

theorem guard_iff (x : State R) : (∀ i, 0 ≤ guard i (flatten x)) ↔ x.Guard := by
  change (∀ i, 0 ≤ test (flatten x) i) ↔ _
  simp only [State.Guard,Core.Guard,Numeric.Guard,Clocks.Clock.Guard]
  constructor
  · intro h
    have ha := h .ax
    have hb := h .av
    have hc := h .bx
    have hd := h .bv
    have he := h .cx
    have hf := h .cv
    have hg := h .dx
    have hh := h .dv
    simp only [test,flatten] at ha hb hc hd he hf hg hh
    refine ⟨⟨⟨?_, ?_, ?_, ?_, h .active,h .other, fun _ => ⟨le_rfl,le_rfl⟩⟩,
      fun j => ⟨h (.counter j), h (.complement j)⟩⟩,
      sub_nonneg.mp (h .bound), h .left,h .right,h .position⟩
    all_goals omega
  · rintro ⟨⟨⟨ha,hb,hc,hd,ht,ho,_⟩,reg⟩,hα,h₁,h₂,hz⟩ i
    cases i with
    | counter j => exact (reg j).1
    | complement j => exact (reg j).2
    | _ => simp only [test,flatten]; omega

def node (x : V × State R) : V × Vector R := (x.1,flatten x.2)
def read (z : V × Vector R) : V × State R := (z.1,unflatten z.2)

@[simp] theorem node_read (z : V × Vector R) : node (read z) = z := by
  simp [node,read]

@[simp] theorem read_node (x : V × State R) : read (node x) = x := rfl

variable [Fintype R]

private def weight (x : Vector R) :=
  x .ax + x .bx + x .cx + x .dx + x .active + x .other +
  ∑ j, (x (.counter j) + x (.complement j))

private theorem weight_add (x y : Vector R) : weight (x+y) = weight x + weight y := by
  have eq (j : Cell R) :
      (x+y) (.counter j) + (x+y) (.complement j) =
        (x (.counter j) + x (.complement j)) + (y (.counter j) + y (.complement j)) := by
    simp only [Pi.add_apply]
    omega
  unfold weight
  simp only [eq, sum_add_distrib]
  simp only [Pi.add_apply]
  omega

private def common (x : Vector R) : Coord R → ℤ
  | .ax => x .ax + 2 * x .av
  | .bx => x .bx + 2 * x .bv
  | .cx => x .cx + 2 * x .cv
  | .dx => x .dx + 2 * x .dv
  | .left => x .left - 3 * weight x
  | .right => x .right - 3 * weight x
  | .position => x .position + x .velocity
  | i => x i

def linear (i : Coord R) : Vector R →+ ℤ :=
  AddMonoidHom.mk' (fun x => common x i) (by
    intro x y
    cases i <;> simp only [common, Pi.add_apply, weight_add] <;> omega)

def offset (l : Letter R) : Vector R
  | .ax | .av => l.timer.accel.A
  | .bx | .bv => l.timer.accel.B
  | .cx | .cv => l.timer.accel.C
  | .dx | .dv => l.timer.accel.D
  | .active => l.timer.active
  | .other => l.timer.other
  | .counter j => (l.delta j).c
  | .complement j => (l.delta j).r
  | .bound | .position => 0
  | .left => -1 + (if l.mark = .P then 3 else 0)
  | .right => -1 + (if l.mark = .Q then 3 else 0)
  | .velocity => l.tick

theorem update (x : State R) (l : Letter R) (i : Coord R) :
    flatten (x.next l) i = linear i (flatten x) + offset l i := by
  change flatten (x.next l) i = common (flatten x) i + offset l i
  have eq : weight (flatten x) = x.core.weight := rfl
  cases i <;> try rfl
  all_goals
    simp only [common,eq,flatten,State.next,charge,offset,Pulses.State.step]
    omega

variable (a : R) (g : V → Bool → V × Letter R)

/-- Only offsets and signs depend on the individual edge. -/
def graph : TypedGraph.T V (Coord R) (Coord R) where
  next v b := (g v b).1
  L := linear
  offset v b := offset (g v b).2
  guard := guard
  rhs := fun _ => 0
  c := .counter .c
  a := .counter (.reg a)
  sign v b := (g v b).2.sign

theorem step_iff (p : ℕ) (x y : V × State R) :
    (graph a g).Step p (node x) (node y) ↔ Edge a p g x y := by
  apply exists_congr
  intro b
  let e := (g x.1 b).2
  change ((g x.1 b).1 = y.1 ∧ (∀ i, 0 ≤ guard i (flatten x.2)) ∧
      (∀ i, 0 ≤ guard i (flatten y.2)) ∧
      (x.2.core.reg .c).c - (x.2.core.reg (.reg a)).c ≤ (p : ℤ) * e.sign ∧
      ∀ i, flatten y.2 i = linear i (flatten x.2) + offset e i) ↔ _
  have upd : (∀ i, flatten y.2 i = linear i (flatten x.2) + offset e i) ↔
      y.2 = x.2.next e := by
    simp only [← update]
    exact ⟨fun h => Function.LeftInverse.injective unflatten_flatten (funext h),
      fun h => by rw [h]; exact fun _ => rfl⟩
  rw [guard_iff,guard_iff,upd]
  rfl

theorem read_iff (p : ℕ) (u v : V × Vector R) :
    Edge a p g (read u) (read v) ↔ (graph a g).Step p u v := by
  rw [← step_iff,node_read,node_read]

private theorem map_cycle {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop}
    (f : X → Y) (h : ∀ x y, A x y → B (f x) (f y)) (c : Cycle A) : Cycle B := by
  have walk {x y} (w : Walk A x y) : Walk B (f x) (f y) := by
    induction w with
    | nil => exact .nil _
    | cons e _ ih => exact .cons (h _ _ e) ih
  obtain ⟨x,y,e,w⟩ := c
  exact ⟨_,_,h _ _ e,walk w⟩

theorem cycle_iff (p : ℕ) : Cycle ((graph a g).Step p) ↔ Cycle (Edge a p g) :=
  ⟨map_cycle read (fun _ _ => (read_iff a g p _ _).mpr),
    map_cycle node (fun _ _ => (step_iff a g p _ _).mpr)⟩

theorem nontermination_iff (p : ℕ) :
    Nontermination ((graph a g).Step p) ↔ Nontermination (Edge a p g) := by
  constructor
  · rintro ⟨_,x,_,h⟩
    exact ⟨_, read ∘ x, rfl,fun i => (read_iff a g p _ _).mpr (h i)⟩
  · rintro ⟨_,x,_,h⟩
    exact ⟨_, node ∘ x, rfl,fun i => (step_iff a g p _ _).mpr (h i)⟩

section Compilation

variable [Fintype V]

theorem rows_cycle (p : ℕ) : Cycle ((graph a g).rows p).Step ↔ Cycle (Edge a p g) :=
  ((graph a g).rows_cycle p).trans (cycle_iff a g p)

theorem rows_nontermination (p : ℕ) :
    Nontermination ((graph a g).rows p).Step ↔ Nontermination (Edge a p g) :=
  ((graph a g).rows_nontermination p).trans (nontermination_iff a g p)

theorem theorem9 (acyclic : ∀ p, ¬Cycle (Edge a p g))
    (sim : ∀ p, Nontermination (Edge a p g) ↔ Source.SomeDivergence p) :
    Family.Specification (graph a g).rows :=
  (graph a g).theorem9 (fun p => mt (cycle_iff a g p).mp (acyclic p))
    (fun p => (nontermination_iff a g p).trans (sim p))

/-- It suffices to check the round protocol on the unnumbered physical
states. No separate branching or cycle premise is needed. -/
theorem of_machine {L : Type} [DecidableEq R] {M : L → Register.Instr R L}
    {pc : L} {i j : R} {r : ℕ} (hu : RoundMachine.IsUniversal M pc i j)
    (h : RoundMachine.Protocol (fun p => Edge a p g) r (Universal.valid M pc i j)) :
    Family.Specification (graph a g).rows :=
  theorem9 a g (fun p => (h.read p).acyclic) (h.simulation hu)

end Compilation

end SLC.PhysicalRows
