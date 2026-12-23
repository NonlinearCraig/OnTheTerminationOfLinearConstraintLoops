import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SLC.TrialProgramCore
import SLC.Numeric
import SLC.Budgets

/-!
Common affine updates and guards for the repeated-trial construction.
The finite controller emits a letter on each individual edge.
-/
namespace SLC.Physical

open SLC.TrialProgram (Cell)
open SLC.Machine (Timer Pair)
open SLC.Budgets (Mark)

structure Core (R : Type) where
  timer : Timer
  reg : Cell R → Pair

structure State (R : Type) where
  core : Core R
  B : ℤ
  u : ℤ
  v : ℤ
  pulse : Pulses.State

structure Letter (R : Type) where
  timer : Numeric.Offset
  delta : Cell R → Pair
  sign : ℤ
  tick : ℤ
  mark : Mark

variable {R V : Type}

def Core.zero : Core R := ⟨Machine.empty, fun _ => ⟨0,0⟩⟩

def Core.Guard (x : Core R) : Prop :=
  Numeric.Guard ⟨x.timer,fun _ => ⟨0,0⟩⟩ ∧ ∀ j, 0 ≤ (x.reg j).c ∧ 0 ≤ (x.reg j).r

def Core.next (x : Core R) (e : Letter R) : Core R :=
  ⟨((Numeric.State.mk x.timer (fun _ => ⟨0,0⟩)).next e.timer).timer,
    fun j => ⟨(x.reg j).c + (e.delta j).c, (x.reg j).r + (e.delta j).r⟩⟩

def Core.Check (a : R) (p : ℕ) (B : ℤ) (x : Core R) (e : Letter R) : Prop :=
  (x.reg .alpha).c ≤ B ∧ (x.reg .c).c - (x.reg (.reg a)).c ≤ (p:ℤ) * e.sign

def Core.Step (a : R) (p : ℕ) (B : ℤ) (x : Core R) (e : Letter R) (y : Core R) : Prop :=
  x.Guard ∧ y.Guard ∧ x.Check a p B e ∧ (y.reg .alpha).c ≤ B ∧ y = x.next e

def State.Guard (x : State R) : Prop :=
  x.core.Guard ∧ (x.core.reg .alpha).c ≤ x.B ∧ 0 ≤ x.u ∧ 0 ≤ x.v ∧ 0 ≤ x.pulse.Z

def wait (R : Type) (m : Mark) (tick : ℤ) : Letter R :=
  ⟨Numeric.wait, fun _ => ⟨0,0⟩, 1, tick, m⟩

variable [Fintype R]

def Core.weight (x : Core R) : ℤ :=
  x.timer.clocks.A.x + x.timer.clocks.B.x + x.timer.clocks.C.x + x.timer.clocks.D.x +
  x.timer.active + x.timer.other + ∑ j, ((x.reg j).c + (x.reg j).r)

def charge (x : Core R) (e : Letter R) (m : Mark) : ℤ :=
  -1 + (if e.mark = m then 3 else 0) - 3 * x.weight

def State.next (x : State R) (e : Letter R) : State R :=
  ⟨x.core.next e, x.B, x.u + charge x.core e .P, x.v + charge x.core e .Q, x.pulse.step e.tick⟩

def State.Step (a : R) (p : ℕ) (x : State R) (e : Letter R) (y : State R) : Prop :=
  x.Guard ∧ y.Guard ∧ (x.core.reg .c).c - (x.core.reg (.reg a)).c ≤ (p : ℤ) * e.sign ∧
    y = x.next e

def Edge (a : R) (p : ℕ) (g : V → Bool → V × Letter R)
    (x y : V × State R) : Prop :=
  ∃ b, (g x.1 b).1 = y.1 ∧ State.Step a p x.2 (g x.1 b).2 y.2

theorem State.Step.core_step {a : R} {p : ℕ} {x y : State R} {e : Letter R}
    (h : State.Step a p x e y) : Core.Step a p x.B x.core e y.core := by
  obtain ⟨hx,hy,check,rfl⟩ := h
  exact ⟨hx.1,hy.1,⟨hx.2.1, check⟩,hy.2.1,rfl⟩

end SLC.Physical
