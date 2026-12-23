import SLC.Machine

/-!
# Physical coordinates of the direct simulation

The outgoing edge supplies one offset. Clock positions use the old
velocities. A change of clock roles has no effect on these coordinates.
-/

namespace SLC.Numeric

open SLC.Clocks SLC.Machine

structure State where
  timer : Timer
  reg : Bool → Pair

structure Offset where
  accel : Four Int
  active : Int
  other : Int
  delta : Bool → Pair

def State.next (s : State) (w : Offset) : State :=
  ⟨⟨⟨s.timer.clocks.A.step w.accel.A, s.timer.clocks.B.step w.accel.B,
      s.timer.clocks.C.step w.accel.C, s.timer.clocks.D.step w.accel.D⟩,
      s.timer.active + w.active, s.timer.other + w.other⟩,
   fun i => ⟨(s.reg i).c + (w.delta i).c, (s.reg i).r + (w.delta i).r⟩⟩

def Guard (s : State) : Prop :=
  s.timer.clocks.A.Guard ∧ s.timer.clocks.B.Guard ∧
  s.timer.clocks.C.Guard ∧ s.timer.clocks.D.Guard ∧
  0 ≤ s.timer.active ∧ 0 ≤ s.timer.other ∧
  ∀ i, 0 ≤ (s.reg i).c ∧ 0 ≤ (s.reg i).r

def Step (s : State) (w : Offset) (t : State) : Prop :=
  Guard s ∧ Guard t ∧ t = s.next w

def zero : State := ⟨Machine.empty, fun _ => ⟨0,0⟩⟩

def wait : Offset := ⟨⟨0,0,0,0⟩, 0, 0, fun _ => ⟨0,0⟩⟩

def Edge {V : Type} (f : V → Bool → V × Offset) (x y : V × State) : Prop :=
  ∃ b, (f x.1 b).1 = y.1 ∧ Step x.2 (f x.1 b).2 y.2

theorem guard_zero : Guard zero := by
  simp [Guard, zero, Machine.empty, rest, Clock.Guard, origin]

theorem wait_zero : Step zero wait zero := ⟨guard_zero, guard_zero, rfl⟩

end SLC.Numeric
