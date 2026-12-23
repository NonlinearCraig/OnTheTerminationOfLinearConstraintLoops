import SLC.Numeric
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Iterate

/-!
# Recording the clock and quota roles in finite control

Each slot advances the phase modulo four. Reading the same physical
state in the new phase rotates the four clocks and swaps the two
quotas. The corresponding physical offset uses the inverse rotation.
-/

namespace SLC.Phases

open SLC.Numeric

abbrev Phase := Fin 4

def next (p : Phase) : Phase := p + 1

def rotate (s : State) : State :=
  ⟨⟨s.timer.clocks.rotate, s.timer.other, s.timer.active⟩, s.reg⟩

def role (p : Phase) (s : State) : State := rotate^[p.val] s

private def backwards (o : Offset) : Offset :=
  ⟨o.accel.beforeRotation, o.other, o.active, o.delta⟩

def physical (p : Phase) (o : Offset) : Offset := backwards^[p.val] o

theorem role_zero (s : State) : role 0 s = s := rfl

theorem role_next (p : Phase) (s : State) : role (next p) s = rotate (role p s) := by
  fin_cases p <;> rfl

theorem role_reg (p : Phase) (s : State) : (role p s).reg = s.reg := by
  fin_cases p <;> rfl

theorem role_surj (p : Phase) (s : State) : ∃ t, role p t = s := by
  exact ⟨role (-p) s, by fin_cases p <;> rfl⟩

theorem role_inj (p : Phase) {s t : State} (h : role p s = role p t) : s = t := by
  have h' := congrArg (role (-p)) h
  fin_cases p <;> exact h'

private theorem guard_rotate (s : State) : Guard (rotate s) ↔ Guard s := by
  simp only [Guard, rotate, Clocks.Four.rotate]
  grind

theorem guard_iff (p : Phase) (s : State) : Guard (role p s) ↔ Guard s := by
  have rot (n : ℕ) : Guard (rotate^[n] s) ↔ Guard s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', guard_rotate, ih]
  exact rot p.val

theorem role_empty (p : Phase) : role p zero = zero := by
  fin_cases p <;> rfl

theorem step_iff (p : Phase) (o : Offset) (s t : State) :
    Step s (physical p o) t ↔ Step (role p s) o (role p t) := by
  have commute : role p (s.next (physical p o)) = (role p s).next o := by
    fin_cases p <;> rfl
  unfold Step
  rw [guard_iff, guard_iff, ← commute]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨congrArg (role p), role_inj p⟩

end SLC.Phases
