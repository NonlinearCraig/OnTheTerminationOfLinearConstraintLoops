import SLC.PhysicalData
import SLC.TrialClockBounds

/-! Exact projection of a physical word onto the clock and register traces. -/
namespace SLC.Physical

open SLC.Blocks
open SLC.TrialClock (state Legal)
open SLC.Clocks (Balance)
open SLC.Machine (Timer)
open SLC.TrialProgram (Cell)

variable {R : Type} {a : R} {p : ℕ} {B : ℤ} {x y : Core R} {e : Letter R}
  {v w : List (Letter R)}

def Clean (w : List (Letter R)) : Prop :=
  ∀ o ∈ w.map Letter.timer, o.delta = fun _ => ⟨0,0⟩

theorem clean_strip (m q r) (f : Pattern R) : Clean (strip m q f r) := by
  unfold Clean
  rw [strip_timer]
  exact fun _ h => TrialClock.slot_delta m q r h

theorem Clean.append (h : Clean v) (g : Clean w) : Clean (v++w) := by
  intro o ho
  rw [List.map_append,List.mem_append] at ho
  exact ho.elim (h o) (g o)

theorem Clean.take (h : Clean w) (k : ℕ) : Clean (w.take k) := by
  intro o ho
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ho
  exact h _ (List.mem_map.mpr ⟨e,List.mem_of_mem_take he,rfl⟩)

theorem trace_append {X O : Type} {D : X → O → X → Prop} {x z : X} {s t : List O} :
    Trace D x (s++t) z ↔ ∃ y, Trace D x s y ∧ Trace D y t z := by
  induction s generalizing x with
  | nil => simp [Trace]
  | cons o s ih =>
    simp only [List.cons_append, Trace, ih]
    exact ⟨fun ⟨u,h,y,a,b⟩ => ⟨y,⟨u,h,a⟩,b⟩,fun ⟨y,⟨u,h,a⟩,b⟩ => ⟨u,h,y,a,b⟩⟩

theorem trace_take {X O : Type} {D : X → O → X → Prop} {x z : X} {w : List O}
    (h : Trace D x w z) (k : ℕ) : ∃ y, Trace D x (w.take k) y ∧ Trace D y (w.drop k) z := by
  rw [← trace_append,List.take_append_drop]
  exact h

theorem trace_unique (h : Trace (Core.Step a p B) x w y)
    {z} (k : Trace (Core.Step a p B) x w z) : y = z := by
  induction w generalizing x with
  | nil => exact (show x = y from h).symm.trans k
  | cons e w ih =>
    obtain ⟨_,⟨_,_,_,_,rfl⟩,h⟩ := h
    obtain ⟨_,⟨_,_,_,_,rfl⟩,k⟩ := k
    exact ih h k

private theorem signed_cons :
    Signed a p B x.reg (e::w) ↔ x.Check a p B e ∧ Signed a p B (x.next e).reg w := by
  have h (k : ℕ) (j : Cell R) :
      value x.reg (e::w) (k+1) j = value (x.next e).reg w k j := by
    simp [value,Core.next,add_assoc]
  constructor
  · intro g
    refine ⟨by dsimp [Core.Check]; simpa [value] using g 0 (by simp), fun k hk => ?_⟩
    have hk' := g (k + 1) (Nat.succ_lt_succ hk)
    rw [List.getElem_cons_succ e w k (Nat.succ_lt_succ hk)] at hk'
    simpa [h] using hk'
  · rintro ⟨g,u⟩ (_|k) hk
    · dsimp [Core.Check] at g; simpa [value] using g
    · simpa [h, List.getElem_cons_succ] using u k (by simpa using hk)

private theorem counters_cons :
    Counters x.reg (e::w) y.reg ↔ (∀ j, 0 ≤ (x.reg j).c ∧ 0 ≤ (x.reg j).r) ∧
      Counters (x.next e).reg w y.reg := by
  simp only [Counters, List.map_cons, Balance, Core.next]
  exact ⟨fun h => ⟨fun j => ⟨(h j).1.1,(h j).2.1⟩,fun j => ⟨(h j).1.2,(h j).2.2⟩⟩,
    fun ⟨g,k⟩ j => ⟨⟨(g j).1,(k j).1⟩,⟨(g j).2,(k j).2⟩⟩⟩

private theorem timer_cons (d : e.timer.delta = fun _ => ⟨0,0⟩) :
    Legal x.timer ((e::w).map Letter.timer) y.timer ↔ Numeric.Guard (state x.timer) ∧
      Numeric.Guard (state (x.next e).timer) ∧
        Legal (x.next e).timer (w.map Letter.timer) y.timer := by
  have eq : (state x.timer).next e.timer = state (x.next e).timer := by
    simp [state,Core.next,Numeric.State.next,d]
  simp only [Legal,List.map_cons,Trace,Numeric.Step,eq]
  exact ⟨fun ⟨_,⟨g,h,hx⟩,k⟩ => by subst_vars; exact ⟨g,h,k⟩,
    fun ⟨g,h,k⟩ => ⟨_,⟨g,h,rfl⟩,k⟩⟩

private def guarded (a : R) (p : ℕ) (B : ℤ) (x : Core R)
    (w : List (Letter R)) (y : Core R) : Prop :=
  x.Guard ∧ (x.reg .alpha).c ≤ B ∧ Trace (Core.Step a p B) x w y

private theorem guarded_cons :
    guarded a p B x (e::w) y ↔ x.Guard ∧ x.Check a p B e ∧ guarded a p B (x.next e) w y := by
  constructor
  · rintro ⟨g,_,_,⟨_,u,h,v,rfl⟩,t⟩
    exact ⟨g,h,u,v,t⟩
  · rintro ⟨g,h,u,v,t⟩
    exact ⟨g,h.1,_,⟨g,u,h,v,rfl⟩,t⟩

private theorem data (hw : Clean w) :
    guarded a p B x w y ↔ Numeric.Guard (state x.timer) ∧
      Legal x.timer (w.map Letter.timer) y.timer ∧ Counters x.reg w y.reg ∧
      Signed a p B x.reg w ∧ (y.reg .alpha).c ≤ B := by
  induction w generalizing x with
  | nil =>
    simp only [guarded, Core.Guard, Trace, Legal, List.map_nil, Counters, Balance, state,
      Numeric.State.mk.injEq, and_true]
    constructor
    · rintro ⟨⟨g,h⟩,b,rfl⟩
      exact ⟨g,rfl,fun j => ⟨⟨(h j).1,rfl⟩,⟨(h j).2,rfl⟩⟩,by simp [Signed],b⟩
    · rintro ⟨g,h,c,_,b⟩
      have hr : x.reg = y.reg := by
        funext j
        have hc := (c j).1.2
        have hd := (c j).2.2
        cases he : x.reg j
        cases hf : y.reg j
        rw [he,hf] at hc hd
        simp only [Machine.Pair.mk.injEq]
        exact ⟨hc.symm,hd.symm⟩
      have eq : x = y := by cases x; cases y; exact congrArg₂ Core.mk h hr
      subst y
      exact ⟨⟨g,fun j => ⟨(c j).1.1,(c j).2.1⟩⟩,b,rfl⟩
  | cons e w ih =>
    have d := hw e.timer (by simp)
    have rest : Clean w := fun o ho => hw o (by simp [ho])
    rw [guarded_cons, ih rest, timer_cons d, signed_cons, counters_cons]
    exact ⟨fun ⟨⟨ga,gb⟩,k,h,t,c,s,b⟩ => ⟨ga,⟨ga,h,t⟩,⟨gb,c⟩,⟨k,s⟩,b⟩,
      fun ⟨ga,⟨_,h,t⟩,⟨gb,c⟩,⟨k,s⟩,b⟩ => ⟨⟨ga,gb⟩,k,h,t,c,s,b⟩⟩

theorem trace_iff (hw : Clean w) (ne : w ≠ []) :
    Trace (Core.Step a p B) x w y ↔ Legal x.timer (w.map Letter.timer) y.timer ∧
      Counters x.reg w y.reg ∧ Signed a p B x.reg w ∧ (y.reg .alpha).c ≤ B := by
  constructor
  · intro h
    have src : x.Guard ∧ (x.reg .alpha).c ≤ B := by
      cases w with
      | nil => contradiction
      | cons => obtain ⟨_,e,_⟩ := h; exact ⟨e.1,e.2.2.1.1⟩
    exact ((data hw).mp ⟨src.1,src.2,h⟩).2
  · intro h
    have g : Numeric.Guard (state x.timer) := by
      cases w with
      | nil => contradiction
      | cons => obtain ⟨_,e,_⟩ := h.1; exact e.1
    exact ((data hw).mpr ⟨g,h⟩).2.2

theorem project (hw : Clean w) (h : Trace (Core.Step a p B) x w y) (g : x.Guard) :
    Legal x.timer (w.map Letter.timer) y.timer ∧ Counters x.reg w y.reg := by
  by_cases ne : w = []
  · subst w
    change x = y at h
    subst y
    exact ⟨rfl,fun j => ⟨⟨(g.2 j).1,rfl⟩,⟨(g.2 j).2,rfl⟩⟩⟩
  · exact ⟨((trace_iff hw ne).mp h).1,((trace_iff hw ne).mp h).2.1⟩

end SLC.Physical
