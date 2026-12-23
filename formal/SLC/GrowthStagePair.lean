import SLC.Stages
import SLC.PhysicalGrow

/-!
# One operation in a physical expansion

The two free repetition counts are forced from the entry clock configuration
and viability at the next boundary. Only the last operation uses the two
switching modes. Both switching slots still grow the capacity by one.
-/

namespace SLC.GrowthStage

open Physical
open TrialClock (Mode read src dst step)
open Phases (Phase)
open TrialProgram (Op Store Program Label Live Legal table)
open Reserves (growing)

variable {R L V : Type} {p B n r : ℕ} {x y : Core R} {w : List (Letter R)}
    {q z : Phase} {a : R}

/-- Backward viability works for any expansion by two-slot operations. -/
theorem back {D : V → Bool → Duo R × Option V} {v : Option V}
    (exp : Expansion D v q w z) (h : Path a p B x w y) (hy : (read z y.timer).viable) :
    (read q x.timer).viable := by
  induction exp generalizing x with
  | done =>
    have e : x = y := h
    exact e.symm ▸ hy
  | @more _ d _ q _ _ _ _ _ _ _ ih =>
    obtain ⟨t,g,k⟩ := trace_append.mp h
    exact d.back q g (ih k hy)

def mode : Option (Label L r) → Mode
  | some _ => .grow
  | none => .stay

def Active (P : Program R L r) : Option (Label L r) → Prop
  | some v => Live P v
  | none => True

structure Entry (u : Option (Label L r)) (q : Phase) (n : ℕ) (x : Core R) (s : Store R) :
    Prop where
  size : 4 ≤ n
  small : ∀ i, s i < n
  timer : read q x.timer = src (mode u) n
  regs : x.reg = enc n s

variable [DecidableEq R] {P : Program R L r} {v : Label L r} {b : Bool}
    {u : Option (Label L r)} {o : Op R} {s : Store R} {d : Duo R}

def duo (o : Op R) : Option (Label L r) → Duo R
  | some _ => ⟨.grow,.grow,grow o false,grow o true,fun _ => rfl⟩
  | none => ⟨.switch₁,.switch₂,grow o false,grow o true,fun _ => rfl⟩

theorem edge (h : table P v b = (o,u)) : growth P v b = (duo o u,u) := by
  unfold growth
  rw [h]
  cases u <;> rfl

theorem lookup (e : growth P v b = (d,u)) : ∃ o, table P v b = (o,u) ∧ d = duo o u := by
  rcases h : table P v b with ⟨o',u'⟩
  rw [edge h] at e
  cases e
  exact ⟨_,rfl,rfl⟩

omit [DecidableEq R] in
theorem active_next (hv : Live P v) (h : table P v b = (o,u)) : Active P u := by
  cases u with
  | some l => exact TrialProgram.table_live hv h
  | none => trivial

private theorem first (o : Op R) (u : Option (Label L r)) (n : ℕ) :
    src (duo o u).m n = src .grow n := by cases u <;> rfl

private theorem firstSize (o : Op R) (u : Option (Label L r)) (n : ℕ) :
    step (duo o u).m n = n+1 := by cases u <;> rfl

private theorem lastSize (o : Op R) (u : Option (Label L r)) (n : ℕ) :
    step (duo o u).l (step (duo o u).m n) = n+2 := by cases u <;> rfl

private theorem lastTimer (o : Op R) (u : Option (Label L r)) (n : ℕ) :
    dst (duo o u).l (step (duo o u).m n) = src (mode u) (n+2) := by cases u <;> rfl

private theorem actual (o : Op R) (u : Option (Label L r)) (q : Phase) (n : ℕ) :
    (duo o u).actual q n = growWord (duo o u).m (duo o u).l q o n := by
  cases u <;> rfl

private theorem small_next (h : Legal a p B o s) (hs : ∀ i, s i < n) :
    ∀ i, TrialProgram.next o s i < n+2 := by
  intro i
  have := Machine.Effect.bound (TrialProgram.effect_next h.1 i)
  have := hs i
  omega

theorem force_one {k l : ℕ} (hx : Entry (some v) q n x s)
    (path : Path a p B x ((duo o u).pair q k l) y)
    (hy : (read (Duo.phase q) y.timer).viable) :
    Legal a p B o s ∧ Entry u (Duo.phase q) (n+2) y (TrialProgram.next o s) ∧
      ((duo o u).pair q k l).length = n+(n+1) := by
  let D := duo o u
  have start : read q x.timer = src D.m n := hx.timer.trans (first o u n).symm
  obtain ⟨hk,hl,ht⟩ := D.force q hx.size start path hy
  subst k l
  change Path a p B x (D.actual q n) y at path
  obtain ⟨_,h₁,h₂,_⟩ := (trace_iff (D.clean q _ _) (D.ne q _ _)).mp path
  change Counters x.reg ((duo o u).actual q n) y.reg at h₁
  change Signed a p B x.reg ((duo o u).actual q n) at h₂
  rw [actual,hx.regs] at h₁ h₂
  obtain ⟨ok,eq⟩ := (grow_iff a p B D.m D.l q o s y.reg hx.size hx.small).mp ⟨h₁,h₂⟩
  refine ⟨ok,⟨by have := hx.size; omega, small_next ok hx.small,
    ht.trans (lastTimer o u n),eq⟩,?_⟩
  exact (D.size q hx.size).trans (congrArg (n+·) (firstSize o u n))

theorem build_one (u : Option (Label L r)) (hx : Entry (some v) q n x s)
    (ok : Legal a p B o s) :
    ∃ y, Bounded a p B (n+2) x ((duo o u).actual q n) y ∧
      Entry u (Duo.phase q) (n+2) y (TrialProgram.next o s) ∧
      ((duo o u).actual q n).length = n+(n+1) := by
  let D := duo o u
  have start : read q x.timer = src D.m n := hx.timer.trans (first o u n).symm
  let bank := enc (n+2) (TrialProgram.next o s)
  have data : Counters x.reg ((duo o u).actual q n) bank ∧
      Signed a p B x.reg ((duo o u).actual q n) := by
    rw [actual,hx.regs]
    exact (grow_iff a p B D.m D.l q o s bank hx.size hx.small).mpr ⟨ok,rfl⟩
  have cr : RegisterBound (step D.l (step D.m n)) x.reg (D.actual q n) := by
    rw [hx.regs,show D = duo o u from rfl,actual,lastSize]
    exact grow_bound _ _ _ _ s hx.size
  obtain ⟨y,h,ht,hr⟩ := D.build q hx.size start data.1 data.2 (grow_alpha ok rfl) cr
  rw [show D = duo o u from rfl,lastSize] at h
  exact ⟨y,h,⟨by have := hx.size; omega,small_next ok hx.small,ht.trans (lastTimer o u n),hr⟩,
    (D.size q hx.size).trans (congrArg (n+·) (firstSize o u n))⟩

theorem ticks {u : Option (Label L r)} (exp : Expansion (growth P) u q w z) :
    w.map Letter.tick = List.replicate w.length 0 := by
  induction exp with
  | done => rfl
  | @more v d u q w z b k l e tail ih =>
    obtain ⟨o,_,rfl⟩ := lookup e
    cases u <;> simp only [Duo.pair,duo,List.map_append,strip_ticks,ih,List.length_append,
      strip_length,grow,List.replicate_append_replicate]

theorem growing_step (hn : 4 ≤ n) : growing (n+2) = growing n + (n+(n+1)) := by
  unfold growing
  rw [show n+2-4 = (n-4)+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
  omega

end SLC.GrowthStage
