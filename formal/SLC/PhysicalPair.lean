import SLC.PhysicalTrace
import SLC.Reserves
import Mathlib.Tactic.Linarith

/-! Clock forcing and prefix estimates for two consecutive slots. -/
namespace SLC.Physical
open SLC.Blocks
open SLC.TrialClock (Mode Legal read src dst step)
open SLC.Phases (Phase)
open SLC.Machine (Timer)
open SLC.TrialProgram (Cell)

variable {R : Type} {a : R} {p B N n : ℕ} {x y z : Core R} {v w : List (Letter R)}

abbrev Path (a : R) (p B : ℕ) := Trace (Core.Step a p (B:ℤ))

def Limit (n : ℕ) (x : Core R) : Prop :=
  TrialClock.Bounded n x.timer ∧ ∀ j, (x.reg j).c + (x.reg j).r ≤ (n:ℤ)

theorem Limit.mono (h : Limit n x) (b : n ≤ N) : Limit N x :=
  ⟨h.1.mono b, fun j => (h.2 j).trans (by exact_mod_cast b)⟩

theorem Limit.weight [Fintype R] {r : ℕ} (h : Limit n x)
    (hr : Fintype.card (Cell R) = r) (hn : 1 ≤ n) :
    x.weight ≤ (((9+r)*n^2 : ℕ):ℤ) := by
  have reg : (∑ j, ((x.reg j).c + (x.reg j).r)) ≤ (r:ℤ)*n := by
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.2 j)
    simpa [hr] using h'
  obtain ⟨A,B,C,D,hq⟩ := h.1
  have nn : (n:ℤ) ≤ (n:ℤ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by omega) (by omega)
  have rn := mul_le_mul_of_nonneg_left nn (Int.natCast_nonneg r)
  unfold Core.weight
  push_cast
  linarith

structure Bounded (a : R) (p B n : ℕ) (x : Core R) (w : List (Letter R))
    (y : Core R) : Prop where
  path : Path a p B x w y
  bound : ∀ k z, Path a p B x (w.take k) z → Limit n z

theorem Bounded.mono (h : Bounded a p B n x w y) (b : n ≤ N) :
    Bounded a p B N x w y :=
  ⟨h.path,fun k z g => (h.bound k z g).mono b⟩

theorem Bounded.append (h : Bounded a p B N x v y) (g : Bounded a p B N y w z) :
    Bounded a p B N x (v++w) z := by
  refine ⟨trace_append.mpr ⟨y,h.path,g.path⟩,?_⟩
  intro k u hu
  by_cases le : k ≤ v.length
  · rw [List.take_append_of_le_length le] at hu
    exact h.bound k u hu
  · rw [show k = v.length + (k - v.length) by omega,List.take_length_add_append] at hu
    obtain ⟨t,ht,hu⟩ := trace_append.mp hu
    rw [trace_unique ht h.path] at hu
    exact g.bound _ _ hu

def ClockBound (n : ℕ) (x : Timer) (w : List Numeric.Offset) : Prop :=
  ∀ k t, Legal x (w.take k) t → TrialClock.Bounded n t

theorem ClockBound.mono {s : Timer} {l : List Numeric.Offset} (h : ClockBound n s l)
    (b : n ≤ N) : ClockBound N s l := fun k t g => (h k t g).mono b

private theorem numeric_fun {l : List Numeric.Offset} {x y z : Numeric.State}
    (h : Trace Numeric.Step x l y) (g : Trace Numeric.Step x l z) : y = z := by
  induction l generalizing x with
  | nil => exact (show x = y from h).symm.trans g
  | cons o l ih =>
    obtain ⟨_,⟨_,_,rfl⟩,h⟩ := h
    obtain ⟨_,⟨_,_,rfl⟩,g⟩ := g
    exact ih h g

theorem ClockBound.append {s t : Timer} {l l' : List Numeric.Offset}
    (h : ClockBound n s l) (g : ClockBound n t l') (hl : Legal s l t) :
    ClockBound n s (l++l') := by
  intro k u hu
  by_cases le : k ≤ l.length
  · rw [List.take_append_of_le_length le] at hu
    exact h k _ hu
  · rw [show k = l.length + (k-l.length) by omega,List.take_length_add_append] at hu
    obtain ⟨m,hm,hu⟩ := trace_append.mp hu
    have eq : m = TrialClock.state t := numeric_fun hm hl
    subst m
    exact g _ u hu

theorem bounded_of_data (hw : Clean w) (ne : w ≠ [])
    (time : Legal x.timer (w.map Letter.timer) y.timer)
    (regs : Counters x.reg w y.reg) (guards : Signed a p B x.reg w)
    (last : (y.reg .alpha).c ≤ (B:ℤ))
    (ct : ClockBound n x.timer (w.map Letter.timer))
    (cr : RegisterBound n x.reg w) : Bounded a p B n x w y := by
  have h : Path a p B x w y := (trace_iff hw ne).mpr ⟨time,regs,guards,last⟩
  have hg : x.Guard := by
    cases w with
    | nil => contradiction
    | cons => obtain ⟨_,e,_⟩ := h; exact e.1
  refine ⟨h,?_⟩
  intro k z hz
  obtain ⟨clock,reg⟩ := project (hw.take k) hz hg
  rw [List.map_take] at clock
  exact ⟨ct k _ clock,cr k _ reg⟩

structure Duo (R : Type) where
  m : Mode
  l : Mode
  f : Pattern R
  g : Pattern R
  link : ∀ n, dst m n = src l (step m n)

namespace Duo

variable (d : Duo R) (q : Phase)

def phase (q : Phase) := Phases.next (Phases.next q)

def pair (r s : ℕ) := strip d.m q d.f r ++ strip d.l (Phases.next q) d.g s

def length (n : ℕ) := n + step d.m n

def actual (n : ℕ) := d.pair q (n-4) (step d.m n-4)

theorem clean (r s : ℕ) : Clean (d.pair q r s) :=
  (clean_strip _ _ _ _).append (clean_strip _ _ _ _)

theorem ne (r s : ℕ) : d.pair q r s ≠ [] := by
  intro eq
  have := congrArg List.length eq
  simp [pair,strip_length] at this

theorem step_le (m : Mode) (i : ℕ) : i ≤ step m i := by
  cases m <;> simp [step]

theorem size (hn : 4 ≤ n) : (d.actual q n).length = d.length n := by
  simp only [actual,pair,List.length_append,strip_length,length]
  have := step_le d.m n
  omega

theorem back {r s : ℕ} (h : Path a p B x (d.pair q r s) y)
    (hy : (read (phase q) y.timer).viable) : (read q x.timer).viable := by
  obtain ⟨u,v,w⟩ := trace_append.mp h
  have h₁ := ((trace_iff (clean_strip d.m q r d.f)
    (fun e => by have := congrArg List.length e; simp [strip_length] at this)).mp v).1
  have h₂ := ((trace_iff (clean_strip d.l (Phases.next q) s d.g)
    (fun e => by have := congrArg List.length e; simp [strip_length] at this)).mp w).1
  rw [strip_timer] at h₁ h₂
  exact TrialClock.backward h₁ (TrialClock.backward h₂ hy)

theorem force {r s : ℕ} (hn : 4 ≤ n) (start : read q x.timer = src d.m n)
    (h : Path a p B x (d.pair q r s) y) (hy : (read (phase q) y.timer).viable) :
    r = n-4 ∧ s = step d.m n-4 ∧
      read (phase q) y.timer = dst d.l (step d.m n) := by
  obtain ⟨u,v,w⟩ := trace_append.mp h
  have h₁ := ((trace_iff (clean_strip d.m q r d.f)
    (fun e => by have := congrArg List.length e; simp [strip_length] at this)).mp v).1
  have h₂ := ((trace_iff (clean_strip d.l (Phases.next q) s d.g)
    (fun e => by have := congrArg List.length e; simp [strip_length] at this)).mp w).1
  rw [strip_timer] at h₁ h₂
  obtain ⟨hr,hm⟩ := TrialClock.forced hn start h₁ (TrialClock.backward h₂ hy)
  rw [d.link] at hm
  obtain ⟨hs,last⟩ := TrialClock.forced (hn.trans (step_le _ _)) hm h₂ hy
  exact ⟨by omega,by omega,last⟩

theorem build (hn : 4 ≤ n) (start : read q x.timer = src d.m n)
    {bank : Bank R} (regs : Counters x.reg (d.actual q n) bank)
    (guards : Signed a p B x.reg (d.actual q n)) (last : (bank .alpha).c ≤ (B:ℤ))
    (cr : RegisterBound (step d.l (step d.m n)) x.reg (d.actual q n)) :
    ∃ y, Bounded a p B (step d.l (step d.m n)) x (d.actual q n) y ∧
      read (phase q) y.timer = dst d.l (step d.m n) ∧ y.reg = bank := by
  obtain ⟨u,h₁,hm⟩ := TrialClock.complete_to hn start
  rw [d.link] at hm
  have hl := hn.trans (step_le d.m n)
  obtain ⟨t,h₂,ht⟩ := TrialClock.complete_to hl hm
  refine ⟨⟨t,bank⟩,bounded_of_data (d.clean q _ _) (d.ne q _ _) ?_ regs guards last ?_ cr,ht,rfl⟩
  · simp only [actual,pair,List.map_append,strip_timer]
    exact trace_append.mpr ⟨_,h₁,h₂⟩
  · simp only [actual,pair,List.map_append,strip_timer]
    have c : ClockBound (step d.m n) x.timer (TrialClock.slot d.m q (n-4)) :=
      fun _ _ h => TrialClock.prefix_bound hn start h
    exact (c.mono (step_le _ _)).append (fun _ _ h => TrialClock.prefix_bound hl hm h) h₁

end Duo
end SLC.Physical
