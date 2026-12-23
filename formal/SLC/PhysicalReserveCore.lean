import SLC.PhysicalTrace
import SLC.Reserves

/-!
# From physical trials to the reserve schedule

All data for the schedule, in particular the weights before each
nonwaiting edge, are read directly from the prescribed physical words.
The schedule does not depend on the initial reserves.
-/

namespace SLC.PhysicalReserve

open SLC.Physical SLC.Reserves SLC.Blocks
open SLC.Budgets (Mark)
open List (replicate)

variable {R : Type} {a : R} {p e r i j n : ℕ} {w : List (Letter R)}

def ticks (n : ℕ) : List ℤ :=
  replicate (8 + growing n) 0 ++ Pulses.pair (Pulses.duration n) ++ replicate (3*n) 0

def full (k : ℕ) (w : List (Letter R)) :=
  replicate k (wait R .P 0) ++ w ++ replicate k (wait R .Q 0) ++ [wait R .Q (-1)]

def core (w : List (Letter R)) (k : ℕ) : Core R :=
  (w.take k).foldl Core.next Core.zero

theorem fold_core {x y : Core R} {B : ℤ}
    (h : Trace (Core.Step a p B) x w y) : w.foldl Core.next x = y := by
  induction w generalizing x with
  | nil => exact h
  | cons o w ih =>
    obtain ⟨u,⟨_,_,_,_,rfl⟩,rest⟩ := h
    exact ih rest

theorem core_prefix {B : ℤ} {y : Core R} (h : Trace (Core.Step a p B) Core.zero w y)
    (k : ℕ) : Trace (Core.Step a p B) Core.zero (w.take k) (core w k) := by
  obtain ⟨u,g,_⟩ := trace_take h k
  rw [core,fold_core g]
  exact g

theorem core_step {B : ℤ} {y : Core R} (h : Trace (Core.Step a p B) Core.zero w y)
    (hj : j < w.length) :
    Core.Step a p B (core w j) w[j] (core w (j+1)) := by
  obtain ⟨u,g,tail⟩ := trace_take h j
  rw [List.drop_eq_getElem_cons hj] at tail
  obtain ⟨v,step,_⟩ := tail
  rw [core,core,List.take_succ_eq_append_getElem hj,List.foldl_append,fold_core g]
  rw [List.foldl_cons,List.foldl_nil,← step.2.2.2.2]
  exact step

theorem wait_step (a : R) (p e : ℕ) (m : Mark) (t : ℤ) :
    Core.Step a p e Core.zero (wait R m t) Core.zero := by
  have g : (Core.zero (R := R)).Guard := ⟨Numeric.guard_zero,fun _ => ⟨le_rfl,le_rfl⟩⟩
  refine ⟨g,g,?_,?_,rfl⟩ <;> simp [Core.Check,Core.zero,wait]

theorem wait_steps (a : R) (p e : ℕ) (m : Mark) (k : ℕ) :
    Trace (Core.Step a p e) Core.zero (replicate k (wait R m 0)) Core.zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨_,wait_step a p e m 0,ih⟩

theorem ticks_length (n : ℕ) : (ticks n).length + 1 = nonwaiting n := by
  simp [ticks,Pulses.pair,nonwaiting]
  omega

variable [Fintype R]

/-- One warmup, all slots, and no waits or return edge. -/
structure Single (a : R) (p e r n : ℕ) (w : List (Letter R)) : Prop where
  run : Trace (Core.Step a p (e : ℤ)) Core.zero w Core.zero
  time : w.map Letter.tick = ticks n
  marks : w.map Letter.mark = .P :: replicate (w.length-1) .other
  bound : ∀ k, k < w.length → ∀ y,
    Trace (Core.Step a p (e : ℤ)) Core.zero (w.take k) y →
    y.weight ≤ (((9+r)*n^2 : ℕ) : ℤ)

theorem Single.length (h : Single a p e r n w) : w.length + 1 = nonwaiting n := by
  rw [← ticks_length,← h.time,List.length_map]

theorem Single.full_run (h : Single a p e r n w) (k : ℕ) :
    Trace (Core.Step a p (e : ℤ)) Core.zero (full k w) Core.zero := by
  have r₁ := (trace_append).mpr ⟨_,wait_steps a p e .P k,h.run⟩
  have r₂ := (trace_append).mpr ⟨_,r₁,wait_steps a p e .Q k⟩
  exact trace_append.mpr ⟨_,r₂,_,wait_step a p e .Q (-1),rfl⟩

theorem Single.mark (h : Single a p e r n w) (hj : j < w.length) :
    w[j].mark = if j = 0 then .P else .other := by
  have ht : j < (w.map Letter.mark).length := by simpa using hj
  rw [← List.getElem_map Letter.mark (h := ht)]
  simp only [h.marks]
  cases j with
  | zero => rfl
  | succ j => rw [List.getElem_cons_succ,List.getElem_replicate]; simp

def schedule (p e r : ℕ) (s : ℕ → ℕ) (w : ℕ → List (Letter R)) : Schedule :=
  ⟨p,e,r,s,fun i j => (core (w i) j).weight.toNat⟩

def initialFunds (A : Schedule) (b : Bool) (i : ℕ) :=
  budgetReserve A.K + previous (fun t => A.budget b t (A.len t)) i

def initialZ (A : Schedule) (i : ℕ) :=
  positionReserve A.K + previous (fun t => A.position t (A.len t)) i

def base (R : Type) (A : Schedule) (i : ℕ) : State R :=
  ⟨Core.zero,A.e,initialFunds A true (i+1),initialFunds A false (i+1),
    ⟨initialZ A (i+1),-(i : ℤ)⟩⟩

theorem zero_weight : (Core.zero (R := R)).weight = 0 := by
  simp [Core.zero,Core.weight,Machine.empty,Clocks.rest,Clocks.origin]

private theorem source_nonneg {x : Core R} (g : x.Guard) : 0 ≤ x.weight := by
  have hs := Finset.sum_nonneg (s := Finset.univ) fun j _ => add_nonneg (g.2 j).1 (g.2 j).2
  simp only [Core.Guard,Numeric.Guard,Clocks.Clock.Guard] at g
  unfold Core.weight
  omega

theorem Single.measured (h : Single a p e r n w) (hj : j < w.length) :
    ((core w j).weight.toNat : ℤ) = (core w j).weight :=
  Int.toNat_of_nonneg (source_nonneg (core_step h.run hj).1)

theorem Single.at_end (h : Single a p e r n w) :
    core w w.length = Core.zero := by
  rw [core,List.take_length,fold_core h.run]

theorem Single.cost (h : Single a p e r n w) (hj : j < nonwaiting n) :
    (core w j).weight.toNat ≤ (9+r)*n^2 := by
  have := h.length
  by_cases hl : j < w.length
  · have b := h.bound _ hl _ (core_prefix h.run _)
    omega
  · rw [show j = w.length by omega,h.at_end,zero_weight]
    simp

theorem valid {s : ℕ → ℕ} {w : ℕ → List (Letter R)}
    (hs : ∀ i, 1 ≤ i → s i ≤ 2*e+p+i)
    (hw : ∀ i, 1 ≤ i → Single a p e r (Pulses.capacity p e i (s i) r) (w i)) :
    (schedule p e r s w).Valid :=
  ⟨hs,fun i hi _ hj => (hw i hi).cost hj⟩


omit [Fintype R] in
theorem full_length (k : ℕ) (w : List (Letter R)) :
    (full k w).length = 2*k + w.length + 1 := by
  simp [full]
  omega

theorem Single.pulses (h : Single a p e r n w) (k : ℕ) :
    (full k w).map Letter.tick =
      Pulses.word (k + 8 + growing n) (Pulses.duration n) (3*n + k) := by
  rw [full]
  simp only [List.map_append,List.map_replicate,h.time,List.map_cons,List.map_nil]
  simp only [wait,ticks,Pulses.word,← List.append_assoc]
  rw [List.replicate_append_replicate,Nat.add_assoc k 8 (growing n)]
  rw [← List.replicate_append_replicate (a := (0:ℤ)) (n := 3*n) (m := k)]
  simp only [List.append_assoc]

omit [Fintype R] in
private theorem fold_wait (m : Mark) (n : ℕ) :
    (replicate n (wait R m 0)).foldl Core.next Core.zero = Core.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih

variable {k : ℕ}

omit [Fintype R] in
theorem before (idx : j < (full k w).length) (hj : j < k) :
    core (full k w) j = Core.zero ∧ (full k w)[j].mark = .P := by
  have h1 : j < (replicate k (wait R .P 0)).length := by simpa
  have h2 : j < (replicate k (wait R .P 0) ++ w).length := by simp; omega
  have h3 : j < (replicate k (wait R .P 0) ++ w ++ replicate k (wait R .Q 0)).length := by
    simp; omega
  constructor
  · rw [core,full,List.take_append_of_le_length h3.le,
      List.take_append_of_le_length h2.le,List.take_append_of_le_length h1.le,
      List.take_replicate,fold_wait]
  · unfold full at idx ⊢
    rw [List.getElem_append_left h3,List.getElem_append_left h2,
      List.getElem_append_left h1,List.getElem_replicate]
    rfl

omit [Fintype R] in
theorem middle (idx : j < (full k w).length) (hj : k ≤ j) (he : j < k + w.length) :
    core (full k w) j = core w (j-k) ∧ (full k w)[j] = w[j-k]'(by omega) := by
  have h1 : (replicate k (wait R .P 0)).length ≤ j := by simpa
  have h2 : j < (replicate k (wait R .P 0) ++ w).length := by simpa
  have h3 : j < (replicate k (wait R .P 0) ++ w ++ replicate k (wait R .Q 0)).length := by
    simp; omega
  constructor
  · rw [core,full,List.take_append_of_le_length h3.le,
      List.take_append_of_le_length h2.le,List.take_append,List.take_of_length_le h1,
      List.foldl_append,fold_wait,List.length_replicate]
    rfl
  · unfold full at idx ⊢
    rw [List.getElem_append_left h3,List.getElem_append_left h2,
      List.getElem_append_right h1]
    simp

theorem Single.after (h : Single a p e r n w)
    (idx : j < (full k w).length) (hj : k + w.length ≤ j) :
    core (full k w) j = Core.zero ∧ (full k w)[j].mark = .Q := by
  have h2 : (replicate k (wait R .P 0) ++ w).length ≤ j := by simpa
  let body := replicate k (wait R .P 0) ++ w ++ replicate k (wait R .Q 0)
  have h3 : j ≤ body.length := by
    rw [full_length] at idx
    simp [body]; omega
  constructor
  · rw [core,full,List.take_append_of_le_length h3,List.take_append,
      List.take_of_length_le h2,List.take_replicate,List.foldl_append,List.foldl_append,
      fold_wait,fold_core h.run,fold_wait]
  · by_cases hl : j < body.length
    · unfold full at idx ⊢
      rw [List.getElem_append_left hl,List.getElem_append_right h2,
        List.getElem_replicate]
      rfl
    · have eq : j = body.length := by omega
      subst j
      change (body ++ [wait R .Q (-1)])[body.length].mark = _
      rw [List.getElem_append_right le_rfl]
      simp [wait]

end SLC.PhysicalReserve
