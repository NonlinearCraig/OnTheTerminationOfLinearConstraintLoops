import Std

/-!
# Integer clocks and complements

The local dynamics in Sections 2 and 3 of *On the Termination of Linear
Constraint Loops*. Time is natural. Position, velocity, accelerations,
quotas and counters are integers. The guard is checked at both endpoints
of every finite word. No bound is placed on the slot capacity.
-/

namespace SLC.Clocks

structure Clock where
  x : Int
  v : Int
  deriving DecidableEq, Repr

def origin : Clock := ⟨0, 0⟩

def Clock.step (z : Clock) (a : Int) : Clock := ⟨z.x + 2 * z.v + a, z.v + a⟩

def Clock.Guard (z : Clock) : Prop := z.v ≤ z.x ∧ -z.v ≤ z.x

/-- The preparation position after m positive and j negative accelerations. -/
def H (m j : Nat) : Clock :=
  ⟨(m : Int)^2 + 2 * m * j - 2 * (j : Int)^2, (m : Int) - 2 * j⟩

/-- The trajectory under maximal acceleration starting at H(n,n). -/
def discharge (n t : Nat) : Clock :=
  ⟨((n : Int) - t)^2, (t : Int) - n⟩

private theorem square_ge (v : Int) : v ≤ v^2 := by
  have h : 0 ≤ v * (v - 1) := by
    by_cases h : 0 < v
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h' : v * (v - 1) = v^2 - v := by grind
  omega

theorem guard_of_square {z : Clock} (h : z.v^2 ≤ z.x) : z.Guard := by
  have h₁ := square_ge z.v
  have h₂ := square_ge (-z.v)
  have h₃ : (-z.v)^2 = z.v^2 := by grind
  unfold Clock.Guard
  omega

theorem preparation_gap (m j : Nat) :
    (H m j).x - (H m j).v^2 = 6 * (j : Int) * ((m : Int) - j) := by
  unfold H
  dsimp
  grind

theorem preparation_guard {m j : Nat} (hj : j ≤ m) : (H m j).Guard := by
  apply guard_of_square
  have h := preparation_gap m j
  have h' : 0 ≤ 6 * (j : Int) * ((m : Int) - j) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

theorem discharge_guard (n t : Nat) : (discharge n t).Guard := by
  apply guard_of_square
  simp only [discharge]
  grind

theorem prepare_up (m : Nat) : (H m 0).step 1 = H (m+1) 0 := by
  simp only [Clock.step, H, Clock.mk.injEq]
  grind

theorem prepare_down (m j : Nat) : (H m j).step (-2) = H m (j+1) := by
  simp only [Clock.step, H, Clock.mk.injEq]
  grind

theorem discharge_start (n : Nat) : H n n = discharge n 0 := by
  simp only [H, discharge, Clock.mk.injEq]
  grind

theorem discharge_step (n t : Nat) : (discharge n t).step 1 = discharge n (t+1) := by
  simp only [Clock.step, discharge, Clock.mk.injEq]
  grind

theorem discharge_end (n : Nat) : discharge n n = origin := by
  simp only [discharge, origin, Clock.mk.injEq]
  grind

/-! ## Forced length

Compare with maximal acceleration pointwise. Equality of positions at
time t forces equality of velocities and maximal acceleration on every
one of the first t edges. This avoids a separate weighted sum formula.
-/

theorem envelope {n : Nat} {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t))
    (amax : ∀ t, a t ≤ 1) (t : Nat) :
    (s t).x ≤ (discharge n t).x ∧ (s t).v ≤ (discharge n t).v ∧
    ((s t).x = (discharge n t).x →
      s t = discharge n t ∧ ∀ j, j < t → a j = 1) := by
  induction t with
  | zero => simp [h₀, discharge_start]
  | succ t ih =>
    obtain ⟨hx, hv, heq⟩ := ih
    have ha := amax t
    rw [step, ← discharge_step]
    simp only [Clock.step]
    refine ⟨by omega, by omega, ?_⟩
    intro h
    have ax : a t = 1 := by omega
    obtain ⟨hs, hbefore⟩ := heq (by omega)
    refine ⟨by rw [hs, ax], ?_⟩
    intro j hj
    by_cases hj' : j = t
    · exact hj' ▸ ax
    · exact hbefore j (by omega)

/-- The weighted deficit summed over 0 ≤ j < t for a fixed deadline n. -/
def deficit (a : Nat → Int) (n : Nat) : Nat → Int
  | 0 => 0
  | t+1 => deficit a n t + (2 * ((n : Int) - t) - 1) * (1 - a t)

theorem deficit_invariant {n : Nat} {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t)) (t : Nat) :
    (s t).x + 2 * ((n : Int) - t) * (s t).v + ((n : Int) - t)^2 =
      -deficit a n t := by
  induction t with
  | zero =>
    simp only [h₀, H, deficit]
    grind
  | succ t ih =>
    rw [step, deficit]
    simp only [Clock.step]
    grind

/-- The exact weighted formula in the proof of Lemma 3. -/
theorem deficit_identity {n : Nat} {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t)) :
    (s n).x = -deficit a n n := by
  simpa using deficit_invariant h₀ step n

theorem no_early_zero {n : Nat} {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t))
    (amax : ∀ t, a t ≤ 1) {t : Nat} (ht : t < n) : s t ≠ origin := by
  have h := (envelope h₀ step amax t).2.1
  intro hz
  simp only [hz, discharge, origin] at h
  omega

/-- A maximal-acceleration bound also applies with an arbitrary start. -/
theorem from_arbitrary_start {s : Nat → Clock} {a : Nat → Int}
    (step : ∀ t, s (t+1) = (s t).step (a t)) (amax : ∀ t, a t ≤ 1) (t : Nat) :
    (s t).x ≤ (s 0).x + 2 * (t : Int) * (s 0).v + (t : Int)^2 ∧
    (s t).v ≤ (s 0).v + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := amax t
    rw [step]
    simp only [Clock.step]
    have hx : (s 0).x + 2 * (t.succ : Int) * (s 0).v + (t.succ : Int)^2 =
        (s 0).x + 2 * (t : Int) * (s 0).v + (t : Int)^2 +
        2 * ((s 0).v + t) + 1 := by grind
    rw [hx]
    omega

/-- The obstruction eleven steps after the last state in Example 5.
This checks the obstruction, independently of the preceding finite path. -/
theorem spurious_return {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = ⟨1780, -86⟩) (step : ∀ t, s (t+1) = (s t).step (a t))
    (amax : ∀ t, a t ≤ 1) : ¬ (s 11).Guard := by
  have h := from_arbitrary_start step amax 11
  rw [h₀] at h
  change (s 11).x ≤ 9 ∧ (s 11).v ≤ -75 at h
  unfold Clock.Guard
  omega

/-- A missed acceleration on any earlier step contradicts nonnegative
position at time n, even after several further control changes. -/
theorem maximal_until_deadline {n : Nat} {s : Nat → Clock} {a : Nat → Int}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t))
    (amax : ∀ t, a t ≤ 1) (guard : 0 ≤ (s n).x) :
    s n = origin ∧ ∀ j, j < n → a j = 1 := by
  have he := envelope h₀ step amax n
  rw [discharge_end] at he
  exact he.2.2 (Int.le_antisymm he.1 guard)

/-- 'inside' marks steps in the current slot. Only the first step outside
that slot has prescribed acceleration. In particular no exit time is
assumed, and an infinite repetition is also excluded. -/
theorem forced_slot {n : Nat} {s : Nat → Clock} {a q : Nat → Int} {inside : Nat → Prop}
    (h₀ : s 0 = H n n) (step : ∀ t, s (t+1) = (s t).step (a t))
    (amax : ∀ t, a t ≤ 1) (guard : ∀ t, 0 ≤ (s t).x)
    (q₀ : q 0 = n) (nonneg : ∀ t, 0 ≤ q t)
    (drain : ∀ t, inside t → q (t+1) = q t - 1)
    (exit : ∀ t, (∀ j, j < t → inside j) → ¬inside t → a t = 0) :
    (∀ t, t < n → inside t) ∧ ¬inside n ∧ q n = 0 ∧ s n = origin := by
  obtain ⟨hs, ha⟩ := maximal_until_deadline h₀ step amax (guard n)
  have active : ∀ t, t < n → inside t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      apply Classical.byContradiction
      intro hout
      have hz := exit t (fun j hj => ih j hj (by omega)) hout
      have h := ha t ht
      omega
  have budget : ∀ t, t ≤ n → q t = (n : Int) - t := by
    intro t
    induction t with
    | zero => simp [q₀]
    | succ t ih =>
      intro ht
      rw [drain t (active t (by omega)), ih (by omega)]
      omega
  have hq : q n = 0 := by rw [budget n (by omega)]; omega
  refine ⟨active, ?_, hq, hs⟩
  intro h
  have hlast := drain n h
  have hnext := nonneg (n+1)
  omega

/-! ## Finite schedules -/

/-- A word of accelerations with the guard at every visited state. -/
inductive Run : Clock → List Int → Clock → Prop
  | nil {z : Clock} : z.Guard → Run z [] z
  | cons {z t : Clock} {a : Int} {as : List Int} :
      z.Guard → Run (z.step a) as t → Run z (a :: as) t

theorem Run.append {x y z : Clock} {as bs : List Int}
    (h : Run x as y) (h' : Run y bs z) : Run x (as ++ bs) z := by
  induction h with
  | nil => exact h'
  | cons g _ ih => exact .cons g (ih h')

theorem Run.unique {x y z : Clock} {as : List Int}
    (h : Run x as y) (h' : Run x as z) : y = z := by
  induction h with
  | nil => cases h'; rfl
  | cons _ _ ih => cases h' with | cons _ h' => exact ih h'

open List (replicate)

theorem origin_guard : origin.Guard := by unfold Clock.Guard origin; decide

theorem from_rest (k : Nat) : Run origin (replicate k 0) origin := by
  induction k with
  | zero => exact .nil origin_guard
  | succ k ih =>
    rw [List.replicate_succ]
    exact .cons origin_guard ih

theorem positive_block (m k : Nat) : Run (H m 0) (replicate k 1) (H (m+k) 0) := by
  induction k generalizing m with
  | zero => exact .nil (preparation_guard (by omega))
  | succ k ih =>
    rw [List.replicate_succ]
    apply Run.cons (preparation_guard (by omega))
    rw [prepare_up, show m + k.succ = m + 1 + k by omega]
    exact ih (m+1)

theorem negative_block {m j k : Nat} (h : j+k ≤ m) :
    Run (H m j) (replicate k (-2)) (H m (j+k)) := by
  induction k generalizing j with
  | zero => exact .nil (preparation_guard h)
  | succ k ih =>
    rw [List.replicate_succ]
    apply Run.cons (preparation_guard (by omega))
    rw [prepare_down, show j + k.succ = j + 1 + k by omega]
    exact ih (by omega)

theorem discharge_block (n t k : Nat) :
    Run (discharge n t) (replicate k 1) (discharge n (t+k)) := by
  induction k generalizing t with
  | zero => exact .nil (discharge_guard _ _)
  | succ k ih =>
    rw [List.replicate_succ]
    apply Run.cons (discharge_guard _ _)
    rw [discharge_step, show t + k.succ = t + 1 + k by omega]
    exact ih (t+1)

theorem full_discharge (n : Nat) : Run (H n n) (replicate n 1) origin := by
  have h := discharge_block n 0 n
  rw [Nat.zero_add, discharge_end, ← discharge_start] at h
  exact h

/-- Four roles in physical order. The same tuple is used for states and
for four equal-length words of accelerations. -/
structure Four (α : Type) where
  A : α
  B : α
  C : α
  D : α
  deriving DecidableEq, Repr

def Four.rotate {α : Type} (s : Four α) : Four α := ⟨s.B, s.C, s.D, s.A⟩

/-- Endpoint in the current order of physical clocks, given the desired
entry in the next order of roles. -/
def Four.beforeRotation {α : Type} (s : Four α) : Four α := ⟨s.D, s.A, s.B, s.C⟩

theorem rotate_back {α : Type} (s : Four α) : s.beforeRotation.rotate = s := rfl

def FourRun (s : Four Clock) (w : Four (List Int)) (n : Nat) (t : Four Clock) : Prop :=
  (w.A.length = n ∧ w.B.length = n ∧ w.C.length = n ∧ w.D.length = n) ∧
  Run s.A w.A t.A ∧ Run s.B w.B t.B ∧ Run s.C w.C t.C ∧ Run s.D w.D t.D

theorem FourRun.unique {s t u : Four Clock} {w : Four (List Int)} {n : Nat}
    (h : FourRun s w n t) (h' : FourRun s w n u) : t = u := by
  obtain ⟨_, hA, hB, hC, hD⟩ := h
  obtain ⟨_, hA', hB', hC', hD'⟩ := h'
  cases t
  cases u
  simp only [Four.mk.injEq]
  exact ⟨hA.unique hA', hB.unique hB', hC.unique hC', hD.unique hD'⟩

def rest : Four Clock := ⟨origin, origin, origin, origin⟩

def entry (n d₁ d₂ : Nat) : Four Clock :=
  ⟨H n n, H (n+d₁) d₁, H (d₁+2*d₂) 0, origin⟩

def startWords : Four (List Int) :=
  ⟨replicate 4 1 ++ replicate 4 (-2),
   replicate 2 0 ++ replicate 5 1 ++ [-2],
   replicate 5 0 ++ replicate 3 1,
   replicate 8 0⟩

theorem initialization : FourRun rest startWords 8 (entry 4 1 1) := by
  refine ⟨by decide, ?_, ?_, ?_, from_rest 8⟩
  · exact (positive_block 0 4).append (negative_block (j := 0) (k := 4) (by decide))
  · exact ((from_rest 2).append (positive_block 0 5)).append
      (negative_block (j := 0) (k := 1) (by decide))
  · exact (from_rest 5).append (positive_block 0 3)

def schedule (n d₂ d₃ : Nat) : Four (List Int) :=
  ⟨replicate n 1, replicate n (-2),
   replicate (n-d₂) 1 ++ replicate d₂ (-2),
   replicate (n-(d₂+2*d₃)) 0 ++ replicate (d₂+2*d₃) 1⟩

theorem prepare_B (n d₁ : Nat) :
    Run (H (n+d₁) d₁) (replicate n (-2)) (H (n+d₁) (n+d₁)) := by
  have h := negative_block (m := n+d₁) (j := d₁) (k := n) (by omega)
  rw [Nat.add_comm d₁ n] at h
  exact h

theorem prepare_C (n d₁ d₂ : Nat) (h : d₂ ≤ n) :
    Run (H (d₁+2*d₂) 0) (replicate (n-d₂) 1 ++ replicate d₂ (-2))
      (H (n+d₁+d₂) d₂) := by
  have p := positive_block (d₁+2*d₂) (n-d₂)
  rw [show d₁+2*d₂+(n-d₂) = n+d₁+d₂ by omega] at p
  have q := negative_block (m := n+d₁+d₂) (j := 0) (k := d₂) (by omega)
  rw [Nat.zero_add] at q
  exact p.append q

theorem prepare_D (n k : Nat) :
    Run origin (replicate (n-k) 0 ++ replicate k 1) (H k 0) := by
  have p := positive_block 0 k
  rw [Nat.zero_add] at p
  exact (from_rest (n-k)).append p

/-- The bridge schedule also covers growing and constant slots. The first
acceleration of role D is zero, as required immediately after role A. -/
theorem bridge {n d₂ d₃ : Nat} (d₁ : Nat)
    (hn : 4 ≤ n) (h₂ : d₂ ≤ 1) (h₃ : d₃ ≤ 1) :
    FourRun (entry n d₁ d₂) (schedule n d₂ d₃) n
      (entry (n+d₁) d₂ d₃).beforeRotation ∧
    (schedule n d₂ d₃).D.head? = some 0 := by
  refine ⟨⟨?_, full_discharge n, prepare_B n d₁,
    prepare_C n d₁ d₂ (by omega), prepare_D n (d₂+2*d₃)⟩, ?_⟩
  · simp only [schedule, List.length_replicate, List.length_append]
    exact ⟨trivial, trivial, by omega, by omega⟩
  · have h : n - (d₂+2*d₃) = n - (d₂+2*d₃) - 1 + 1 := by omega
    simp only [schedule]
    rw [h, List.replicate_succ]
    rfl

theorem growing {n : Nat} (hn : 4 ≤ n) :
    FourRun (entry n 1 1) (schedule n 1 1) n (entry (n+1) 1 1).beforeRotation :=
  (bridge 1 hn (by decide) (by decide)).1

theorem constant {n : Nat} (hn : 4 ≤ n) :
    FourRun (entry n 0 0) (schedule n 0 0) n (entry n 0 0).beforeRotation :=
  (bridge 0 hn (by decide) (by decide)).1

/-- Initial ordinary steps can be emitted independently of the capacity.
The final three steps only depend on the two upcoming increments. -/
def ordinaryThen (k : Nat) (tail : Four (List Int)) : Four (List Int) :=
  ⟨replicate k 1 ++ tail.A, replicate k (-2) ++ tail.B,
   replicate k 1 ++ tail.C, replicate k 0 ++ tail.D⟩

theorem control_schedule {n d₂ d₃ : Nat} (hn : 4 ≤ n) (h₂ : d₂ ≤ 1) (h₃ : d₃ ≤ 1) :
    1 ≤ n-3 ∧ schedule n d₂ d₃ = ordinaryThen (n-3) (schedule 3 d₂ d₃) := by
  refine ⟨by omega, ?_⟩
  simp only [schedule, ordinaryThen, Four.mk.injEq, ← List.append_assoc,
    List.replicate_append_replicate]
  rw [show n-3+3 = n by omega, show n-3+(3-d₂) = n-d₂ by omega,
      show n-3+(3-(d₂+2*d₃)) = n-(d₂+2*d₃) by omega]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- One trajectory follows the prescribed accelerations for a finite word. -/
def Follows (traj : Nat → Clock) (word : List Int) : Prop :=
  ∀ j a, word[j]? = some a → traj (j+1) = (traj j).step a

theorem Run.endpoint {w : List Int} {s t : Clock} (h : Run s w t)
    {traj : Nat → Clock} (start : traj 0 = s) (steps : Follows traj w) :
    traj w.length = t := by
  induction h generalizing traj with
  | nil => exact start
  | @cons z t a as _ _ ih =>
    have next : traj 1 = z.step a := by rw [steps 0 a rfl, start]
    exact ih (traj := fun j => traj (j+1)) next
      (fun j b hb => steps (j+1) b (by simpa using hb))

/-- Soundness for the actual physical traces. The schedule is imposed only
on completed slots, at their actual exit time k. The quota and the guard
first force k = n, and then the four roles rotate. -/
theorem forced_rotation {n d₁ d₂ d₃ : Nat}
    (hn : 4 ≤ n) (h₂ : d₂ ≤ 1) (h₃ : d₃ ≤ 1)
    (s : Nat → Four Clock) (a q : Nat → Int) (inside : Nat → Prop)
    (start : s 0 = entry n d₁ d₂)
    (step : ∀ t, (s (t+1)).A = (s t).A.step (a t))
    (amax : ∀ t, a t ≤ 1) (guard : ∀ t, 0 ≤ (s t).A.x)
    (q₀ : q 0 = n) (nonneg : ∀ t, 0 ≤ q t)
    (drain : ∀ t, inside t → q (t+1) = q t - 1)
    (exit : ∀ t, (∀ j, j < t → inside j) → ¬inside t → a t = 0)
    (words : ∀ k, (∀ j, j < k → inside j) → ¬inside k →
      Follows (fun j => (s j).B) (schedule k d₂ d₃).B ∧
      Follows (fun j => (s j).C) (schedule k d₂ d₃).C ∧
      Follows (fun j => (s j).D) (schedule k d₂ d₃).D) :
    (∀ t, t < n → inside t) ∧ ¬inside n ∧ q n = 0 ∧
    (s n).rotate = entry (n+d₁) d₂ d₃ := by
  obtain ⟨before, out, drained, hA⟩ := forced_slot (s := fun j => (s j).A)
    (congrArg Four.A start) step amax guard q₀ nonneg drain exit
  obtain ⟨wb, wc, wd⟩ := words n before out
  obtain ⟨⟨⟨_, lb, lc, ld⟩, _, rb, rc, rd⟩, _⟩ := bridge d₁ hn h₂ h₃
  have hB := rb.endpoint (congrArg Four.B start) wb
  have hC := rc.endpoint (congrArg Four.C start) wc
  have hD := rd.endpoint (congrArg Four.D start) wd
  rw [lb] at hB
  rw [lc] at hC
  rw [ld] at hD
  refine ⟨before, out, drained, ?_⟩
  simp only [Four.rotate, entry, Four.mk.injEq]
  exact ⟨hB, hC, hD, hA⟩

/-! ## Masked finishing slots

A single d covers the growth of Section 2 (d = 1) and constant capacity
in Section 3 (d = 0). The three words retain ABC, then AB, then A.
After rotating, every omitted role is at rest.
-/

def finishABC (n d : Nat) : Four (List Int) :=
  { schedule n d d with D := replicate n 0 }

def finishAB (n : Nat) : Four (List Int) :=
  ⟨replicate n 1, replicate n (-2), replicate n 0, replicate n 0⟩

def finishA (n : Nat) : Four (List Int) :=
  ⟨replicate n 1, replicate n 0, replicate n 0, replicate n 0⟩

def twoLeft (n d : Nat) : Four Clock := ⟨H n n, H (n+d) d, origin, origin⟩

def oneLeft (n : Nat) : Four Clock := ⟨H n n, origin, origin, origin⟩

theorem finish {n d : Nat} (hn : 4 ≤ n) (hd : d ≤ 1) :
    FourRun (entry n d d) (finishABC n d) n (twoLeft (n+d) d).beforeRotation ∧
    FourRun (twoLeft (n+d) d) (finishAB (n+d)) (n+d) (oneLeft (n+d+d)).beforeRotation ∧
    FourRun (oneLeft (n+d+d)) (finishA (n+d+d)) (n+d+d) rest := by
  refine ⟨⟨?_, full_discharge n, prepare_B n d, prepare_C n d d (by omega), from_rest n⟩,
    ⟨?_, full_discharge _, prepare_B _ _, from_rest _, from_rest _⟩,
    ⟨?_, full_discharge _, from_rest _, from_rest _, from_rest _⟩⟩
  · simp [finishABC, schedule]
    omega
  · simp [finishAB]
  · simp [finishA]

/-! ## Quotas and counter pairs -/

/-- All partial balances are nonnegative, including both endpoints. -/
def Balance : Int → List Int → Int → Prop
  | q, [], t => 0 ≤ q ∧ t = q
  | q, a :: as, t => 0 ≤ q ∧ Balance (q+a) as t

theorem Balance.start {q t : Int} {as : List Int} (h : Balance q as t) : 0 ≤ q := by
  cases as <;> exact h.1

theorem balance_append (q t : Int) (as bs : List Int) :
    Balance q (as ++ bs) t ↔ ∃ m, Balance q as m ∧ Balance m bs t := by
  induction as generalizing q with
  | nil =>
    constructor
    · intro h
      exact ⟨q, ⟨h.start, rfl⟩, h⟩
    · rintro ⟨m, ⟨_, rfl⟩, h⟩
      exact h
  | cons a as ih =>
    simp only [List.cons_append, Balance, ih]
    constructor
    · rintro ⟨g, m, h, h'⟩
      exact ⟨m, ⟨g, h⟩, h'⟩
    · rintro ⟨m, ⟨g, h⟩, h'⟩
      exact ⟨g, m, h, h'⟩

theorem balance_block (q t a : Int) (k : Nat) :
    Balance q (replicate k a) t ↔ 0 ≤ q ∧ 0 ≤ t ∧ t = q + (k : Int) * a := by
  induction k generalizing q with
  | zero =>
    simp only [List.replicate_zero, Balance, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    omega
  | succ k ih =>
    rw [List.replicate_succ, Balance, ih]
    have eq : q + ((k.succ : Nat) : Int) * a = q + a + (k : Int) * a := by grind
    rw [eq]
    by_cases h : 0 ≤ a
    · omega
    · have h' : (k : Int) * a ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega

/-- Add one on each edge and a bonus d on the last edge. -/
def replenish (n d : Nat) : List Int := replicate (n-1) 1 ++ [1 + (d : Int)]

theorem replenish_spec {n : Nat} (hn : 1 ≤ n) (d : Nat) (q t : Int) :
    (replenish n d).length = n ∧
    (Balance q (replenish n d) t ↔ 0 ≤ q ∧ t = q + n + d) := by
  constructor
  · simp [replenish]
    omega
  · rw [replenish, balance_append]
    simp only [balance_block, Balance, Int.mul_one]
    constructor
    · rintro ⟨m, hm, h⟩
      omega
    · intro h
      exact ⟨q + (n : Int) - 1, by omega⟩

theorem quota_transfer {n : Nat} (hn : 1 ≤ n) (d : Nat) :
    Balance n (replicate n (-1)) 0 ∧ Balance 0 (replenish n d) (n+d : Nat) := by
  rw [balance_block, (replenish_spec hn _ _ _).2]
  simp
  omega

/-- Test the counter by draining its complement. Includes full restoration,
the omitted first bonus and the extra payment on the final edge. -/
theorem zero_test {n : Nat} (hn : 1 ≤ n) (d₁ d₂ : Nat) {c r : Int}
    (hc : 0 ≤ c) (sum : c+r = n) (t : Int) :
    Balance r (replicate n (-1) ++ replenish (n+d₁) d₂) t ↔
      c = 0 ∧ t = (n+d₁+d₂ : Nat) := by
  rw [balance_append]
  have h := show 1 ≤ n+d₁ by omega
  simp only [balance_block, (replenish_spec h d₂ _ _).2, Int.mul_neg, Int.mul_one]
  constructor
  · rintro ⟨m, hm, hs⟩
    omega
  · intro hz
    exact ⟨0, by omega⟩

/-- A change only on the first edge, plus a possible last-edge bonus. -/
def change (n : Nat) (a : Int) (d : Nat) : List Int :=
  a :: (replicate (n-2) 0 ++ [(d : Int)])

theorem change_spec {n : Nat} (hn : 2 ≤ n) (a : Int) (d : Nat) (q t : Int) :
    (change n a d).length = n ∧
    (Balance q (change n a d) t ↔ 0 ≤ q ∧ 0 ≤ q+a ∧ t = q+a+d) := by
  constructor
  · simp [change]
    omega
  · rw [change, Balance, balance_append]
    simp only [balance_block, Balance, Int.mul_zero, Int.add_zero]
    constructor
    · rintro ⟨hq, m, hm, hs⟩
      omega
    · intro h
      exact ⟨h.1, q+a, by omega⟩

theorem pair_spec {n : Nat} (hn : 2 ≤ n) (a : Int) (d₁ d₂ : Nat) (q t : Int) :
    Balance q (change n a d₁ ++ change (n+d₁) 0 d₂) t ↔
      0 ≤ q ∧ 0 ≤ q+a ∧ t = q+a+d₁+d₂ := by
  rw [balance_append]
  have h := show 2 ≤ n+d₁ by omega
  simp only [(change_spec hn a d₁ _ _).2, (change_spec h 0 d₂ _ _).2]
  constructor
  · rintro ⟨m, hm, hs⟩
    omega
  · intro hq
    exact ⟨q+a+d₁, by omega⟩

/-- The non-test case. For a = 1 feasibility requires room in the
complement. For a = -1 feasibility requires a positive counter. -/
theorem ordinary_pair {n : Nat} (hn : 2 ≤ n) (a : Int) (d₁ d₂ : Nat) {c r : Int}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (sum : c+r = n) (c' r' : Int) :
    (Balance c (change n a 0 ++ change (n+d₁) 0 0) c' ∧
     Balance r (change n (-a) d₁ ++ change (n+d₁) 0 d₂) r') ↔
    0 ≤ c+a ∧ c+a ≤ n ∧ c' = c+a ∧ c'+r' = (n+d₁+d₂ : Nat) := by
  have h := show 2 ≤ n+d₁ by omega
  rw [balance_append, pair_spec hn]
  simp only [(change_spec hn a 0 _ _).2, (change_spec h 0 0 _ _).2]
  constructor
  · rintro ⟨⟨m, hm, ht⟩, hr'⟩
    omega
  · intro he
    exact ⟨⟨c+a, by omega⟩, by omega⟩

theorem increment_room {j : Nat} {c : Int} (hc : c ≤ j) : c+1 ≤ (4+2*j : Nat) := by
  omega

end SLC.Clocks
