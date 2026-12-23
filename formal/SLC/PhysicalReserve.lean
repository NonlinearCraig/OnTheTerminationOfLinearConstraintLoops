import SLC.PhysicalReserveBudget

/-!
# Realizing a round at every physical edge

Each guarded transition is proved from the actual core trace and the
two prefix inequalities supplied by `RoundGraph.Plan.realize`.
Reservations and pulse velocity agree at consecutive round boundaries.
-/

namespace SLC.PhysicalReserve

open SLC.Physical SLC.Reserves SLC.Blocks

variable {R : Type} {i j : ℕ} {A : Schedule}

def progress (A : Schedule) (i j : ℕ) : Pulses.State :=
  Pulses.run ⟨0,1-(i : ℤ)⟩ ((A.pulse i).take j)

def current (A : Schedule) (i j : ℕ) (x : Core R) : State R :=
  ⟨x,A.e,initialFunds A true i + A.budget true i j,
    initialFunds A false i + A.budget false i j,
    ⟨initialZ A i + (progress A i j).Z,(progress A i j).b⟩⟩

theorem budget_zero (A : Schedule) (b : Bool) (i : ℕ) : A.budget b i 0 = 0 := by
  have pos : 0 < A.len i := by rw [A.len_eq]; unfold nonwaiting; omega
  cases b <;>
    simp [Schedule.budget,Schedule.pDone,Schedule.qDone,Schedule.charge,
      Schedule.active,Schedule.bonus,pos.ne']

theorem current_initial (R : Type) (A : Schedule) (hi : 1 ≤ i) :
    current A i 0 Core.zero = base R A (i-1) := by
  simp only [current,base,progress,Pulses.run,List.take_zero,List.foldl_nil,
    budget_zero,Nat.sub_add_cancel hi,add_zero]
  rw [show 1 - (i : ℤ) = -((i-1 : ℕ) : ℤ) by omega]

theorem budget_follow (A : Schedule) (b : Bool) (hi : 1 ≤ i) :
    initialFunds A b i + A.budget b i (A.len i) = initialFunds A b (i+1) := by
  rw [initialFunds,initialFunds,previous_succ _ hi,add_assoc]

theorem position_follow (A : Schedule) (hi : 1 ≤ i) :
    initialZ A i + (progress A i (A.len i)).Z = initialZ A (i+1) := by
  rw [initialZ,initialZ,previous_succ _ hi,add_assoc]
  rfl

theorem speed_follow (A : Schedule) (i : ℕ) :
    (progress A i (A.len i)).b = -(i : ℤ) := by
  rw [progress,Schedule.len,List.take_length,Schedule.pulse]
  rw [(Pulses.round_area _ _ _ _).1]
  simp

theorem current_final (R : Type) (A : Schedule) (hi : 1 ≤ i) :
    current A i (A.len i) Core.zero = base R A i := by
  rw [current,budget_follow _ _ hi,budget_follow _ _ hi,position_follow _ hi,
    speed_follow]
  rfl

theorem progress_next {w : List (Letter R)} (time : w.map Letter.tick = A.pulse i)
    (hj : j < w.length) :
    progress A i (j+1) = (progress A i j).step w[j].tick := by
  simp only [progress,← time,← List.map_take,List.take_succ_eq_append_getElem hj,
    List.map_append,Pulses.run_append]
  rfl

theorem of_index {X O : Type} {D : X → O → X → Prop} (f : ℕ → X) (w : List O)
    (h : ∀ j, (hj : j < w.length) → D (f j) w[j] (f (j+1))) :
    Trace D (f 0) w (f w.length) := by
  induction w generalizing f with
  | nil => rfl
  | cons o w ih =>
    refine ⟨f 1,h 0 (by simp),?_⟩
    exact ih (fun j => f (j+1)) (fun j hj => h (j+1) (by simpa using hj))

variable [Fintype R] {a : R} {w : List (Letter R)}

theorem scheduled_step (h : Single a A.p A.e A.r (A.n i) w)
    (hw : ∀ k, A.W i k = (core w k).weight.toNat)
    (hu : ∀ side j, j ≤ A.len i → 0 ≤ initialFunds A side i + A.budget side i j)
    (hz : ∀ j, j ≤ A.len i → 0 ≤ initialZ A i + A.position i j)
    (hj : j < (full (A.waits i) w).length) :
    let u := full (A.waits i) w
    State.Step a A.p (current A i j (core u j)) u[j]
      (current A i (j+1) (core u (j+1))) := by
  have len := scheduled_length (A := A) (i := i) h
  obtain ⟨g,g',⟨b,check⟩,b',upd⟩ := core_step (h.full_run _) hj
  have lt : j < A.len i := by omega
  refine ⟨⟨g,b,hu _ _ lt.le,hu _ _ lt.le,hz _ lt.le⟩,
    ⟨g',b',hu _ _ lt,hu _ _ lt,hz _ lt⟩,check,?_⟩
  obtain ⟨u,v⟩ := budget_step h hw hj
  have time : (full (A.waits i) w).map Letter.tick = A.pulse i := by
    rw [h.pulses,Schedule.pulse,Schedule.pre,Schedule.post]
  rw [current,current,State.next,upd,u,v,progress_next time hj]
  simp only [Pulses.State.step,add_assoc]

theorem scheduled (hi : 1 ≤ i) (h : Single a A.p A.e A.r (A.n i) w)
    (hw : ∀ k, A.W i k = (core w k).weight.toNat)
    (hu : ∀ side j, j ≤ A.len i → 0 ≤ initialFunds A side i + A.budget side i j)
    (hz : ∀ j, j ≤ A.len i → 0 ≤ initialZ A i + A.position i j) :
    Trace (State.Step a A.p) (base R A (i-1)) (full (A.waits i) w) (base R A i) := by
  let u := full (A.waits i) w
  have run := of_index (D := State.Step a A.p)
    (fun j => current A i j (core u j)) u (fun _ hj => scheduled_step h hw hu hz hj)
  have last : core u u.length = Core.zero := by
    rw [core,List.take_length,fold_core (h.full_run _)]
  have len : u.length = A.len i := scheduled_length h
  dsimp only at run
  rw [show core u 0 = Core.zero by rfl,last,len,current_initial R A hi,current_final R A hi] at run
  exact run

theorem realize {p e r : ℕ} {s : ℕ → ℕ} {w : ℕ → List (Letter R)}
    (hi : 1 ≤ i) (h : Single a p e r (Pulses.capacity p e i (s i) r) (w i))
    (hu : let A := schedule p e r s w
          ∀ side j, j ≤ A.len i → 0 ≤ budgetReserve A.K +
            previous (fun t => A.budget side t (A.len t)) i + A.budget side i j)
    (hz : let A := schedule p e r s w
          ∀ j, j ≤ A.len i → 0 ≤ positionReserve A.K +
            previous (fun t => A.position t (A.len t)) i + A.position i j) :
    Trace (State.Step a p) (base R (schedule p e r s w) (i-1))
      (full ((schedule p e r s w).waits i) (w i)) (base R (schedule p e r s w) i) :=
  scheduled (A := schedule p e r s w) hi h (fun _ => rfl) hu hz

end SLC.PhysicalReserve
