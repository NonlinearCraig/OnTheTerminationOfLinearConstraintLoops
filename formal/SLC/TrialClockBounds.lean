import SLC.TrialClock

/-!
# Bounds at every edge of the preparation and slot words

Each growth slot is charged at its outgoing capacity. In particular
for the third clock the positive part of the preparation can reach
parameter n+2, so its last negative step needs a separate estimate.
-/

namespace SLC.TrialClock

open SLC.Clocks SLC.Phases SLC.Numeric SLC.Blocks
open SLC.Machine (Timer)
open List (replicate)

variable {m : Mode} {p : Phase} {n k r N : ℕ} {x y : Timer}

theorem le_step (m : Mode) (n : ℕ) : n ≤ step m n := by
  cases m <;> simp [step]

private theorem sq_le {a b : Int} (h : 0 ≤ a) (l : a ≤ b) : a^2 ≤ b^2 := by
  simpa [Int.pow_succ] using Int.mul_self_le_mul_self h l

theorem Bounded.mono (h : Bounded n x) (hN : n ≤ N) : Bounded N x := by
  have := sq_le (a := (n : Int)) (b := N) (by omega) (by omega)
  unfold Bounded at *
  omega

theorem Bounded.read_iff (p : Phase) (n : ℕ) (x : Timer) :
    Bounded n (read p x) ↔ Bounded n x := by
  fin_cases p <;> simp only [Bounded,read,role,state] <;> first | rfl | skip
  all_goals simp [Function.iterate_succ_apply,rotate,Four.rotate]
  all_goals omega

theorem H_bound {u j : ℕ} (hj : j ≤ u) (hu : u ≤ N) :
    (H u j).x ≤ 2 * (N : Int)^2 := by
  have g : 0 ≤ ((u : Int) - j)^2 := Int.pow_nonneg (by omega)
  have hj' : 0 ≤ (j : Int)^2 := Int.pow_nonneg (by omega)
  have hu' := sq_le (a := (u : Int)) (b := N) (by omega) (by omega)
  have gap : 2 * (u : Int)^2 - (H u j).x = ((u : Int) - j)^2 + (j : Int)^2 := by
    simp only [H]
    grind
  omega

theorem third_bound {u j : ℕ} (hN : 5 ≤ N) (hj : j ≤ 1) (hu : u ≤ N + 1) :
    (H u j).x ≤ 2 * (N : Int)^2 := by
  have hu' := sq_le (a := (u : Int)) (b := (N : Int) + 1) (by omega) (by omega)
  have hprod : 2 * (u : Int) * j ≤ 2 * ((N : Int) + 1) * 1 :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have g : 0 ≤ ((N : Int) - 5)^2 := Int.pow_nonneg (by omega)
  have gap : 2 * (N : Int)^2 - (((N : Int) + 1)^2 + 2 * ((N : Int) + 1)) =
      ((N : Int) - 5)^2 + 6 * (N : Int) - 28 := by grind
  have hj' : 0 ≤ (j : Int)^2 := Int.pow_nonneg (by omega)
  simp only [H]
  omega

private theorem run_A {z : Clock} (hk : k ≤ n) (hN : n ≤ N)
    (h : Run (H n n) ((replicate n 1).take k) z) : z.x ≤ 2 * (N : Int)^2 := by
  rw [List.take_replicate,Nat.min_eq_left hk,discharge_start] at h
  have eq := h.unique (discharge_block n 0 k)
  rw [eq]
  have g := sq_le (a := (n : Int)-k) (b := N) (by omega) (by omega)
  have d : 0 ≤ (N : Int)^2 := Int.pow_nonneg (by omega)
  simp only [discharge,Nat.zero_add]
  omega

private theorem run_B {d : ℕ} {z : Clock} (hk : k ≤ n) (hN : n+d ≤ N)
    (h : Run (H (n+d) d) ((replicate n (-2)).take k) z) :
    z.x ≤ 2 * (N : Int)^2 := by
  rw [List.take_replicate,Nat.min_eq_left hk] at h
  have len : d + k ≤ n+d := by omega
  rw [h.unique (negative_block len)]
  exact H_bound len hN

private theorem run_idle {z : Clock} (N : ℕ)
    (h : Run origin ((replicate n 0).take k) z) : z.x ≤ 2 * (N : Int)^2 := by
  rw [List.take_replicate] at h
  rw [h.unique (from_rest _)]
  exact H_bound (u := 0) (j := 0) (by omega) (by omega)

private theorem run_third {z : Clock} (hn : 4 ≤ n) (hk : k ≤ n)
    (h : Run (H 3 0) ((replicate (n-1) 1 ++ replicate 1 (-2)).take k) z) :
    z.x ≤ 2 * ((n+1 : ℕ) : Int)^2 := by
  by_cases hl : k ≤ n-1
  · rw [List.take_append_of_le_length (by simp [hl]),List.take_replicate,
      Nat.min_eq_left hl] at h
    rw [h.unique (positive_block _ _)]
    exact third_bound (by omega) (by omega) (by omega)
  · rw [List.take_of_length_le (by simp; omega)] at h
    rw [h.unique (prepare_C n 1 1 (by omega))]
    exact third_bound (by omega) (by omega) (by omega)

private theorem run_positive {u : ℕ} {z : Clock} (hk : k ≤ n) (hN : u+n ≤ N)
    (h : Run (H u 0) ((replicate n 1).take k) z) :
    z.x ≤ 2 * (N : Int)^2 := by
  rw [List.take_replicate,Nat.min_eq_left hk] at h
  rw [h.unique (positive_block _ _)]
  exact H_bound (by omega) (by omega)

private theorem run_D {d : ℕ} {z : Clock} (hd : d ≤ N)
    (h : Run origin ((replicate (n-d) (0 : Int) ++ replicate d 1).take k) z) :
    z.x ≤ 2 * (N : Int)^2 := by
  rw [List.take_append,List.take_replicate,List.take_replicate] at h
  rw [h.unique ((from_rest _).append (positive_block 0 _))]
  exact H_bound (by omega) (by omega)


private theorem bound_A {z : Clock} (hk : k ≤ n)
    (h : Run (src m n).clocks.A ((words m n).A.take k) z) :
    z.x ≤ 2 * (step m n : Int)^2 := by
  rw [show (src m n).clocks.A = H n n by cases m <;> rfl,
      show (words m n).A = replicate n 1 by cases m <;> rfl] at h
  exact run_A hk (le_step m n) h

private theorem bound_B {z : Clock} (hk : k ≤ n)
    (h : Run (src m n).clocks.B ((words m n).B.take k) z) :
    z.x ≤ 2 * (step m n : Int)^2 := by
  cases m with
  | grow | switch₁ | switch₂ => exact run_B (d := 1) hk le_rfl h
  | stay | abc | ab => exact run_B (d := 0) hk le_rfl h
  | a => exact run_idle (n := n) (k := k) n h

private theorem bound_C {z : Clock} (hn : 4 ≤ n) (hk : k ≤ n)
    (h : Run (src m n).clocks.C ((words m n).C.take k) z) :
    z.x ≤ 2 * (step m n : Int)^2 := by
  cases m with
  | grow | switch₁ => exact run_third hn hk h
  | switch₂ =>
    rw [show (words .switch₂ n).C = replicate n 1 by simp [words,schedule]] at h
    exact run_positive (u := 1) (N := n+1) hk (by omega) h
  | stay =>
    rw [show (words .stay n).C = replicate n 1 by simp [words,schedule]] at h
    exact run_positive (u := 0) (N := n) hk (by omega) h
  | abc =>
    rw [show (words .abc n).C = replicate n 1 by simp [words,finishABC,schedule]] at h
    exact run_positive (u := 0) (N := n) hk (by omega) h
  | ab | a => exact run_idle (n := n) (k := k) n h

private theorem bound_D {z : Clock} (hn : 4 ≤ n)
    (h : Run (src m n).clocks.D ((words m n).D.take k) z) :
    z.x ≤ 2 * (step m n : Int)^2 := by
  cases m with
  | grow => exact run_D (d := 3) (n := n) (N := n+1) (k := k) (by omega) h
  | switch₁ => exact run_D (d := 1) (n := n) (N := n+1) (k := k) (by omega) h
  | switch₂ => exact run_D (d := 0) (n := n) (N := n+1) (k := k) (by omega) h
  | stay => exact run_D (d := 0) (n := n) (N := n) (k := k) (by omega) h
  | abc | ab | a => exact run_idle (n := n) (k := k) n h

private theorem fill_bound {q : Int} (hn : 4 ≤ n)
    (h : Balance 0 ((replenish n 1).take k) q) : q ≤ k+1 := by
  by_cases hl : k ≤ n-1
  · rw [replenish,List.take_append_of_le_length (by simp [hl]),List.take_replicate,
      Nat.min_eq_left hl,balance_block] at h
    simp only [Int.mul_one] at h
    omega
  · rw [List.take_of_length_le (by rw [(replenish_spec (n := n) (by omega) 1 0 q).1]; omega),
        (replenish_spec (n := n) (by omega) 1 0 q).2] at h
    omega

private theorem quota_bound {u v : Int} (hn : 4 ≤ n) (hk : k ≤ n)
    (h : Balance (src m n).active ((replicate n (-1)).take k) u)
    (g : Balance (src m n).other ((fill m n).take k) v) :
    u + v ≤ step m n := by
  rw [show (src m n).active = n by cases m <;> rfl,List.take_replicate,
      Nat.min_eq_left hk,balance_block] at h
  simp only [Int.mul_neg,Int.mul_one] at h
  rw [show (src m n).other = 0 by cases m <;> rfl] at g
  cases m with
  | grow | switch₁ | switch₂ =>
    have hq := fill_bound (q := v) (k := k) hn g
    simp only [step]
    omega
  | stay | abc | ab | a =>
    simp [fill,List.take_replicate,Nat.min_eq_left hk,balance_block] at g
    simp only [step]
    omega


theorem raw_bound (hn : 4 ≤ n) (start : read p x = src m n) (hr : r+4 = n)
    (hk : k ≤ n) (tr : Legal x ((slot m p r).take k) y) : Bounded (step m n) y := by
  obtain ⟨t,full,_⟩ := complete_to hn start
  have guard : Guard (state x) := by
    have ne : slot m p (n-4) ≠ [] := by
      intro e
      have := slot_length m p (n-4)
      rw [e,List.length_nil] at this
      omega
    exact ((Control.trace_legal ne _ _).mp full).1
  rw [Legal,slot_map,← List.map_take,Control.trace_map,role_state,role_state] at tr
  have legal : Control.Legal (state (read p x)) ((word (shape m) r).take k)
      (state (read p y)) :=
    ⟨by rw [← role_state,guard_iff]; exact guard,tr⟩
  rw [start,Control.coordinates] at legal
  obtain ⟨a,b,c,d,u,v,_⟩ := legal
  obtain ⟨wa,wb,wc,wd,wu,wv,_⟩ := slot_coords r m
  rw [List.map_take,wa,hr] at a
  rw [List.map_take,wb,hr] at b
  rw [List.map_take,wc,hr] at c
  rw [List.map_take,wd,hr] at d
  rw [List.map_take,wu,hr] at u
  rw [List.map_take,wv,hr] at v
  exact (Bounded.read_iff p _ _).mp
    ⟨bound_A hk a,bound_B hk b,bound_C hn hk c,bound_D hn d,quota_bound hn hk u v⟩

theorem prefix_bound (hn : 4 ≤ n) (start : read p x = src m n)
    (h : Legal x ((slot m p (n-4)).take k) y) : Bounded (step m n) y := by
  refine raw_bound hn start (Nat.sub_add_cancel hn) (Nat.min_le_right k n) ?_
  rw [show (slot m p (n-4)).take (min k n) = (slot m p (n-4)).take k by
        rw [List.take_eq_take_iff,slot_length,Nat.sub_add_cancel hn]; omega]
  exact h

theorem slot_delta (m : Mode) (p : Phase) (r : ℕ) {o : Offset}
    (h : o ∈ slot m p r) : o.delta = fun _ => ⟨0,0⟩ := by
  rw [slot_map,List.mem_map] at h
  obtain ⟨a,ha,rfl⟩ := h
  rw [show (physical p a).delta = a.delta by fin_cases p <;> rfl]
  cases m <;> simp [word,shape,pattern,List.mem_replicate] at ha <;>
    rcases ha with rfl | ⟨_,rfl⟩ | rfl | rfl | rfl <;> rfl

theorem warmup_delta (r : ℕ) {o : Offset}
    (h : o ∈ word warmup r) : o.delta = fun _ => ⟨0,0⟩ := by
  simp [word,warmup] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem result_eq {w : List Offset} {s t : State}
    (h : Trace Numeric.Step s w t) : t = w.foldl State.next s := by
  induction w generalizing s with
  | nil => exact Eq.symm h
  | cons o w ih =>
    obtain ⟨u,⟨_,_,rfl⟩,rest⟩ := h
    exact ih rest

theorem warmup_strict_bound (hk : k < 8)
    (tr : Legal Machine.empty ((word warmup r).take k) y) :
    Bounded 4 y := by
  have eq := congrArg State.timer (result_eq tr)
  change y = _ at eq
  rw [eq]
  rw [show word warmup r = word warmup 0 by rfl]
  have ht : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Bounded <;> decide

/-- At the last state of preparation the second position is 33.
The outgoing growth capacity 5 gives the uniform bound. -/
theorem warmup_bound (tr : Legal Machine.empty ((word warmup r).take k) y) :
    Bounded 5 y := by
  by_cases hk : k < 8
  · exact (warmup_strict_bound hk tr).mono (by decide)
  rw [List.take_of_length_le (show (word warmup r).length ≤ k by
    change 8 ≤ k
    omega),warmup_iff] at tr
  rw [tr]
  unfold Bounded
  decide

theorem warmup_obstruction (r : ℕ) :
    Legal Machine.empty (word warmup r) (src .grow 4) ∧ ¬ Bounded 4 (src .grow 4) := by
  refine ⟨(warmup_iff _ _).mpr rfl,?_⟩
  unfold Bounded
  decide

end SLC.TrialClock
