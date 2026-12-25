import SLC.Control

/-!
A fixed control graph for loading any natural number. All variable
constants occur in additive offsets. Two timed slots prepare the
clocks at capacity 4 + 2a. For each slot a countdown bounds the
length from above and a final debit bounds it from below.
-/

namespace SLC.Load

open SLC.Clocks SLC.Machine SLC.Numeric SLC.Blocks SLC.Control
open List (replicate)

def boot (a : ℕ) : Offset :=
  ⟨⟨0,0,0,0⟩, capacity a, 0, fun i => encode (capacity a) (Normalize.input a 0 i)⟩

def up (b y : ℤ) : Offset :=
  ⟨⟨1,b,0,0⟩, -1, y, fun _ => ⟨0,0⟩⟩

def rise (a : ℕ) : Shape Offset :=
  .slot (up 0 1) (up 0 1) (up 0 1) (up 1 1) (up 1 (1-capacity a))

def down (b c y z : ℤ) : Offset :=
  ⟨⟨-2,b,c,0⟩, 1, y, fun i => ⟨if i then z else 0,0⟩⟩

def fall (a : ℕ) : Shape Offset :=
  .slot (down 1 0 (capacity a - 1 : ℤ) 1) (down 1 0 (-1) 1)
    (down 1 1 (-1) 1) (down 1 1 (-1) 1) (down (-2) 1 (-1) (1-capacity a))

def startState (a : ℕ) : State := Numeric.zero.next (boot a)

def middle (a : ℕ) : State :=
  ⟨⟨⟨H (capacity a) 0, H 2 0, origin, origin⟩, 0, 0⟩,
   fun i => encode (capacity a) (Normalize.input a 0 i)⟩

def loaded (a : ℕ) : State :=
  ⟨full (capacity a), fun i => encode (capacity a) (Normalize.input a 0 i)⟩

theorem boot_legal (a : ℕ) : Numeric.Step Numeric.zero (boot a) (startState a) := by
  refine ⟨guard_zero, ?_, rfl⟩
  simp [startState, State.next, boot, Numeric.zero, empty, Guard, rest, origin, Clock.step,
    Clock.Guard, encode, capacity, Normalize.input, Bool.forall_bool]
  omega

private theorem unique {x y z : State} {w : List Offset}
    (h : Trace Numeric.Step x w y) (k : Trace Numeric.Step x w z) : y = z := by
  induction w generalizing x with
  | nil => exact (show x = y from h).symm.trans k
  | cons o w ih =>
    obtain ⟨_,⟨_,_,rfl⟩,h⟩ := h
    obtain ⟨_,⟨_,_,rfl⟩,k⟩ := k
    exact ih h k

private lemma bal (q t f b x y z : ℤ) (r : ℕ) :
    Balance q (f :: (replicate r b ++ [x,y,z])) t ↔
      0 ≤ q ∧ 0 ≤ q+f ∧ 0 ≤ q+f+r*b ∧ 0 ≤ q+f+r*b+x ∧ 0 ≤ q+f+r*b+x+y ∧
      0 ≤ t ∧ t = q+f+r*b+x+y+z := by
  rw [Balance, balance_append]
  simp only [balance_block, Balance]
  constructor
  · rintro ⟨a, u, h, k⟩
    omega
  · intro h
    exact ⟨h.1, q+f+r*b, by omega⟩

private lemma four (r : ℕ) (z : ℤ) :
    z :: (replicate r z ++ [z,z,z]) = replicate (r+4) z := by
  rw [show [z,z,z] = replicate 3 z from rfl, List.replicate_append_replicate]
  rfl

private lemma from_zero (k : ℕ) : Run origin (replicate k 1) (H k 0) := by
  simpa [origin, H] using positive_block 0 k

private lemma riseA (r : ℕ) :
    Run origin (1 :: (replicate r 1 ++ [1,1,1])) (H (r+4) 0) := by
  rw [four]
  exact from_zero _

private lemma riseB (r : ℕ) : Run origin (0 :: (replicate r 0 ++ [0,1,1])) (H 2 0) := by
  have h := (from_rest (r+2)).append (from_zero 2)
  rw [show replicate (r+2) (0:ℤ) = 0 :: (replicate r 0 ++ [0]) by
    rw [show [(0:ℤ)] = replicate 1 (0:ℤ) from rfl, List.replicate_append_replicate]; rfl] at h
  simpa only [List.cons_append, List.append_assoc, List.nil_append, replicate] using h

private lemma fallA (r : ℕ) :
    Run (H (r+4) 0) (-2 :: (replicate r (-2) ++ [-2,-2,-2])) (H (r+4) (r+4)) := by
  rw [four]
  simpa only [Nat.zero_add] using negative_block (m := r+4) (j := 0) (k := r+4) (by omega)

private lemma fallB (r : ℕ) :
    Run (H 2 0) (1 :: (replicate r 1 ++ [1,1,-2])) (H (r+4+1) 1) := by
  have h := (positive_block 2 (r+3)).append
    (negative_block (m := 2+(r+3)) (j := 0) (k := 1) (by omega))
  rw [show replicate (r+3) (1:ℤ) = 1 :: (replicate r 1 ++ [1,1]) by
    rw [show [(1:ℤ),1] = replicate 2 (1:ℤ) from rfl, List.replicate_append_replicate]; rfl,
    show 2+(r+3) = r+4+1 by omega] at h
  simpa only [List.cons_append, List.append_assoc, List.nil_append, replicate, Nat.zero_add] using h

private lemma fallC (r : ℕ) : Run origin (0 :: (replicate r 0 ++ [1,1,1])) (H 3 0) :=
  (from_rest (r+1)).append (from_zero 3)

theorem rise_trace (a : ℕ) :
    Trace Numeric.Step (startState a) (word (rise a) (2*a)) (middle a) := by
  rw [trace_legal (by simp [word,rise]), coordinates]
  simp only [word, rise, up, List.map_cons, List.map_append, List.map_replicate,
    List.map_nil, startState, middle, State.next, boot, Numeric.zero, empty, rest,
    Int.zero_add, capacity, show 4+2*a = 2*a+4 by omega]
  refine ⟨riseA _, riseB _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [four]; exact from_rest _
  · rw [four]; exact from_rest _
  · rw [bal]; omega
  · rw [bal]; omega
  · intro i
    cases i <;> simp only [bal, Normalize.input, Bool.false_eq_true, if_false, if_true, encode] <;> omega

theorem fall_trace (a : ℕ) :
    Trace Numeric.Step (middle a) (word (fall a) (2*a)) (loaded a) := by
  rw [trace_legal (by simp [word,fall]), coordinates]
  simp only [word, fall, down, List.map_cons, List.map_append, List.map_replicate,
    List.map_nil, middle, loaded, full, entry, capacity, show 4+2*a = 2*a+4 by omega]
  refine ⟨fallA _, fallB _, fallC _, ?_, ?_, ?_, ?_⟩
  · rw [four]; exact from_rest _
  · rw [bal]; omega
  · rw [bal]; omega
  · intro i
    cases i <;> simp only [bal, Normalize.input, Bool.false_eq_true, if_false, if_true, encode] <;> omega

theorem forced_rise {a r : ℕ} {s : State}
    (h : Trace Numeric.Step (startState a) (word (rise a) r) s) : r = 2*a ∧ s = middle a := by
  have hr : r = 2*a := by
    have c := (coordinates _ _ _).mp ((trace_legal (by simp [word,rise]) _ _).mp h)
    obtain ⟨_,_,_,_,x,y,_⟩ := c
    simp only [word, rise, up, List.map_cons, List.map_append, List.map_replicate, List.map_nil,
      startState, State.next, boot, Numeric.zero, empty, capacity, bal] at x y
    omega
  subst r
  exact ⟨rfl, unique h (rise_trace a)⟩

theorem forced_fall {a r : ℕ} {s : State}
    (h : Trace Numeric.Step (middle a) (word (fall a) r) s) : r = 2*a ∧ s = loaded a := by
  have hr : r = 2*a := by
    have c := (coordinates _ _ _).mp ((trace_legal (by simp [word,fall]) _ _).mp h)
    obtain ⟨_,_,_,_,_,y,g⟩ := c
    have z := (g true).1
    simp only [word, fall, down, List.map_cons, List.map_append, List.map_replicate,
      List.map_nil, middle, capacity, bal, Normalize.input, encode, if_true] at y z
    omega
  subst r
  exact ⟨rfl, unique h (fall_trace a)⟩

theorem safe_rise {a r : ℕ} {s t : State}
    (h : Trace Numeric.Step s (word (rise a) r) t) (ht : SafeAll t) : SafeAll s := by
  rw [trace_legal (by simp [word,rise]), coordinates] at h
  obtain ⟨A,B,C,D,_⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := ht
  refine ⟨safe_run A ?_ ha, safe_run B ?_ hb, safe_run C ?_ hc, safe_run D ?_ hd⟩
  all_goals simp [Capped, word, rise, up]
  all_goals intros; omega

theorem safe_fall {a r : ℕ} {s t : State}
    (h : Trace Numeric.Step s (word (fall a) r) t) (ht : SafeAll t) : SafeAll s := by
  rw [trace_legal (by simp [word,fall]), coordinates] at h
  obtain ⟨A,B,C,D,_⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := ht
  refine ⟨safe_run A ?_ ha, safe_run B ?_ hb, safe_run C ?_ hc, safe_run D ?_ hd⟩
  all_goals simp [Capped, word, fall, down]
  all_goals intros; omega

theorem safe_boot {a r : ℕ} {s t : State}
    (h : Trace Numeric.Step s (word (.single (boot a)) r) t) (ht : SafeAll t) : SafeAll s := by
  rw [trace_legal (by simp [word]), coordinates] at h
  obtain ⟨A,B,C,D,_⟩ := h
  obtain ⟨ha,hb,hc,hd⟩ := ht
  refine ⟨safe_run A ?_ ha, safe_run B ?_ hb, safe_run C ?_ hc, safe_run D ?_ hd⟩
  all_goals simp [Capped, word, boot]

end SLC.Load
