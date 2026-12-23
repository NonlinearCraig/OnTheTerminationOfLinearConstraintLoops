import SLC.TourWord

/-!
# Starting and finishing a physical trial

At the entry to the growth stage all raw counters are zero and their
complements are four. In the three constant-capacity finishing slots,
the first drains all complements. Each of the three repetition counts
is forced independently, including on a path whose endpoint is only
known to be viable.
-/

namespace SLC.TrialEnds

open SLC.Physical SLC.Blocks
open SLC.TrialClock (read src dst Mode)
open SLC.Phases (Phase)
open SLC.Clocks (Balance balance_block)
open SLC.TrialProgram (Cell)
open List (replicate)

variable {R : Type} {a : R} {p B n i j k : ℕ} {q : Phase} {x y z : Core R}

private theorem balance_end {s t : ℤ} {w : List ℤ} (h : Balance s w t) :
    t = s + w.sum := by
  induction w generalizing s with
  | nil => simpa using h.2
  | cons o w ih =>
    simp only [List.sum_cons,← add_assoc]
    exact ih h.2

private theorem signed_zero {w : List (Letter R)} {b : Bank R}
    (h : ∀ j, (b j).c = 0) (hc : ∀ j, w.map (fun o => (o.delta j).c) = replicate w.length 0)
    (hs : ∀ o ∈ w, o.sign = 1) : Signed a p B b w := by
  intro k hk
  have zero (j) : value b w k j = 0 := by simp [value,h,hc]
  rw [zero,zero,zero,hs _ (List.getElem_mem hk)]
  simp

theorem prelude_timer (R : Type) :
    (prelude R).map Letter.timer = word TrialClock.warmup 0 := rfl

theorem prelude_clean (R : Type) : Clean (prelude R) := by
  unfold Clean
  rw [prelude_timer]
  exact fun _ h => TrialClock.warmup_delta 0 h

private theorem prelude_c (j : Cell R) :
    (prelude R).map (fun o => (o.delta j).c) = replicate 8 0 := rfl

private theorem prelude_r (j : Cell R) :
    (prelude R).map (fun o => (o.delta j).r) = 4 :: replicate 7 0 := rfl

private theorem prelude_bound (R : Type) :
    RegisterBound 5 (Core.zero (R := R)).reg (prelude R) := by
  intro k b h j
  have hc := balance_end (h j).1
  have hr := balance_end (h j).2
  rw [List.map_take,prelude_c] at hc
  rw [List.map_take,prelude_r] at hr
  cases k <;> simp only [List.take_zero,List.take_succ_cons,List.take_replicate] at hc hr <;>
    simp [Core.zero] at hc hr <;> omega

def initial (R : Type) : Core R := ⟨src .grow 4,enc 4 0⟩

theorem prelude_exact (a : R) (p B : ℕ) :
    Bounded a p B 5 Core.zero (prelude R) (initial R) := by
  refine bounded_of_data (prelude_clean R) (by simp [prelude,warm,TrialClock.warmup,word])
    ?_ ?_ ?_ (by simp [initial,enc,Machine.encode]) ?_ (prelude_bound R)
  · rw [prelude_timer]
    exact (TrialClock.warmup_iff _ _).mpr rfl
  · intro j
    rw [prelude_c,prelude_r]
    simp [Core.zero,initial,enc,Machine.encode,Balance]
  · refine signed_zero (fun _ => rfl) prelude_c ?_
    simp [prelude,warm,TrialClock.warmup,word]
  · rw [prelude_timer]
    exact fun _ _ h => TrialClock.warmup_bound h

theorem prelude_complete (a : R) (p B : ℕ) :
    ∃ x, Bounded a p B 5 Core.zero (prelude R) x ∧
      read 0 x.timer = src .grow 4 ∧ x.reg = enc 4 0 :=
  ⟨_,prelude_exact a p B,rfl,rfl⟩

theorem prelude_sound (tr : Path a p B Core.zero (prelude R) x) :
    read 0 x.timer = src .grow 4 ∧ x.reg = enc 4 0 := by
  rw [trace_unique tr (prelude_exact a p B).path]
  exact ⟨rfl,rfl⟩

theorem prelude_back (tr : Path a p B x (prelude R) y)
    (v : (read 0 y.timer).viable) : Control.SafeAll (TrialClock.state x.timer) := by
  have h := ((trace_iff (prelude_clean R)
    (by simp [prelude,warm,TrialClock.warmup,word])).mp tr).1
  rw [prelude_timer] at h
  exact TrialClock.warmup_safe h v


/-! ## The three finishing slots -/

private theorem strip_ne {m : Mode} {f : Pattern R} :
    strip m q f i ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [strip_length] at this

private theorem strip_clock {m : Mode} {f : Pattern R}
    (tr : Path a p B x (strip m q f i) y) :
    TrialClock.Legal x.timer (TrialClock.slot m q i) y.timer := by
  have h := ((trace_iff (clean_strip _ _ _ _) strip_ne).mp tr).1
  rw [strip_timer] at h
  exact h

theorem back (tr : Path a p B y (closing R q i j k) z)
    (v : ∀ t, (read t z.timer).viable) : (read q y.timer).viable := by
  obtain ⟨u,first,h⟩ := trace_append.mp tr
  obtain ⟨t,second,third⟩ := trace_append.mp h
  exact TrialClock.backward (strip_clock first)
    (TrialClock.backward (strip_clock second) (TrialClock.backward (strip_clock third) (v _)))

private theorem finish_offsets (m : Mode) (q : Phase) (d : Bool) (i : ℕ) :
    ∀ o ∈ strip m q (finish (R := R) d) i,
      o.sign = 1 ∧ ∀ j, o.delta j = ⟨0,if d then -1 else 0⟩ := by
  cases m <;>
    simp [strip,shape,TrialClock.shape,TrialClock.pattern,Control.mapped,decorate,word,
      Pattern.letter,finish] <;> grind

private theorem finish_c (m : Mode) (q : Phase) (d : Bool) (i : ℕ) (j : Cell R) :
    let w := strip m q (finish (R := R) d) i
    w.map (fun o => (o.delta j).c) = replicate w.length 0 := by
  apply List.map_eq_replicate_iff.mpr
  intro o ho
  rw [(finish_offsets m q d i o ho).2 j]

private theorem finish_r (m : Mode) (q : Phase) (d : Bool) (i : ℕ) (j : Cell R) :
    let w := strip m q (finish (R := R) d) i
    w.map (fun o => (o.delta j).r) = replicate w.length (if d then -1 else 0) := by
  apply List.map_eq_replicate_iff.mpr
  intro o ho
  rw [(finish_offsets m q d i o ho).2 j]

private def remaining (d : Bool) (n : ℕ) : Bank R := enc (if d then n else 0) 0

private theorem finish_bound (m : Mode) (q : Phase) (d : Bool) (i n : ℕ) :
    RegisterBound n (remaining (R := R) d n) (strip m q (finish d) i) := by
  intro k b h j
  have hc := (h j).1
  have hr := (h j).2
  rw [List.map_take,finish_c,List.take_replicate,balance_block] at hc
  rw [List.map_take,finish_r,List.take_replicate,balance_block] at hr
  cases d <;> simp [remaining,enc,Machine.encode] at hc hr <;> omega

private theorem finish_slot (a : R) (p B : ℕ) (m : Mode) (d : Bool) (hn : 4 ≤ n)
    (hstep : TrialClock.step m n = n)
    (start : read q x.timer = src m n) (stop : read (Phases.next q) y.timer = dst m n)
    (regs : x.reg = remaining d n) (endRegs : y.reg = remaining false n) :
    Bounded a p B n x (strip m q (finish d) (n-4)) y := by
  refine bounded_of_data (clean_strip _ _ _ _) strip_ne ?_ ?_ ?_ ?_ ?_ ?_
  · rw [strip_timer]
    exact TrialClock.complete hn start stop
  · intro j
    rw [finish_c,finish_r,strip_length,Nat.sub_add_cancel hn,regs,endRegs,
      balance_block,balance_block]
    cases d <;> simp [remaining,enc,Machine.encode]
  · rw [regs]
    exact signed_zero (fun _ => rfl) (finish_c m q d _)
      (fun o ho => (finish_offsets m q d _ o ho).1)
  · rw [endRegs]
    simp [remaining,enc,Machine.encode]
  · rw [strip_timer]
    intro k t ht
    have bound := TrialClock.prefix_bound hn start ht
    rwa [hstep] at bound
  · rw [regs]
    exact finish_bound _ _ _ _ _


theorem closing_complete (a : R) (p B : ℕ) (hn : 4 ≤ n)
    (start : read q y.timer = src .stay n) (regs : y.reg = enc n 0) :
    Bounded a p B n y (closing R q (n-4) (n-4) (n-4)) Core.zero := by
  let u : Core R := ⟨read (-(Phases.next q)) (src .ab n),remaining false n⟩
  let t : Core R := ⟨read (-(Duo.phase q)) (src .a n),remaining false n⟩
  have hu : read (Phases.next q) u.timer = src .ab n := TrialClock.read_unread _ _
  have ht : read (Duo.phase q) t.timer = src .a n := TrialClock.read_unread _ _
  have hz : read (Phases.next (Duo.phase q)) (Core.zero (R := R)).timer = dst .a n :=
    TrialClock.read_empty _
  exact (finish_slot a p B .abc true hn rfl start hu regs rfl).append
    ((finish_slot a p B .ab false hn rfl hu ht rfl rfl).append
      (finish_slot a p B .a false hn rfl ht hz rfl rfl))

theorem closing_sound (hn : 4 ≤ n)
    (start : read q y.timer = src .stay n) (regs : y.reg = enc n 0)
    (tr : Path a p B y (closing R q i j k) z)
    (v : ∀ t, (read t z.timer).viable) :
    i = n-4 ∧ j = n-4 ∧ k = n-4 ∧ z = Core.zero := by
  obtain ⟨u,first,h⟩ := trace_append.mp tr
  obtain ⟨t,second,third⟩ := trace_append.mp h
  have c := strip_clock third
  have b := strip_clock second
  have a₁ := strip_clock first
  have vt := TrialClock.backward c (v _)
  have vu := TrialClock.backward b vt
  have begin : read q y.timer = src .abc n := start
  obtain ⟨hi,hu⟩ := TrialClock.forced hn begin a₁ vu
  obtain ⟨hj,ht⟩ := TrialClock.forced (m := .ab) (n := n) hn hu b vt
  have hk := (TrialClock.forced (m := .a) (n := n) hn ht c (v _)).1
  have ei : i = n-4 := by omega
  have ej : j = n-4 := by omega
  have ek : k = n-4 := by omega
  rw [ei,ej,ek] at tr
  exact ⟨ei,ej,ek,trace_unique tr (closing_complete a p B hn start regs).path⟩

end SLC.TrialEnds
