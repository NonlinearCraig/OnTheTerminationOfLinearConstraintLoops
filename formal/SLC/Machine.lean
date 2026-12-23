import SLC.Clocks

/-!
# The two-counter machine and variable-length slots

The macro semantics below is for a segment from departure at P to arrival
at Q, with zero numerical endpoints. Each branch contains two slots.
The length of each slot is an independent choice of any k ≥ 4, including
in the finishing sequence. The counter updates, quota changes and the
four clock words all use that same choice.

The finite control graph still needs to be compiled to and from these
segments. This file does not assume a slot exits at its nominal length.
-/

namespace SLC.Machine

open SLC.Clocks
open List (replicate)

/-! ## Backward reasoning from an exact endpoint -/

/-- Position after t more steps at maximal acceleration. -/
def best (z : Clock) (t : Nat) : Int :=
  z.x + 2*(t : Int)*z.v + (t : Int)^2

def Safe (z : Clock) : Prop := ∀ t, 0 ≤ best z t

theorem safe_origin : Safe origin := by
  intro t
  have h := discharge_guard t 0
  simp [Clock.Guard, discharge] at h
  simp only [best, origin]
  grind

theorem safe_prev {z : Clock} {a : Int} (g : z.Guard) (ha : a ≤ 1)
    (h : Safe (z.step a)) : Safe z := by
  intro t
  cases t with
  | zero =>
    unfold Clock.Guard at g
    simp [best]
    omega
  | succ t =>
    have eq : best z (t+1) = best (z.step a) t + (2*(t : Int)+1)*(1-a) := by
      simp only [best, Clock.step]
      grind
    rw [eq]
    exact Int.add_nonneg (h t) (Int.mul_nonneg (by omega) (by omega))

def Capped (w : List Int) : Prop := ∀ a ∈ w, a ≤ 1

theorem safe_run {s t : Clock} {w : List Int}
    (hw : Run s w t) (cap : Capped w) (ht : Safe t) : Safe s := by
  induction hw with
  | nil => exact ht
  | @cons z t a as g _ ih =>
    exact safe_prev g (cap a (by simp)) (ih (fun b hb => cap b (by simp [hb])) ht)

theorem safe_coast {s t : Clock} {w : List Int} (hw : Run s w t)
    (cap : Capped w) (ht : Safe t) (first : w.head? = some 0) :
    Safe (s.step 0) := by
  cases hw with
  | nil => contradiction
  | cons _ h =>
    simp at first
    subst first
    exact safe_run h (fun b hb => cap b (by simp [hb])) ht

/-- A legal continuation starting with zero acceleration rules out an
early exit. The quota rules out all larger choices. -/
theorem forced_word {n k : Nat} {z : Clock} {q : Int}
    (h : Run (H n n) (replicate k 1) z) (drain : Balance n (replicate k (-1)) q)
    (safe : Safe (z.step 0)) : k = n := by
  rw [balance_block] at drain
  simp only [Int.mul_neg, Int.mul_one] at drain
  have discharge_run := discharge_block n 0 k
  rw [Nat.zero_add, ← discharge_start] at discharge_run
  have hz := h.unique discharge_run
  subst z
  by_cases eq : k = n
  · exact eq
  have hlt : k < n := by omega
  have hb := safe (n-k-1)
  have bad : best ((discharge n k).step 0) (n-k-1) = 1 - 2*((n : Int)-k) := by
    simp only [best, discharge, Clock.step]
    rw [Int.natCast_sub (by omega : 1 ≤ n-k), Int.natCast_sub (by omega : k ≤ n)]
    grind
  rw [bad] at hb
  omega

/-! ## Timers in active role order -/

inductive Mode where
  | grow | abc | ab | a
  deriving DecidableEq

def words : Mode → Nat → Four (List Int)
  | .grow, k => schedule k 1 1
  | .abc, k => finishABC k 1
  | .ab, k => finishAB k
  | .a, k => finishA k

structure Timer where
  clocks : Four Clock
  active : Int
  other : Int

def Timer.viable (z : Timer) : Prop :=
  Safe z.clocks.A ∧ Safe z.clocks.B ∧ Safe z.clocks.C ∧ Safe z.clocks.D ∧
  Safe (z.clocks.D.step 0)

def empty : Timer := ⟨rest, 0, 0⟩
def full (n : Nat) : Timer := ⟨entry n 1 1, n, 0⟩
def two (n : Nat) : Timer := ⟨twoLeft n 1, n, 0⟩
def one (n : Nat) : Timer := ⟨oneLeft n, n, 0⟩

theorem empty_viable : empty.viable :=
  ⟨safe_origin, safe_origin, safe_origin, safe_origin, safe_origin⟩

structure Slot (m : Mode) (k : Nat) (s t : Timer) : Prop where
  size : 4 ≤ k
  clocks : FourRun s.clocks (words m k) k t.clocks.beforeRotation
  drain : Balance s.active (replicate k (-1)) t.other
  refill : Balance s.other (if m = .a then replicate k 0 else replenish k 1) t.active

theorem words_spec (m : Mode) {k : Nat} (hk : 4 ≤ k) :
    (words m k).A = replicate k 1 ∧ (words m k).D.head? = some 0 ∧
    Capped (words m k).A ∧ Capped (words m k).B ∧
    Capped (words m k).C ∧ Capped (words m k).D := by
  have hD := (bridge 1 hk (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)).2
  have hz : (replicate k (0 : Int)).head? = some 0 := by
    cases k with
    | zero => omega
    | succ k => rw [List.replicate_succ]; rfl
  refine ⟨by cases m <;> rfl, by cases m; exact hD; all_goals exact hz, ?_⟩
  cases m <;>
    simp only [Capped, words, finishA, finishAB, finishABC, schedule,
      List.mem_append, List.mem_replicate] <;> grind

theorem Slot.backward {m : Mode} {k : Nat} {s t : Timer} (h : Slot m k s t)
    (ht : t.viable) : s.viable := by
  obtain ⟨_, first, wa, wb, wc, wd⟩ := words_spec m h.size
  obtain ⟨_, ra, rb, rc, rd⟩ := h.clocks
  obtain ⟨ha, hb, hc, hd, _⟩ := ht
  exact ⟨safe_run ra wa hd, safe_run rb wb ha, safe_run rc wc hb, safe_run rd wd hc,
    safe_coast rd wd hc first⟩

theorem balance_unique {q x y : Int} {as : List Int} (h : Balance q as x)
    (h' : Balance q as y) : x = y := by
  induction as generalizing q with
  | nil => exact h.2.trans h'.2.symm
  | cons a as ih => exact ih h.2 h'.2

theorem Slot.unique {m : Mode} {k : Nat} {s t u : Timer} (h : Slot m k s t)
    (h' : Slot m k s u) : t = u := by
  have clocks := congrArg Four.rotate (h.clocks.unique h'.clocks)
  have active := balance_unique h.refill h'.refill
  have other := balance_unique h.drain h'.drain
  cases t
  cases u
  simp only [Timer.mk.injEq]
  exact ⟨clocks, active, other⟩

theorem Slot.forced {m : Mode} {n k : Nat} {s t u : Timer} (h : Slot m k s t)
    (ht : t.viable) (ha : s.clocks.A = H n n) (hq : s.active = n) (std : Slot m n s u) :
    k = n ∧ t = u := by
  have run := h.clocks.2.1
  have drain := h.drain
  rw [(words_spec m h.size).1, ha] at run
  rw [hq] at drain
  have hk := forced_word run drain ht.2.2.2.2
  subst k
  exact ⟨rfl, h.unique std⟩

theorem grow_ok {n : Nat} (hn : 4 ≤ n) : Slot .grow n (full n) (full (n+1)) := by
  have q := quota_transfer (show 1 ≤ n by omega) 1
  exact ⟨hn, growing hn, q.1, q.2⟩

theorem finish_ok {n : Nat} (hn : 4 ≤ n) :
    Slot .abc n (full n) (two (n+1)) ∧
    Slot .ab (n+1) (two (n+1)) (one (n+2)) ∧
    Slot .a (n+2) (one (n+2)) empty := by
  obtain ⟨h₁, h₂, h₃⟩ := finish hn (by decide : 1 ≤ 1)
  have q₁ := quota_transfer (show 1 ≤ n by omega) 1
  have q₂ := quota_transfer (show 1 ≤ n+1 by omega) 1
  have q₃ := quota_transfer (show 1 ≤ n+2 by omega) 1
  have last : Balance 0 (replicate (n+2) 0) 0 := by rw [balance_block]; simp
  exact ⟨⟨hn, h₁, q₁.1, q₁.2⟩, ⟨by omega, h₂, q₂.1, q₂.2⟩, ⟨by omega, h₃, q₃.1, last⟩⟩

/-! ## Two-counter machine and numerical operation words -/

inductive Cmd where
  | inc | dec | test | idle

def Effect : Cmd → Nat → Nat → Prop
  | .inc, c, d => d = c+1
  | .dec, c, d => c = d+1
  | .test, c, d => c = 0 ∧ d = c
  | .idle, c, d => d = c

theorem Effect.bound {a : Cmd} {c d : Nat} (h : Effect a c d) : d ≤ c+1 := by
  cases a <;> simp only [Effect] at h <;> omega

structure Pair where
  c : Int
  r : Int

def encode (n c : Nat) : Pair := ⟨c, (n : Int)-c⟩

def regular (a : Int) (k l : Nat) (x y : Pair) : Prop :=
  Balance x.c (change k a 0 ++ change l 0 0) y.c ∧
  Balance x.r (change k (-a) 1 ++ change l 0 1) y.r

/-- Both branches of a conditional are freely available. The numerical
words alone will enforce the genuine outcome. -/
def Transfer (k l : Nat) (x y : Pair) : Cmd → Prop
  | .inc => regular 1 k l x y
  | .dec => regular (-1) k l x y
  | .idle => regular 0 k l x y
  | .test =>
      Balance x.c (replicate k 0 ++ replicate l 0) y.c ∧
      Balance x.r (replicate k (-1) ++ replenish l 1) y.r

theorem regular_spec {n c : Nat} (hn : 4 ≤ n) (hc : c < n) (a : Int) (y : Pair) :
    regular a n (n+1) (encode n c) y ↔
      0 ≤ (c : Int)+a ∧ (c : Int)+a ≤ n ∧ y.c = (c : Int)+a ∧ y.c+y.r = (n+2 : Nat) := by
  exact ordinary_pair (show 2 ≤ n by omega) a 1 1
    (c := c) (r := (n : Int)-c) (by omega) (by omega) (by omega) _ _

theorem transfer_spec {n c : Nat} (hn : 4 ≤ n) (hc : c < n) (a : Cmd) (y : Pair) :
    Transfer n (n+1) (encode n c) y a ↔
    Effect a c y.c.toNat ∧ y = encode (n+2) y.c.toNat := by
  cases y with
  | mk c' r' =>
    cases a with
    | test =>
      simp only [Transfer, List.replicate_append_replicate, balance_block, encode,
        Pair.mk.injEq, Effect, Int.mul_zero]
      rw [zero_test (show 1 ≤ n by omega) 1 1 (c := c) (by omega) (by omega)]
      omega
    | inc | dec | idle =>
      simp only [Transfer, regular_spec hn hc, Effect]
      simp only [encode, Pair.mk.injEq]
      omega

variable {L : Type}

inductive Instr (L : Type) where
  | halt
  | inc (i : Bool) (next : L)
  | branch (i : Bool) (zero positive : L)

def onCounter (i : Bool) (a : Cmd) (j : Bool) : Cmd := if i = j then a else .idle

def Offers (dst : L) (cmd : Bool → Cmd) : Instr L → Prop
  | .halt => False
  | .inc i next => dst = next ∧ cmd = onCounter i .inc
  | .branch i z pos =>
      (dst = z ∧ cmd = onCounter i .test) ∨ (dst = pos ∧ cmd = onCounter i .dec)

structure Config (L : Type) where
  pc : L
  reg : Bool → Nat

def Step (M : L → Instr L) (x y : Config L) : Prop :=
  ∃ cmd, Offers y.pc cmd (M x.pc) ∧ ∀ i, Effect (cmd i) (x.reg i) (y.reg i)

def Small (j : Nat) (x : Config L) : Prop := ∀ i, x.reg i ≤ j

theorem Step.bound {M : L → Instr L} {x y : Config L} {j : Nat}
    (h : Step M x y) (b : Small j x) : Small (j+1) y := by
  obtain ⟨_, _, hs⟩ := h
  intro i
  have := (hs i).bound
  have := b i
  omega

structure Frame (L : Type) where
  pc : L
  timer : Timer
  reg : Bool → Pair

def Frame.decode (x : Frame L) : Config L := ⟨x.pc, fun i => (x.reg i).c.toNat⟩

def capacity (j : Nat) := 4 + 2*j

def represent (j : Nat) (x : Config L) : Frame L :=
  ⟨x.pc, full (capacity j), fun i => encode (capacity j) (x.reg i)⟩

theorem recover (j : Nat) (x : Config L) : (represent j x).decode = x := by
  cases x
  simp [represent, Frame.decode, encode]

def Macro (M : L → Instr L) (x y : Frame L) : Prop :=
  ∃ cmd k l mid, Offers y.pc cmd (M x.pc) ∧
    Slot .grow k x.timer mid ∧ Slot .grow l mid y.timer ∧
    ∀ i, Transfer k l (x.reg i) (y.reg i) (cmd i)

theorem Macro.backward {M : L → Instr L} {x y : Frame L} (h : Macro M x y)
    (hy : y.timer.viable) : x.timer.viable := by
  obtain ⟨_, _, _, _, _, k, l, _⟩ := h
  exact k.backward (l.backward hy)

theorem macro_sound {M : L → Instr L} {j : Nat} {x : Config L} {y : Frame L}
    (b : Small j x) (h : Macro M (represent j x) y) (hy : y.timer.viable) :
    Step M x y.decode ∧ y = represent (j+1) y.decode := by
  obtain ⟨cmd, k, l, mid, offer, fst, snd, regs⟩ := h
  have hn : 4 ≤ capacity j := by unfold capacity; omega
  obtain ⟨rfl, rfl⟩ := fst.forced (snd.backward hy) rfl rfl (grow_ok hn)
  obtain ⟨rfl, ht⟩ := snd.forced hy rfl rfl
    (grow_ok (show 4 ≤ capacity j+1 by omega))
  have pairs (i : Bool) := (transfer_spec hn
    (show x.reg i < capacity j by have := b i; unfold capacity; omega)
    (cmd i) (y.reg i)).mp (regs i)
  refine ⟨⟨cmd, offer, fun i => (pairs i).1⟩, ?_⟩
  cases y
  simp only [represent, Frame.decode, Frame.mk.injEq]
  rw [show capacity (j+1) = capacity j + 2 by unfold capacity; omega]
  exact ⟨trivial, ht, funext fun i => (pairs i).2⟩

theorem macro_complete {M : L → Instr L} {j : Nat} {x y : Config L}
    (b : Small j x) (h : Step M x y) :
    Macro M (represent j x) (represent (j+1) y) := by
  obtain ⟨cmd, offer, regs⟩ := h
  have hn : 4 ≤ capacity j := by unfold capacity; omega
  unfold represent
  rw [show capacity (j+1) = capacity j + 2 by unfold capacity; omega]
  refine ⟨cmd, capacity j, capacity j + 1, _, offer, grow_ok hn,
    grow_ok (show 4 ≤ capacity j+1 by omega), fun i => ?_⟩
  apply (transfer_spec hn (show x.reg i < capacity j by
    have := b i; unfold capacity; omega) _ _).mpr
  simpa [encode] using regs i

/-! ## Initialization and exact finishing -/

def start (pc : L) : Config L := ⟨pc, fun _ => 0⟩

def prepareWord : List Int := replicate 4 0 ++ replicate 4 1

def Initialize (pc : L) (x : Frame L) : Prop :=
  x.pc = pc ∧ FourRun rest startWords 8 x.timer.clocks ∧
  Balance 0 prepareWord x.timer.active ∧ Balance 0 (replicate 8 0) x.timer.other ∧
  ∀ i, Balance 0 (replicate 8 0) (x.reg i).c ∧ Balance 0 prepareWord (x.reg i).r

theorem initialize_iff (pc : L) (x : Frame L) :
    Initialize pc x ↔ x = represent 0 (start pc) := by
  have prepare : Balance 0 prepareWord 4 := by
    rw [prepareWord, balance_append]
    exact ⟨0, by rw [balance_block, balance_block]; decide⟩
  have idle : Balance 0 (replicate 8 0) 0 := by rw [balance_block]; decide
  constructor
  · rintro ⟨hpc, hw, ha, ho, hp⟩
    have clocks := hw.unique initialization
    have active := balance_unique ha prepare
    have other := balance_unique ho idle
    have regs (i : Bool) : x.reg i = encode 4 0 := by
      obtain ⟨hc, hr⟩ := hp i
      have c := balance_unique hc idle
      have r := balance_unique hr prepare
      cases e : x.reg i
      rw [e] at c r
      simp only [encode, Pair.mk.injEq]
      exact ⟨c, r⟩
    cases x with
    | mk label timer pairs =>
      cases timer
      simp only [represent, start, full, Frame.mk.injEq, Timer.mk.injEq]
      exact ⟨hpc, ⟨clocks, active, other⟩, funext regs⟩
  · rintro rfl
    exact ⟨rfl, initialization, prepare, idle, fun _ => ⟨idle, prepare⟩⟩

def Clear (k l m : Nat) (p : Pair) : Prop :=
  Balance p.c (replicate k 0 ++ replicate l 0 ++ replicate m 0) 0 ∧
  Balance p.r (replicate k (-1) ++ replicate l 0 ++ replicate m 0) 0

def Finish (x : Frame L) : Prop :=
  ∃ k l m u v, Slot .abc k x.timer u ∧ Slot .ab l u v ∧ Slot .a m v empty ∧
    ∀ i, Clear k l m (x.reg i)

theorem Finish.backward {x : Frame L} (h : Finish x) : x.timer.viable := by
  obtain ⟨_, _, _, _, _, f, g, h, _⟩ := h
  exact f.backward (g.backward (h.backward empty_viable))

theorem clear_iff (n l m c : Nat) : Clear n l m (encode n c) ↔ c = 0 := by
  unfold Clear
  rw [List.append_assoc, List.append_assoc, List.replicate_append_replicate,
    List.replicate_append_replicate, balance_block, balance_append]
  simp only [encode, balance_block, Int.mul_zero, Int.mul_neg, Int.mul_one]
  constructor
  · intro h
    omega
  · intro h
    exact ⟨by omega, 0, by omega⟩

theorem finish_iff (j : Nat) (x : Config L) :
    Finish (represent j x) ↔ ∀ i, x.reg i = 0 := by
  have hn : 4 ≤ capacity j := by unfold capacity; omega
  obtain ⟨sk, sl, sm⟩ := finish_ok hn
  constructor
  · rintro ⟨k,l,m,u,v,hk,hl,hm,hp⟩
    have sv := hm.backward empty_viable
    obtain ⟨rfl, rfl⟩ := hk.forced (hl.backward sv) rfl rfl sk
    obtain ⟨rfl, rfl⟩ := hl.forced sv rfl rfl sl
    have eq := (hm.forced empty_viable rfl rfl sm).1
    subst m
    exact fun i => (clear_iff _ _ _ _).mp (hp i)
  · intro h
    exact ⟨_, _, _, _, _, sk, sl, sm, fun i => (clear_iff _ _ _ _).mpr (h i)⟩

/-! ## Arbitrary numbers of machine instructions -/

/-- A normalized computation starts with both registers zero and accepts
only at a halt instruction with both registers cleared. -/
inductive HaltsIn (M : L → Instr L) : Nat → Config L → Prop
  | done {x : Config L} : M x.pc = .halt → (∀ i, x.reg i = 0) → HaltsIn M 0 x
  | next {k : Nat} {x y : Config L} :
      Step M x y → HaltsIn M k y → HaltsIn M (k+1) x

/-- Segments ending at the exact numerical endpoint, with any independently
chosen slot lengths allowed by the guards. -/
inductive Segment (M : L → Instr L) : Nat → Frame L → Prop
  | done {x : Frame L} : M x.pc = .halt → Finish x → Segment M 0 x
  | next {k : Nat} {x y : Frame L} :
      Macro M x y → Segment M k y → Segment M (k+1) x

variable {M : L → Instr L}

theorem Segment.backward {x : Frame L} {k : Nat} (h : Segment M k x) :
    x.timer.viable := by
  induction h with
  | done _ endRun => exact endRun.backward
  | next op _ ih => exact op.backward ih

theorem segment_iff {j : Nat} {x : Config L} (b : Small j x) (k : Nat) :
    Segment M k (represent j x) ↔ HaltsIn M k x := by
  induction k generalizing j x with
  | zero =>
    constructor
    · intro h
      cases h with
      | done stop ending => exact .done stop ((finish_iff _ _).mp ending)
    · intro h
      cases h with
      | done stop clear => exact .done stop ((finish_iff _ _).mpr clear)
  | succ k ih =>
    constructor
    · intro h
      cases h with
      | @next _ _ y op tail =>
        obtain ⟨step, eq⟩ := macro_sound b op tail.backward
        apply HaltsIn.next step
        apply (ih (step.bound b)).mp
        rw [← eq]
        exact tail
    · intro h
      cases h with
      | next step tail =>
        exact .next (macro_complete b step) ((ih (step.bound b)).mpr tail)

/-- Initialization, k instruction branches and the three finishing slots.
This describes the words themselves, before compiling control vertices or
adding the two external budgets. -/
def ExactTrip (M : L → Instr L) (pc : L) (k : Nat) : Prop :=
  ∃ x, Initialize pc x ∧ Segment M k x

theorem exact_trip_iff (M : L → Instr L) (pc : L) (k : Nat) :
    ExactTrip M pc k ↔ HaltsIn M k (start pc) := by
  have b : Small 0 (start pc) := fun _ => Nat.le_refl 0
  constructor
  · rintro ⟨x, hp, hs⟩
    rw [(initialize_iff _ _).mp hp] at hs
    exact (segment_iff b k).mp hs
  · intro h
    exact ⟨_, (initialize_iff _ _).mpr rfl, (segment_iff b k).mpr h⟩

theorem exact_endpoints (M : L → Instr L) (pc : L) :
    (∃ k, ExactTrip M pc k) ↔ ∃ k, HaltsIn M k (start pc) :=
  exists_congr (exact_trip_iff M pc)


/-! ## Normalizing an arbitrary initial configuration

Finite control is extended by a chain of increments for each input
and three labels for clearing. The original machine may halt without
clearing and may have more than one halting label.
-/

inductive Halts (M : L → Instr L) : Config L → Prop
  | done {x : Config L} : M x.pc = .halt → Halts M x
  | next {x y : Config L} : Step M x y → Halts M y → Halts M x

inductive Label (L : Type) (a b : Nat) where
  | first (i : Fin a)
  | second (i : Fin b)
  | orig (pc : L)
  | clearFirst
  | clearSecond
  | stop

namespace Normalize

variable {a b : Nat}

def input (a b : Nat) (i : Bool) : Nat := if i then b else a

def enterB (pc : L) (a : Nat) (k : Nat) (h : k ≤ b) : Label L a b :=
  if h₀ : k = 0 then .orig pc else .second ⟨k-1, by omega⟩

def enterA (pc : L) (b : Nat) (k : Nat) (h : k ≤ a) : Label L a b :=
  if h₀ : k = 0 then enterB pc a b (Nat.le_refl b) else .first ⟨k-1, by omega⟩

def liftInstr : Instr L → Instr (Label L a b)
  | .inc i q => .inc i (.orig q)
  | .branch i z q => .branch i (.orig z) (.orig q)
  | .halt => .branch false .clearSecond .clearFirst

def program (M : L → Instr L) (pc : L) : Label L a b → Instr (Label L a b)
  | .first i => .inc false (enterA pc b i.val (Nat.le_of_lt i.isLt))
  | .second i => .inc true (enterB pc a i.val (Nat.le_of_lt i.isLt))
  | .orig q => liftInstr (M q)
  | .clearFirst => .branch false .clearSecond .clearFirst
  | .clearSecond => .branch true .stop .clearSecond
  | .stop => .halt

def Accepts (M : L → Instr L) (x : Config L) : Prop := ∃ k, HaltsIn M k x

theorem prepend {x y : Config L} (step : Step M x y) (accept : Accepts M y) :
    Accepts M x := by
  obtain ⟨k, hk⟩ := accept
  exact ⟨k+1, .next step hk⟩

theorem accepts_inc {q d : L} {i : Bool} {f g : Bool → Nat} (h : M q = .inc i d)
    (update : ∀ j, Effect (onCounter i .inc j) (f j) (g j)) :
    Accepts M ⟨q, f⟩ ↔ Accepts M ⟨d, g⟩ := by
  have e : Step M ⟨q,f⟩ ⟨d,g⟩ := ⟨_, by rw [h]; exact ⟨rfl,rfl⟩, update⟩
  refine ⟨?_, prepend e⟩
  rintro ⟨k, hk⟩
  cases hk with
  | done hf _ =>
    change M q = _ at hf
    rw [h] at hf
    contradiction
  | @next t _ y edge tail =>
    obtain ⟨cmd, choice, moves⟩ := edge
    change Offers _ _ (M q) at choice
    rw [h] at choice
    obtain ⟨hd, rfl⟩ := choice
    have same : y.reg = g := by
      funext j
      have eff := moves j
      have eg := update j
      change Effect _ (f j) _ at eff
      cases hcmd : onCounter i .inc j <;> simp only [hcmd, Effect] at eff eg <;> omega
    have ey : y = ⟨d,g⟩ := by
      cases y
      simp only [Config.mk.injEq]
      exact ⟨hd,same⟩
    rw [ey] at tail
    exact ⟨t,tail⟩

theorem clear_second (M : L → Instr L) (pc : L) (y : Nat) :
    Accepts (program M pc) ⟨(.clearSecond : Label L a b), input 0 y⟩ := by
  induction y with
  | zero =>
    apply prepend (y := ⟨.stop, input 0 0⟩)
    · refine ⟨onCounter true .test, Or.inl ⟨rfl,rfl⟩, ?_⟩
      intro i
      cases i <;> simp [onCounter, input, Effect]
    · exact ⟨0, .done rfl (by intro i; cases i <;> rfl)⟩
  | succ y ih =>
    refine prepend ⟨onCounter true .dec, Or.inr ⟨rfl,rfl⟩, ?_⟩ ih
    intro i
    cases i <;> simp [onCounter, input, Effect]

theorem clear_first (M : L → Instr L) (pc : L) (x y : Nat) (q : Label L a b)
    (hq : program M pc q = .branch false .clearSecond .clearFirst) :
    Accepts (program M pc) ⟨q, input x y⟩ := by
  induction x generalizing q with
  | zero =>
    refine prepend ⟨onCounter false .test, ?_, ?_⟩ (clear_second M pc y)
    · change Offers _ _ (program M pc q)
      rw [hq]
      exact Or.inl ⟨rfl,rfl⟩
    · intro i
      cases i <;> simp [onCounter, input, Effect]
  | succ x ih =>
    refine prepend ⟨onCounter false .dec, ?_, ?_⟩ (ih .clearFirst rfl)
    · change Offers _ _ (program M pc q)
      rw [hq]
      exact Or.inr ⟨rfl,rfl⟩
    · intro i
      cases i <;> simp [onCounter, input, Effect]

def liftConfig (a b : Nat) (x : Config L) : Config (Label L a b) :=
  ⟨.orig x.pc, x.reg⟩

theorem lift_step (pc : L) {x y : Config L} (h : Step M x y) :
    Step (program M pc) (liftConfig a b x) (liftConfig a b y) := by
  obtain ⟨cmd, choice, regs⟩ := h
  refine ⟨cmd, ?_, regs⟩
  change Offers (.orig y.pc : Label L a b) cmd (liftInstr (M x.pc))
  cases he : M x.pc <;> rw [he] at choice <;> simp [liftInstr, Offers] at choice ⊢ <;>
    exact choice

theorem unlift_step (pc : L) {x : Config L} {y : Config (Label L a b)}
    (h : Step (program M pc) (liftConfig a b x) y) (hn : M x.pc ≠ .halt) :
    ∃ z, Step M x z ∧ y = liftConfig a b z := by
  obtain ⟨cmd, offer, regs⟩ := h
  change Offers y.pc cmd (liftInstr (M x.pc)) at offer
  cases he : M x.pc with
  | halt => contradiction
  | inc i q =>
    rw [he] at offer
    obtain ⟨dest, c⟩ := offer
    refine ⟨⟨q, y.reg⟩, ⟨cmd, ?_, regs⟩, ?_⟩
    · rw [he]
      exact ⟨rfl, c⟩
    · cases y
      simpa [liftConfig] using dest
  | branch i z p =>
    rw [he] at offer
    rcases offer with ⟨dest,c⟩ | ⟨dest,c⟩
    · refine ⟨⟨z, y.reg⟩, ⟨cmd, ?_, regs⟩, ?_⟩
      · rw [he]
        exact Or.inl ⟨rfl, c⟩
      · cases y
        simpa [liftConfig] using dest
    · refine ⟨⟨p, y.reg⟩, ⟨cmd, ?_, regs⟩, ?_⟩
      · rw [he]
        exact Or.inr ⟨rfl, c⟩
      · cases y
        simpa [liftConfig] using dest

theorem clear_iff (pc : L) (x : Config L) :
    Accepts (program M pc) (liftConfig a b x) ↔ Halts M x := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero =>
      cases hk with
      | done h _ =>
        change liftInstr (M x.pc) = (.halt : Instr (Label L a b)) at h
        cases he : M x.pc <;> rw [he] at h <;> contradiction
    | succ k ih =>
      by_cases h : M x.pc = .halt
      · exact .done h
      cases hk with
      | next step tail =>
        obtain ⟨z, st, rfl⟩ := unlift_step pc step h
        exact .next st (ih z tail)
  · intro h
    induction h with
    | @done x halt =>
      have reg : input (x.reg false) (x.reg true) = x.reg := by
        funext i
        cases i <;> rfl
      have call := clear_first M pc (x.reg false) (x.reg true)
        (.orig x.pc : Label L a b) (by rw [program, halt]; rfl)
      rw [reg] at call
      exact call
    | next st _ ih => exact prepend (lift_step pc st) ih


theorem load_B (M : L → Instr L) (pc : L) (a : Nat) (k : Nat) (h : k ≤ b) :
    Accepts (program M pc) ⟨enterB pc a k h, input a (b-k)⟩ ↔
      Accepts (program M pc) (liftConfig a b ⟨pc, input a b⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine Iff.trans ?_ (ih (by omega))
    have he : program M pc (enterB pc a (k+1) h) =
        .inc true (enterB pc a k (show k ≤ b by omega)) := by
      simp [enterB, program]
    apply accepts_inc he
    intro i
    cases i <;> simp [Effect, onCounter, input] <;> omega

theorem load_A (M : L → Instr L) (pc : L) (b : Nat) (k : Nat) (h : k ≤ a) :
    Accepts (program M pc) ⟨enterA pc b k h, input (a-k) 0⟩ ↔
      Accepts (program M pc) (liftConfig a b ⟨pc, input a b⟩) := by
  induction k with
  | zero =>
    have hB := load_B M pc a b (Nat.le_refl b)
    rw [Nat.sub_self] at hB
    exact hB
  | succ k ih =>
    refine Iff.trans ?_ (ih (by omega))
    have he : program M pc (enterA pc b (k+1) h) =
        .inc false (enterA pc b k (show k ≤ a by omega)) := by
      simp [enterA, program]
    apply accepts_inc he
    intro i
    cases i <;> simp [Effect, onCounter, input] <;> omega

def initial (pc : L) (a b : Nat) : Label L a b := enterA pc b a (Nat.le_refl _)

/-- A concrete normalization followed by the variable-length slot reduction.
The start vector is zero even if the source registers are not. -/
theorem reduction (M : L → Instr L) (pc : L) (a b : Nat) :
    (∃ k, ExactTrip (program M pc) (initial pc a b) k) ↔
    Halts M ⟨pc, input a b⟩ := by
  rw [exact_endpoints, ← clear_iff (a := a) (b := b) pc]
  have h := load_A M pc b a (Nat.le_refl a)
  rw [Nat.sub_self] at h
  have zeros : input 0 0 = (fun _ => 0) := by funext i; cases i <;> rfl
  rw [zeros] at h
  exact h

end Normalize

end SLC.Machine
