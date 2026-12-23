import SLC.Control

/-!
# Physical clock words for a trial

Four clocks and two quotas are carried by the physical state. The
register components of `Numeric.State` stay zero here. The genuine
register pairs are handled separately, over the same edge indices.
-/

namespace SLC.TrialClock

open SLC.Clocks SLC.Phases SLC.Numeric SLC.Blocks
open SLC.Machine (Timer Safe Capped)
open List (replicate)

inductive Mode where
  | grow | switch₁ | switch₂ | stay | abc | ab | a
  deriving DecidableEq, Fintype

def step : Mode → ℕ → ℕ
  | .grow, n | .switch₁, n | .switch₂, n => n+1
  | _, n => n

def src : Mode → ℕ → Timer
  | .grow, n | .switch₁, n => Machine.full n
  | .switch₂, n => ⟨entry n 1 0,n,0⟩
  | .stay, n | .abc, n => ⟨entry n 0 0,n,0⟩
  | .ab, n => ⟨twoLeft n 0,n,0⟩
  | .a, n => ⟨oneLeft n,n,0⟩

/-- The parameter is the capacity *before* the slot. -/
def dst : Mode → ℕ → Timer
  | .grow, n => src .grow (n+1)
  | .switch₁, n => src .switch₂ (n+1)
  | .switch₂, n => src .stay (n+1)
  | .stay, n => src .stay n
  | .abc, n => src .ab n
  | .ab, n => src .a n
  | .a, _ => Machine.empty

def state (t : Timer) : State := ⟨t, fun _ => ⟨0,0⟩⟩

def read (p : Phase) (t : Timer) := (role p (state t)).timer

def Legal (s : Timer) (w : List Offset) (t : Timer) :=
  Trace Numeric.Step (state s) w (state t)

theorem role_state (p : Phase) (s : Timer) : role p (state s) = state (read p s) := by
  fin_cases p <;> rfl

theorem read_unread (p : Phase) (s : Timer) : read p (read (-p) s) = s := by
  fin_cases p <;> rfl

theorem read_empty (p : Phase) : read p Machine.empty = Machine.empty := by
  fin_cases p <;> rfl

theorem read_inj (p : Phase) {s t : Timer} (h : read p s = read p t) : s = t := by
  have hs := congrArg (read (-p)) h
  fin_cases p <;> exact hs

def action (b c d refill : Int) : Offset :=
  ⟨⟨1,b,c,d⟩,-1,refill,fun _ => ⟨0,0⟩⟩

def pattern (b c lastC d lastD refill lastRefill : Int) : Shape Offset :=
  .slot (action b c 0 refill) (action b c 0 refill)
    (action b c d refill) (action b c d refill) (action b lastC lastD lastRefill)

def shape : Mode → Shape Offset
  | .grow    => pattern (-2) 1 (-2) 1 1 1 2
  | .switch₁ => pattern (-2) 1 (-2) 0 1 1 2
  | .switch₂ => pattern (-2) 1 1 0 0 1 2
  | .stay    => pattern (-2) 1 1 0 0 1 1
  | .abc     => pattern (-2) 1 1 0 0 1 1
  | .ab      => pattern (-2) 0 0 0 0 1 1
  | .a       => pattern 0 0 0 0 0 0 0

def slot (m : Mode) (p : Phase) (r : ℕ) :=
  word (Control.mapped p (shape m)) r

theorem slot_length (m : Mode) (p : Phase) (r : ℕ) :
    (slot m p r).length = r+4 := by
  cases m <;> simp [slot,Control.mapped,shape,pattern,word]

theorem slot_map (m : Mode) (p : Phase) (r : ℕ) :
    slot m p r = (word (shape m) r).map (physical p) := by
  cases m <;> simp [slot,Control.mapped,shape,pattern,word]

def words : Mode → ℕ → Four (List Int)
  | .grow, k => schedule k 1 1
  | .switch₁, k => schedule k 1 0
  | .switch₂, k | .stay, k => schedule k 0 0
  | .abc, k => finishABC k 0
  | .ab, k => finishAB k
  | .a, k => finishA k

def fill : Mode → ℕ → List Int
  | .grow, k | .switch₁, k | .switch₂, k => replenish k 1
  | .a, k => replicate k 0
  | _, k => replicate k 1

private theorem copies (r : ℕ) (x : Int) :
    replicate (r+4) x = x :: (replicate r x ++ [x,x,x]) := by
  rw [List.replicate_succ]
  apply congrArg (List.cons x)
  exact (List.replicate_append_replicate (a := x) (n := r) (m := 3)).symm

private theorem copies₃ (r : ℕ) (x : Int) :
    replicate (r+3) x = x :: (replicate r x ++ [x,x]) := by
  rw [List.replicate_succ]
  apply congrArg (List.cons x)
  exact (List.replicate_append_replicate (a := x) (n := r) (m := 2)).symm

private theorem refill_shape (r : ℕ) :
    replenish (r+4) 1 = 1 :: (replicate r 1 ++ [1,1,2]) := by
  change replicate (r+3) 1 ++ [2] = _
  rw [copies₃, List.cons_append, List.append_assoc]
  rfl

theorem slot_coords (r : ℕ) (m : Mode) :
    let w := word (shape m) r
    let k := r+4
    (w.map fun o => o.accel.A) = (words m k).A ∧
    (w.map fun o => o.accel.B) = (words m k).B ∧
    (w.map fun o => o.accel.C) = (words m k).C ∧
    (w.map fun o => o.accel.D) = (words m k).D ∧
    w.map Offset.active = replicate k (-1) ∧ w.map Offset.other = fill m k ∧
    ∀ i : Bool, (w.map fun o => (o.delta i).c) = replicate k 0 ∧
      (w.map fun o => (o.delta i).r) = replicate k 0 := by
  cases m <;>
    simp [shape,pattern,action,word,words,schedule,finishABC,finishAB,finishA,copies,
      fill,refill_shape,copies₃]
  all_goals try rfl

theorem word_length (m : Mode) {k : ℕ} (hk : 4 ≤ k) :
    (words m k).A.length = k ∧ (words m k).B.length = k ∧
    (words m k).C.length = k ∧ (words m k).D.length = k := by
  cases m <;> simp [words,schedule,finishABC,finishAB,finishA] <;> omega

structure RunSlot (m : Mode) (k : ℕ) (s t : Timer) : Prop where
  size : 4 ≤ k
  clocks : FourRun s.clocks (words m k) k t.clocks.beforeRotation
  drain : Balance s.active (replicate k (-1)) t.other
  refill : Balance s.other (fill m k) t.active

theorem slot_iff (m : Mode) (p : Phase) (r : ℕ) (s t : Timer) :
    Legal s (slot m p r) t ↔ RunSlot m (r+4) (read p s) (read (Phases.next p) t) := by
  have ne : word (shape m) r ≠ [] := by cases m <;> simp [word,shape,pattern]
  have rot : read (Phases.next p) t =
      ⟨(read p t).clocks.rotate,(read p t).other,(read p t).active⟩ := by
    unfold read
    rw [role_next]
    rfl
  rw [Legal,slot_map,Control.trace_map,role_state,role_state,Control.trace_legal ne,
    Control.coordinates,rot]
  obtain ⟨wa,wb,wc,wd,wu,wv,wg⟩ := slot_coords r m
  rw [wa,wb,wc,wd,wu,wv]
  constructor
  · rintro ⟨a,b,c,d,u,v,_⟩
    exact ⟨by omega,⟨word_length m (by omega),a,b,c,d⟩,u,v⟩
  · rintro ⟨_,⟨_,a,b,c,d⟩,u,v⟩
    refine ⟨a,b,c,d,u,v,fun i => ?_⟩
    rw [(wg i).1,(wg i).2]
    simp [state,balance_block]


variable {m : Mode} {p : Phase} {r n : ℕ} {x y : Timer}

theorem standard (m : Mode) (hn : 4 ≤ n) : RunSlot m n (src m n) (dst m n) := by
  have q := quota_transfer (n := n) (by omega) 1
  have q₁ : Balance 0 (replicate n 1) n := by simp [balance_block]
  have q₀ : Balance 0 (replicate n 0) 0 := by simp [balance_block]
  obtain ⟨fa,fb,fc⟩ := finish hn (by decide : 0 ≤ 1)
  cases m with
  | grow => exact ⟨hn,growing hn,q.1,q.2⟩
  | switch₁ =>
    exact ⟨hn,(bridge 1 hn (by decide : 1 ≤ 1) (by decide : 0 ≤ 1)).1,q.1,q.2⟩
  | switch₂ =>
    exact ⟨hn,(bridge 1 hn (by decide : 0 ≤ 1) (by decide : 0 ≤ 1)).1,q.1,q.2⟩
  | stay => exact ⟨hn,constant hn,q.1,q₁⟩
  | abc => exact ⟨hn,fa,q.1,q₁⟩
  | ab => exact ⟨hn,fb,q.1,q₁⟩
  | a => exact ⟨hn,fc,q.1,q₀⟩

theorem complete (hn : 4 ≤ n) (start : read p x = src m n)
    (stop : read (Phases.next p) y = dst m n) :
    Legal x (slot m p (n-4)) y := by
  rw [slot_iff,start,stop,Nat.sub_add_cancel hn]
  exact standard m hn

theorem complete_to (hn : 4 ≤ n) (start : read p x = src m n) :
    ∃ y, Legal x (slot m p (n-4)) y ∧ read (Phases.next p) y = dst m n :=
  ⟨_,complete hn start (read_unread _ _),read_unread _ _⟩

theorem spec (m : Mode) (hn : 4 ≤ n) :
    (words m n).A = replicate n 1 ∧ (words m n).D.head? = some 0 ∧
    Capped (words m n).A ∧ Capped (words m n).B ∧
    Capped (words m n).C ∧ Capped (words m n).D := by
  have hz : (replicate n (0 : Int)).head? = some 0 := by
    cases n with
    | zero => omega
    | succ n => rw [List.replicate_succ]; rfl
  refine ⟨by cases m <;> rfl,?_,?_⟩
  · cases m with
    | grow => exact (bridge 1 hn (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)).2
    | switch₁ => exact (bridge 1 hn (by decide : 1 ≤ 1) (by decide : 0 ≤ 1)).2
    | switch₂ | stay => exact (bridge 0 hn (by decide : 0 ≤ 1) (by decide : 0 ≤ 1)).2
    | abc | ab | a => exact hz
  · cases m <;>
      simp only [Capped,words,finishA,finishAB,finishABC,schedule,
        List.mem_append,List.mem_replicate] <;> grind

theorem backward (tr : Legal x (slot m p r) y)
    (v : (read (Phases.next p) y).viable) : (read p x).viable := by
  have h := (slot_iff _ _ _ _ _).mp tr
  obtain ⟨_,first,wa,wb,wc,wd⟩ := spec m h.size
  obtain ⟨_,a,b,c,d⟩ := h.clocks
  obtain ⟨ha,hb,hc,hd,_⟩ := v
  exact ⟨Machine.safe_run a wa hd,Machine.safe_run b wb ha,
    Machine.safe_run c wc hb,Machine.safe_run d wd hc,Machine.safe_coast d wd hc first⟩

theorem RunSlot.unique {z : Timer} (h : RunSlot m n x y) (g : RunSlot m n x z) :
    y = z := by
  have clocks := congrArg Four.rotate (h.clocks.unique g.clocks)
  have active := Machine.balance_unique h.refill g.refill
  have other := Machine.balance_unique h.drain g.drain
  cases y
  cases z
  simp only [Timer.mk.injEq]
  exact ⟨clocks,active,other⟩

theorem forced (hn : 4 ≤ n) (start : read p x = src m n)
    (tr : Legal x (slot m p r) y) (v : (read (Phases.next p) y).viable) :
    r+4 = n ∧ read (Phases.next p) y = dst m n := by
  rw [slot_iff,start] at tr
  have run := tr.clocks.2.1
  have drain := tr.drain
  rw [(spec m tr.size).1,show (src m n).clocks.A = H n n by cases m <;> rfl] at run
  rw [show (src m n).active = n by cases m <;> rfl] at drain
  have len := Machine.forced_word run drain v.2.2.2.2
  rw [len] at tr
  exact ⟨len,tr.unique (standard m hn)⟩

/-! ## Eight preparation edges -/

def prep (a b c d : Int) : Offset := ⟨⟨a,b,c,0⟩,d,0,fun _ => ⟨0,0⟩⟩

def warmup : Shape Offset :=
  .init (prep 1 0 0 0) (prep 1 0 0 0) (prep 1 1 0 0) (prep 1 1 0 0)
    (prep (-2) 1 0 1) (prep (-2) 1 1 1) (prep (-2) 1 1 1) (prep (-2) (-2) 1 1)

theorem warmup_iff (r : ℕ) (y : Timer) :
    Legal Machine.empty (word warmup r) y ↔ y = src .grow 4 := by
  rw [Legal,Control.trace_legal (by simp [word,warmup]),Control.coordinates]
  have active : Balance 0 Machine.prepareWord 4 := by
    rw [Machine.prepareWord,balance_append]
    exact ⟨0, by rw [balance_block,balance_block]; decide⟩
  have idle : Balance 0 (replicate 8 0) 0 := by rw [balance_block]; decide
  constructor
  · rintro ⟨a,b,c,d,u,v,_⟩
    have clocks : FourRun rest startWords 8 y.clocks := ⟨by decide,a,b,c,d⟩
    have h := clocks.unique initialization
    have hu := Machine.balance_unique u active
    have hv := Machine.balance_unique v idle
    cases y
    simp only [src,Machine.full,Timer.mk.injEq]
    exact ⟨h,hu,hv⟩
  · rintro rfl
    obtain ⟨_,a,b,c,d⟩ := initialization
    exact ⟨a,b,c,d,active,idle,fun _ => ⟨idle,idle⟩⟩

theorem warmup_safe (tr : Legal x (word warmup r) y) (v : y.viable) :
    Control.SafeAll (state x) := by
  rw [Legal,Control.trace_legal (by simp [word,warmup]),Control.coordinates] at tr
  obtain ⟨a,b,c,d,_⟩ := tr
  obtain ⟨ha,hb,hc,hd,_⟩ := v
  refine ⟨Machine.safe_run a ?_ ha,Machine.safe_run b ?_ hb,
    Machine.safe_run c ?_ hc,Machine.safe_run d ?_ hd⟩
  all_goals simp [word,warmup,Capped,prep]

def Bounded (n : ℕ) (x : Timer) : Prop :=
  x.clocks.A.x ≤ 2 * (n : Int)^2 ∧ x.clocks.B.x ≤ 2 * (n : Int)^2 ∧
  x.clocks.C.x ≤ 2 * (n : Int)^2 ∧ x.clocks.D.x ≤ 2 * (n : Int)^2 ∧
  x.active + x.other ≤ n

end SLC.TrialClock
