import Mathlib.Data.Fintype.Sigma
import SLC.Phases
import SLC.FiniteMachine
import SLC.BlockWords

/-!
# Physical words for the direct reduction

The logical words use a common edge index for every coordinate.
All clock, quota and counter guards are checked on that same word.
-/

namespace SLC.Control

open SLC.Phases SLC.Clocks SLC.Machine SLC.Numeric SLC.Blocks
open List (replicate)

def Legal (s : State) (w : List Offset) (t : State) : Prop :=
  Guard s ∧ Trace Numeric.Step s w t

theorem trace_legal {w : List Offset} (h : w ≠ []) (s t : State) :
    Trace Numeric.Step s w t ↔ Legal s w t := by
  cases w with
  | nil => contradiction
  | cons a w =>
    refine ⟨fun tr => ⟨?_, tr⟩, And.right⟩
    obtain ⟨_, step, _⟩ := tr
    exact step.1

theorem legal_cons (s t : State) (o : Offset) (w : List Offset) :
    Legal s (o::w) t ↔ Guard s ∧ Legal (s.next o) w t := by
  simp [Legal, Trace, Numeric.Step, and_assoc]

theorem run_nil (x y : Clock) : Run x [] y ↔ x.Guard ∧ y=x := by
  constructor
  · intro h
    cases h with | nil g => exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact .nil g

theorem run_cons (x y : Clock) (a : Int) (w : List Int) :
    Run x (a::w) y ↔ x.Guard ∧ Run (x.step a) w y := by
  constructor
  · intro h
    cases h with | cons g rest => exact ⟨g,rest⟩
  · rintro ⟨g,h⟩
    exact .cons g h

theorem coordinates (s t : State) (w : List Offset) :
    Legal s w t ↔
    Run s.timer.clocks.A (w.map fun o => o.accel.A) t.timer.clocks.A ∧
    Run s.timer.clocks.B (w.map fun o => o.accel.B) t.timer.clocks.B ∧
    Run s.timer.clocks.C (w.map fun o => o.accel.C) t.timer.clocks.C ∧
    Run s.timer.clocks.D (w.map fun o => o.accel.D) t.timer.clocks.D ∧
    Balance s.timer.active (w.map Offset.active) t.timer.active ∧
    Balance s.timer.other (w.map Offset.other) t.timer.other ∧
    ∀ i, Balance (s.reg i).c (w.map fun o => (o.delta i).c) (t.reg i).c ∧
      Balance (s.reg i).r (w.map fun o => (o.delta i).r) (t.reg i).r := by
  induction w generalizing s with
  | nil =>
    simp only [Legal, Trace, Guard, List.map_nil, run_nil, Balance]
    constructor
    · rintro ⟨⟨ga,gb,gc,gd,ha,hb,hp⟩, rfl⟩
      exact ⟨⟨ga,rfl⟩, ⟨gb,rfl⟩, ⟨gc,rfl⟩, ⟨gd,rfl⟩, ⟨ha,rfl⟩, ⟨hb,rfl⟩,
        fun i => ⟨⟨(hp i).1,rfl⟩,⟨(hp i).2,rfl⟩⟩⟩
    · rintro ⟨⟨ga,a⟩,⟨gb,b⟩,⟨gc,c⟩,⟨gd,d⟩,⟨ha,u⟩,⟨hb,v⟩,hp⟩
      refine ⟨⟨ga,gb,gc,gd,ha,hb,fun i => ⟨(hp i).1.1,(hp i).2.1⟩⟩, ?_⟩
      have regs : t.reg = s.reg := by
        funext i
        have h := hp i
        cases hx : t.reg i
        cases hy : s.reg i
        rw [hx,hy] at h
        simp only [Pair.mk.injEq]
        exact ⟨h.1.2,h.2.2⟩
      apply Eq.symm
      change State.mk ⟨⟨_,_,_,_⟩,_,_⟩ _ = s
      rw [a,b,c,d,u,v,regs]
  | cons o w ih =>
    rw [legal_cons, ih]
    simp only [Guard, State.next, List.map_cons, run_cons, Balance]
    constructor
    · rintro ⟨⟨ga,gb,gc,gd,ha,hb,hp⟩,a,b,c,d,u,v,z⟩
      exact ⟨⟨ga,a⟩,⟨gb,b⟩,⟨gc,c⟩,⟨gd,d⟩,⟨ha,u⟩,⟨hb,v⟩,
        fun i => ⟨⟨(hp i).1,(z i).1⟩,⟨(hp i).2,(z i).2⟩⟩⟩
    · rintro ⟨⟨ga,a⟩,⟨gb,b⟩,⟨gc,c⟩,⟨gd,d⟩,⟨ha,u⟩,⟨hb,v⟩,hp⟩
      exact ⟨⟨ga,gb,gc,gd,ha,hb,fun i => ⟨(hp i).1.1,(hp i).2.1⟩⟩,
        a,b,c,d,u,v,fun i => ⟨(hp i).1.2,(hp i).2.2⟩⟩

/-! ## The five edge types of a slot -/

inductive Op where
  | first (cmd : Cmd)
  | second (cmd : Cmd)
  | drain
  | idle

def delta (op : Op) (first last : Bool) : Pair :=
  let a : Int := if first then 1 else 0
  let d : Int := if last then 1 else 0
  match op with
  | .first .inc => ⟨a,d-a⟩
  | .first .dec => ⟨-a,d+a⟩
  | .first .test | .drain => ⟨0,-1⟩
  | .second .test => ⟨0,1+d⟩
  | .second _ | .first .idle => ⟨0,d⟩
  | .idle => ⟨0,0⟩

def add (m : Mode) (f : Bool → Op) (first tail last : Bool) : Offset :=
  ⟨⟨1, (if m = .a then 0 else -2),
    (if m = .a ∨ m = .ab then 0 else if last then -2 else 1),
    (if m = .grow ∧ tail then 1 else 0)⟩,
    -1, (if m = .a then 0 else if last then 2 else 1),
    fun i => delta (f i) first last⟩

def slot (m : Mode) (f : Bool → Op) : Shape Offset :=
  .slot (add m f true false false) (add m f false false false)
    (add m f false true false) (add m f false true false) (add m f false true true)

def cWord (k : Nat) : Op → List Int
  | .first .inc => change k 1 0
  | .first .dec => change k (-1) 0
  | .first .idle => change k 0 0
  | .second .test | .first .test | .drain | .idle => replicate k 0
  | .second _ => change k 0 0

def rWord (k : Nat) : Op → List Int
  | .first .inc => change k (-1) 1
  | .first .dec => change k 1 1
  | .first .idle => change k 0 1
  | .first .test | .drain => replicate k (-1)
  | .second .test => replenish k 1
  | .second _ => change k 0 1
  | .idle => replicate k 0

private theorem copies (r : Nat) (x : Int) :
    replicate (r+4) x = x :: (replicate r x ++ [x,x,x]) := by
  rw [List.replicate_succ]
  apply congrArg (List.cons x)
  exact (List.replicate_append_replicate (a := x) (n := r) (m := 3)).symm
private theorem copies₃ (r : Nat) (x : Int) :
    replicate (r+3) x = x :: (replicate r x ++ [x,x]) := by
  rw [List.replicate_succ]
  apply congrArg (List.cons x)
  exact (List.replicate_append_replicate (a := x) (n := r) (m := 2)).symm
private theorem copies₂ (r : Nat) (x : Int) :
    replicate (r+2) x = replicate r x ++ [x,x] :=
  (List.replicate_append_replicate (a := x) (n := r) (m := 2)).symm

private theorem change_shape (r : Nat) (a : Int) (b : Nat) :
    change (r+4) a b = a :: (replicate r 0 ++ [0,0,(b : Int)]) := by
  change a :: (replicate (r+2) 0 ++ [(b:Int)]) = _
  rw [copies₂, List.append_assoc]
  rfl

private theorem refill_shape (r : Nat) :
    replenish (r+4) 1 = 1 :: (replicate r 1 ++ [1,1,2]) := by
  change replicate (r+3) 1 ++ [2] = _
  rw [copies₃, List.cons_append, List.append_assoc]
  rfl

theorem delta_word (r : Nat) (op : Op) :
    (delta op true false).c :: (replicate r (delta op false false).c ++
      [(delta op false false).c,(delta op false false).c,(delta op false true).c]) =
      cWord (r+4) op ∧
    (delta op true false).r :: (replicate r (delta op false false).r ++
      [(delta op false false).r,(delta op false false).r,(delta op false true).r]) =
      rWord (r+4) op := by
  cases op with
  | first a | second a => cases a <;>
      simp [cWord,rWord,delta,change_shape,refill_shape,copies]
  | drain | idle => simp [cWord,rWord,delta,copies]

def mapped (p : Phase) : Shape Offset → Shape Offset
  | .single a => .single (physical p a)
  | .init a b c d e f g h => .init (physical p a) (physical p b) (physical p c)
      (physical p d) (physical p e) (physical p f) (physical p g) (physical p h)
  | .slot a b c d e =>
      .slot (physical p a) (physical p b) (physical p c) (physical p d) (physical p e)

theorem trace_map (p : Phase) (s t : State) (w : List Offset) :
    Trace Numeric.Step s (w.map (physical p)) t ↔
    Trace Numeric.Step (role p s) w (role p t) := by
  induction w generalizing s with
  | nil =>
    exact ⟨congrArg (role p), role_inj p⟩
  | cons o w ih =>
    simp only [List.map_cons, Trace, step_iff, ih]
    constructor
    · rintro ⟨x, h, hx⟩
      exact ⟨_, h, hx⟩
    · rintro ⟨x,h,hx⟩
      obtain ⟨u,rfl⟩ := role_surj p x
      exact ⟨u,h,hx⟩

def Moves (op : Op) (k : Nat) (x y : Pair) : Prop :=
  Balance x.c (cWord k op) y.c ∧ Balance x.r (rWord k op) y.r

def Chunk (m : Mode) (f : Bool → Op) (k : Nat) (x y : State) : Prop :=
  Slot m k x.timer y.timer ∧ ∀ i, Moves (f i) k (x.reg i) (y.reg i)

private theorem slot_coords (r : Nat) (m : Mode) (f : Bool → Op) :
    let w := word (slot m f) r
    let k := r+4
    (w.map fun o => o.accel.A) = (words m k).A ∧
    (w.map fun o => o.accel.B) = (words m k).B ∧
    (w.map fun o => o.accel.C) = (words m k).C ∧
    (w.map fun o => o.accel.D) = (words m k).D ∧
    w.map Offset.active = replicate k (-1) ∧
    w.map Offset.other = (if m = .a then replicate k 0 else replenish k 1) := by
  cases m <;>
    simp [slot, word, add, words, schedule, finishABC, finishAB, finishA, copies,
      refill_shape, copies₃]
  all_goals try rfl

private theorem slot_length (m : Mode) {k : Nat} (hk : 4 ≤ k) :
    (words m k).A.length = k ∧ (words m k).B.length = k ∧
    (words m k).C.length = k ∧ (words m k).D.length = k := by
  cases m <;> simp [words, schedule, finishABC, finishAB, finishA] <;> omega

theorem slot_iff (p : Phase) (s t : State) (r : Nat) (m : Mode) (f : Bool → Op) :
    Trace Numeric.Step s (word (mapped p (slot m f)) r) t ↔
    Chunk m f (r+4) (role p s) (role (Phases.next p) t) := by
  have hm : word (mapped p (slot m f)) r = (word (slot m f) r).map (physical p) := by
    simp [word, slot, mapped]
  rw [hm, trace_map, role_next, trace_legal (by simp [word,slot]), coordinates]
  obtain ⟨wa,wb,wc,wd,wu,wv⟩ := slot_coords r m f
  rw [wa,wb,wc,wd,wu,wv]
  have hc (i : Bool) : ((word (slot m f) r).map fun o => (o.delta i).c) =
      cWord (r+4) (f i) := by
    simpa [word,slot,add] using (delta_word r (f i)).1
  have hr (i : Bool) : ((word (slot m f) r).map fun o => (o.delta i).r) =
      rWord (r+4) (f i) := by
    simpa [word,slot,add] using (delta_word r (f i)).2
  simp only [hc,hr]
  constructor
  · rintro ⟨a,b,c,d,u,v,g⟩
    exact ⟨⟨by omega, ⟨slot_length m (by omega),a,b,c,d⟩,u,v⟩,g⟩
  · rintro ⟨⟨_,⟨_,a,b,c,d⟩,u,v⟩,g⟩
    exact ⟨a,b,c,d,u,v,g⟩

/-! ## Coordinating the two registers across boundaries -/

theorem moves_append (a b : Op) (k l : Nat) (x z : Pair) :
    (∃ y, Moves a k x y ∧ Moves b l y z) ↔
    Balance x.c (cWord k a ++ cWord l b) z.c ∧
    Balance x.r (rWord k a ++ rWord l b) z.r := by
  rw [balance_append, balance_append]
  constructor
  · rintro ⟨y,⟨c,r⟩,d,u⟩
    exact ⟨⟨_,c,d⟩,⟨_,r,u⟩⟩
  · rintro ⟨⟨c,h,g⟩,⟨r,u,v⟩⟩
    exact ⟨⟨c,r⟩,⟨h,u⟩,g,v⟩

theorem moves_transfer (a : Cmd) (k l : Nat) (x z : Pair) :
    (∃ y, Moves (.first a) k x y ∧ Moves (.second a) l y z) ↔
    Transfer k l x z a := by
  rw [moves_append]
  cases a <;> rfl

theorem moves_clear (k l m : Nat) (x : Pair) :
    (∃ y z, Moves .drain k x y ∧ Moves .idle l y z ∧ Moves .idle m z ⟨0,0⟩) ↔
    Machine.Clear k l m x := by
  unfold Machine.Clear
  rw [List.append_assoc, List.append_assoc, balance_append, balance_append]
  simp only [balance_append]
  constructor
  · rintro ⟨y,z,⟨a,b⟩,⟨c,d⟩,e,f⟩
    exact ⟨⟨_,a,_,c,e⟩,⟨_,b,_,d,f⟩⟩
  · rintro ⟨⟨c,a,e,b,d⟩,⟨r,g,u,v,w⟩⟩
    exact ⟨⟨c,r⟩,⟨e,u⟩,⟨a,g⟩,⟨b,v⟩,d,w⟩

variable {L : Type}

def frame (q : L) (s : State) : Frame L := ⟨q,s.timer,s.reg⟩

theorem macro_iff (M : L → Instr L) (pc dst : L) (s t : State) :
    Macro M (frame pc s) (frame dst t) ↔
    ∃ cmd k l mid, Offers dst cmd (M pc) ∧
      Chunk .grow (fun i => .first (cmd i)) k s mid ∧
      Chunk .grow (fun i => .second (cmd i)) l mid t := by
  constructor
  · rintro ⟨cmd,k,l,mid,h,x,y,pairs⟩
    have hpair (i : Bool) := (moves_transfer (cmd i) k l (s.reg i) (t.reg i)).mpr (pairs i)
    let g i := Classical.choose (hpair i)
    exact ⟨cmd,k,l,⟨mid,g⟩,h,⟨x,fun i => (Classical.choose_spec (hpair i)).1⟩,
      y,fun i => (Classical.choose_spec (hpair i)).2⟩
  · rintro ⟨cmd,k,l,mid,h,⟨x,g⟩,y,f⟩
    exact ⟨cmd,k,l,mid.timer,h,x,y,fun i =>
      (moves_transfer _ _ _ _ _).mp ⟨_,g i,f i⟩⟩

theorem clear_chunks (pc : L) (s : State) (h : Finish (frame pc s)) :
    ∃ k l m u v, Chunk .abc (fun _ => .drain) k s u ∧
      Chunk .ab (fun _ => .idle) l u v ∧ Chunk .a (fun _ => .idle) m v Numeric.zero := by
  obtain ⟨k,l,m,u,v,a,b,c,g⟩ := h
  have moves (i : Bool) := (moves_clear k l m (s.reg i)).mpr (g i)
  let y i := Classical.choose (moves i)
  have tail (i : Bool) := Classical.choose_spec (moves i)
  let z i := Classical.choose (tail i)
  have proof (i : Bool) := Classical.choose_spec (tail i)
  exact ⟨k,l,m,⟨u,y⟩,⟨v,z⟩,⟨a,fun i => (proof i).1⟩,
    ⟨b,fun i => (proof i).2.1⟩,c,fun i => (proof i).2.2⟩

/-! ## The fixed preparation word -/

def prep (a b c d : Int) : Offset :=
  ⟨⟨a,b,c,0⟩,d,0,fun _ => ⟨0,d⟩⟩

def warmup : Shape Offset :=
  .init (prep 1 0 0 0) (prep 1 0 0 0) (prep 1 1 0 0) (prep 1 1 0 0)
    (prep (-2) 1 0 1) (prep (-2) 1 1 1) (prep (-2) 1 1 1) (prep (-2) (-2) 1 1)

theorem warmup_iff (pc : L) (k : Nat) (s : State) :
    Trace Numeric.Step Numeric.zero (word warmup k) s ↔
    Initialize pc (frame pc s) := by
  rw [trace_legal (by simp [word,warmup]), coordinates]
  constructor
  · rintro ⟨a,b,c,d,x,y,g⟩
    exact ⟨rfl,⟨by decide,a,b,c,d⟩,x,y,g⟩
  · rintro ⟨_,⟨_,a,b,c,d⟩,x,y,g⟩
    exact ⟨a,b,c,d,x,y,g⟩

def SafeAll (s : State) : Prop :=
  Safe s.timer.clocks.A ∧ Safe s.timer.clocks.B ∧
  Safe s.timer.clocks.C ∧ Safe s.timer.clocks.D

theorem warmup_safe {s t : State} {k : Nat}
    (h : Trace Numeric.Step s (word warmup k) t) (g : t.timer.viable) : SafeAll s := by
  rw [trace_legal (by simp [word,warmup]), coordinates] at h
  obtain ⟨a,b,c,d,_⟩ := h
  obtain ⟨ha,hb,hc,hd,_⟩ := g
  refine ⟨safe_run a ?_ ha, safe_run b ?_ hb, safe_run c ?_ hc, safe_run d ?_ hd⟩
  all_goals simp [word,warmup,Capped,prep]

/-! ## Public vertices of the control graph -/

inductive Hub (L : Type) where
  | P
  | Q
  | main (pc : L) (phase : Phase)
  | second (dst : L) (cmd : Bool → Cmd) (phase : Phase)
  | ab (phase : Phase)
  | a (phase : Phase)
  deriving Fintype

def firstSlot (q : L) (cmd : Bool → Cmd) (p : Phase) : Hub L × Shape Offset :=
  (.second q cmd (Phases.next p), mapped p (slot .grow fun i => .first (cmd i)))

def choose (p : Phase) (b : Bool) : Instr L → Hub L × Shape Offset
  | .halt => (.ab (Phases.next p), mapped p (slot .abc fun _ => .drain))
  | .inc i q => firstSlot q (onCounter i .inc) p
  | .branch i z q =>
      if b then firstSlot q (onCounter i .dec) p else firstSlot z (onCounter i .test) p

def dispatch (M : L → Instr L) (pc : L) : Hub L → Bool → Hub L × Shape Offset
  | .P, b => if b then (.main pc 0, warmup) else (.P, .single wait)
  | .Q, b => if b then (.P, .single wait) else (.Q, .single wait)
  | .main q p, b => choose p b (M q)
  | .second dst cmd p, _ =>
      (.main dst (Phases.next p), mapped p (slot .grow fun i => .second (cmd i)))
  | .ab p, _ => (.a (Phases.next p), mapped p (slot .ab fun _ => .idle))
  | .a p, _ => (.Q, mapped p (slot .a fun _ => .idle))

theorem choose_of_offer {instr : Instr L} {dst : L} {cmd : Bool → Cmd}
    (h : Offers dst cmd instr) (p : Phase) :
    ∃ b, choose p b instr = firstSlot dst cmd p := by
  cases instr with
  | halt => contradiction
  | inc i q =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨false,rfl⟩
  | branch i z q =>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

theorem slot_block {M : L → Instr L} {pc : L} {s t : State} {src dst : Hub L}
    {m : Mode} {f : Bool → Op} {k : Nat} {p : Phase}
    (b : Bool) (edge : dispatch M pc src b = (dst, mapped p (slot m f)))
    (h : Chunk m f k (role p s) (role (Phases.next p) t)) :
    Block Numeric.Step (dispatch M pc) (src,s) (dst,t) := by
  refine ⟨b,k-4,?_⟩
  simp only [edge]
  have hk := h.1.size
  exact ⟨trivial, (slot_iff _ _ _ _ _ _).mpr (by rwa [Nat.sub_add_cancel hk])⟩

end SLC.Control
