import SLC.Trip

/-!
# Exact visits in the physical control graph

A walk from P at zero to Q at zero can visit both labels repeatedly.
In particular, its *first* visit to Q cannot simply be assumed exact.
A backward invariant uses the whole suffix to justify every slot length
up to that first arrival. At the first finishing slot the actual drain
then forces both counters to have been cleared.
-/

namespace SLC.Direct

open SLC.Phases SLC.Clocks SLC.Machine SLC.Numeric SLC.Blocks SLC.Control
open SLC.Budgets (Walk)

variable {L : Type} {M : L → Instr L} {pc : L}

def Ready (M : L → Instr L) (q : L) (s : State) : Prop :=
  s.timer.viable ∧ ∀ (j : Nat) (x : Config L), Small j x →
    frame q s = represent j x → Normalize.Accepts M x

private theorem ready_step {q d : L} {s t : State}
    (step : Macro M (frame q s) (frame d t)) (tail : Ready M d t) : Ready M q s := by
  refine ⟨step.backward tail.1, ?_⟩
  intro j x b hx
  rw [hx] at step
  obtain ⟨h, hy⟩ := macro_sound b step tail.1
  exact Normalize.prepend h (tail.2 _ _ (h.bound b) hy)

private theorem ready_halt {q : L} {k : Nat} {s t : State} (halt : M q = .halt)
    (chunk : Chunk .abc (fun _ => .drain) k s t) (tail : t.timer.viable) :
    Ready M q s := by
  refine ⟨chunk.1.backward tail, ?_⟩
  intro j x b hx
  have pcEq : q = x.pc := congrArg Frame.pc hx
  have ht : s.timer = full (capacity j) := congrArg Frame.timer hx
  have hn : 4 ≤ capacity j := by unfold capacity; omega
  have slot := chunk.1
  rw [ht] at slot
  have hk := (slot.forced tail rfl rfl (finish_ok hn).1).1
  subst k
  refine ⟨0,.done (by rw [← pcEq]; exact halt) ?_⟩
  intro i
  have hr : s.reg i = encode (capacity j) (x.reg i) :=
    congrFun (congrArg Frame.reg hx) i
  have dr := (chunk.2 i).2
  rw [hr] at dr
  simp only [rWord, balance_block, encode, Int.mul_neg, Int.mul_one] at dr
  omega

theorem after_wait {s t : State} (h : Numeric.Step s wait t)
    (g : SafeAll t) : ∀ p, (role p s).timer.viable := by
  obtain ⟨guard,_,rfl⟩ := h
  obtain ⟨a,b,c,d,_⟩ := guard
  obtain ⟨ha,hb,hc,hd⟩ := g
  change Safe (s.timer.clocks.A.step 0) at ha
  change Safe (s.timer.clocks.B.step 0) at hb
  change Safe (s.timer.clocks.C.step 0) at hc
  change Safe (s.timer.clocks.D.step 0) at hd
  have sa := safe_prev a (by decide : (0:Int) ≤ 1) ha
  have sb := safe_prev b (by decide : (0:Int) ≤ 1) hb
  have sc := safe_prev c (by decide : (0:Int) ≤ 1) hc
  have sd := safe_prev d (by decide : (0:Int) ≤ 1) hd
  intro p
  fin_cases p
  · exact ⟨sa,sb,sc,sd,hd⟩
  · exact ⟨sb,sc,sd,sa,ha⟩
  · exact ⟨sc,sd,sa,sb,hb⟩
  · exact ⟨sd,sa,sb,sc,hc⟩

theorem all_safe {s : State} (h : ∀ p, (role p s).timer.viable) : SafeAll s := by
  obtain ⟨a,b,c,d,_⟩ := h 0
  exact ⟨a,b,c,d⟩

/-- What remains to be checked at each public vertex of a finite walk. -/
def Back (M : L → Instr L) (pc : L) : Hub L → State → Prop
  | .P, s => SafeAll s ∧ (s = Numeric.zero → Normalize.Accepts M (start pc))
  | .Q, s => ∀ p, (role p s).timer.viable
  | .main q p, s => Ready M q (role p s)
  | .second dst cmd p, s => ∃ k t,
      Chunk .grow (fun i => .second (cmd i)) k (role p s) t ∧ Ready M dst t
  | .ab p, s => (role p s).timer.viable
  | .a p, s => (role p s).timer.viable

theorem one_wait {s t : State} {k : Nat}
    (h : Trace Numeric.Step s (word (.single wait) k) t) : Numeric.Step s wait t := by
  obtain ⟨_,g,rfl⟩ := h
  exact g

private theorem offered (i : Instr L) (p : Phase) (b : Bool) :
    (i = .halt ∧ choose p b i = (.ab (Phases.next p),
      mapped p (slot .abc (fun _ => .drain)))) ∨
    ∃ dst cmd, Offers dst cmd i ∧ choose p b i = firstSlot dst cmd p := by
  cases i with
  | halt => exact .inl ⟨rfl,rfl⟩
  | inc i q => exact .inr ⟨q,_,⟨rfl,rfl⟩,rfl⟩
  | branch i z q =>
    cases b
    · exact .inr ⟨z,_,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact .inr ⟨q,_,Or.inr ⟨rfl,rfl⟩,rfl⟩

theorem back_block {x y : Hub L × State}
    (step : Block Numeric.Step (dispatch M pc) x y)
    (tail : Back M pc y.1 y.2) : Back M pc x.1 x.2 := by
  obtain ⟨src,s⟩ := x
  obtain ⟨dst,t⟩ := y
  obtain ⟨b,k,hd,tr⟩ := step
  change (dispatch M pc src b).1 = dst at hd
  subst dst
  change Back M pc (dispatch M pc src b).1 t at tail
  change Trace Numeric.Step s (word (dispatch M pc src b).2 k) t at tr
  cases src with
  | P =>
    cases b with
    | false =>
      change Back M pc .P t at tail
      have waitStep := one_wait (k := k) tr
      refine ⟨all_safe (after_wait waitStep tail.1), ?_⟩
      intro hs
      change s = Numeric.zero at hs
      subst s
      exact tail.2 waitStep.2.2
    | true =>
      change Ready M pc t at tail
      change Trace Numeric.Step s (word warmup k) t at tr
      refine ⟨warmup_safe tr tail.1, ?_⟩
      intro hs
      change s = Numeric.zero at hs
      subst s
      have hx := (warmup_iff pc k t).mp tr
      exact tail.2 0 (start pc) (fun _ => Nat.le_refl 0) ((initialize_iff _ _).mp hx)
  | Q =>
    cases b with
    | false =>
      change Back M pc .Q t at tail
      exact after_wait (one_wait (k := k) tr) (all_safe tail)
    | true =>
      change Back M pc .P t at tail
      exact after_wait (one_wait (k := k) tr) tail.1
  | main q p =>
    rw [dispatch] at tr tail
    rcases offered (M q) p b with ⟨halt,h⟩ | ⟨d,cmd,offer,h⟩
    · rw [h] at tr tail
      exact ready_halt halt ((slot_iff p s t k .abc (fun _ => .drain)).mp tr) tail
    · rw [h] at tr tail
      change Back M pc (.second d cmd (Phases.next p)) t at tail
      obtain ⟨l,u,h₂,ready⟩ := tail
      have h₁ := (slot_iff p s t k .grow (fun i => .first (cmd i))).mp tr
      exact ready_step ((macro_iff M q d (role p s) u).mpr ⟨_,_,_,_,offer,h₁,h₂⟩) ready
  | second d cmd p =>
    exact ⟨k+4,role (Phases.next p) t,
      (slot_iff p s t k .grow (fun i => .second (cmd i))).mp tr,tail⟩
  | ab p =>
    exact ((slot_iff p s t k .ab (fun _ => .idle)).mp tr).1.backward tail
  | a p =>
    change Back M pc .Q t at tail
    exact ((slot_iff p s t k .a (fun _ => .idle)).mp tr).1.backward (tail (Phases.next p))

private theorem collect {x y : Hub L × State}
    (path : Walk (Block Numeric.Step (dispatch M pc)) x y)
    (tail : Back M pc y.1 y.2) : Back M pc x.1 x.2 := by
  induction path with
  | nil => exact tail
  | cons step _ ih => exact back_block step (ih tail)

/-- The complete finite walk, including any extra visits to Q, suffices
to extract a normalized halting computation. -/
theorem walk_halts (M : L → Instr L) (pc : L)
    (path : Walk (Block Numeric.Step (dispatch M pc))
      (Hub.P,Numeric.zero) (Hub.Q,Numeric.zero)) :
    ∃ k, HaltsIn M k (start pc) := by
  have base : Back M pc .Q Numeric.zero := by
    intro p
    rw [role_empty p]
    exact empty_viable
  exact (collect path base).2 rfl

theorem exact_iff (M : L → Instr L) (pc : L) :
    Walk (Block Numeric.Step (dispatch M pc)) (Hub.P,Numeric.zero) (Hub.Q,Numeric.zero)
      ↔ ∃ k, ExactTrip M pc k :=
  ⟨fun path => (exact_endpoints _ _).mpr (walk_halts M pc path), Trip.trip_walk M pc⟩

theorem block_reduction (M : L → Instr L) (pc : L) (a b : Nat) :
    Walk (Block Numeric.Step (dispatch (Normalize.program M pc) (Normalize.initial pc a b)))
      (Hub.P,Numeric.zero) (Hub.Q,Numeric.zero) ↔
      Halts M ⟨pc, Normalize.input a b⟩ :=
  (exact_iff _ _).trans (Normalize.reduction M pc a b)

end SLC.Direct
