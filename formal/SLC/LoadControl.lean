import SLC.Direct
import SLC.Load

/-!
The extra two vertices of the fixed-size loader are independent of the
input. The backward invariant applies to arbitrary walks, including those
that reach the control location Q with a nonzero numerical state.
-/

namespace SLC.Load

open SLC.Control SLC.Machine SLC.Numeric SLC.Phases SLC.Blocks
open SLC.Budgets (Walk)
open SLC.Direct (Back Ready after_wait all_safe one_wait back_block)

variable {L : Type} {M : L → Instr L} {pc : L} {a : ℕ}

abbrev Place (L : Type) := Bool ⊕ Hub L

def table (M : L → Instr L) (pc : L) (a : ℕ) : Place L → Bool → Place L × Shape Offset
  | .inl false, _ => (.inl true, rise a)
  | .inl true, _ => (.inr (.main pc 0), fall a)
  | .inr .P, false => (.inr .P, .single wait)
  | .inr .P, true => (.inl false, .single (boot a))
  | .inr h, b => (.inr (dispatch M pc h b).1, (dispatch M pc h b).2)

def inputState (pc : L) (a : ℕ) : Config L := ⟨pc, Normalize.input a 0⟩

theorem small (pc : L) (a : ℕ) : Small a (inputState pc a) := by
  intro i
  cases i <;> simp [inputState, Normalize.input]

private def goal (M : L → Instr L) (pc : L) (a : ℕ) : Prop :=
  Normalize.Accepts M (inputState pc a)

private def inv (M : L → Instr L) (pc : L) (a : ℕ) : Place L → State → Prop
  | .inl false, s => SafeAll s ∧ (s = startState a → goal M pc a)
  | .inl true, s => SafeAll s ∧ (s = middle a → goal M pc a)
  | .inr .P, s => SafeAll s ∧ (s = Numeric.zero → goal M pc a)
  | .inr h, s => Back M pc h s

private lemma regular {h : Hub L} {b : Bool} {k : ℕ} {s t : State}
    (hp : h ≠ .P) (hd : (dispatch M pc h b).1 ≠ .P)
    (tr : Trace Numeric.Step s (word (dispatch M pc h b).2 k) t)
    (tail : inv M pc a (.inr (dispatch M pc h b).1) t) :
    inv M pc a (.inr h) s := by
  have ordinary {u : Hub L} (h : u ≠ .P) (x : State) :
      inv M pc a (.inr u) x = Back M pc u x := by
    cases u <;> first | rfl | contradiction
  rw [ordinary hp]
  rw [ordinary hd] at tail
  exact back_block (x := (h,s)) (y := ((dispatch M pc h b).1,t)) ⟨b,k,rfl,tr⟩ tail

private theorem pull {x y : Place L × State}
    (step : Block Numeric.Step (table M pc a) x y)
    (tail : inv M pc a y.1 y.2) : inv M pc a x.1 x.2 := by
  obtain ⟨src,s⟩ := x
  obtain ⟨dst,t⟩ := y
  obtain ⟨b,k,hd,tr⟩ := step
  change (table M pc a src b).1 = dst at hd
  subst dst
  change inv M pc a (table M pc a src b).1 t at tail
  change Trace Numeric.Step s (word (table M pc a src b).2 k) t at tr
  rcases src with (u|h)
  · cases u
    · change Trace Numeric.Step s (word (rise a) k) t at tr
      change inv M pc a (.inl true) t at tail
      refine ⟨safe_rise tr tail.1, ?_⟩
      intro eq
      change s = startState a at eq
      rw [eq] at tr
      exact tail.2 (forced_rise tr).2
    · change Trace Numeric.Step s (word (fall a) k) t at tr
      change Ready M pc t at tail
      have safe : SafeAll t := ⟨tail.1.1,tail.1.2.1,tail.1.2.2.1,tail.1.2.2.2.1⟩
      refine ⟨safe_fall tr safe, ?_⟩
      intro eq
      change s = middle a at eq
      rw [eq] at tr
      have ht := (forced_fall tr).2
      subst t
      exact tail.2 a (inputState pc a) (small pc a) rfl
  cases h with
  | P =>
    cases b
    · change inv M pc a (.inr .P) t at tail
      have w := one_wait (k := k) tr
      refine ⟨all_safe (after_wait w tail.1), ?_⟩
      intro eq
      change s = Numeric.zero at eq
      subst s
      exact tail.2 w.2.2
    · change inv M pc a (.inl false) t at tail
      change Trace Numeric.Step s (word (.single (boot a)) k) t at tr
      refine ⟨safe_boot tr tail.1, ?_⟩
      intro eq
      change s = Numeric.zero at eq
      subst s
      obtain ⟨_,g,rfl⟩ := tr
      exact tail.2 g.2.2
  | Q =>
    cases b
    · change Back M pc .Q t at tail
      exact after_wait (one_wait (k := k) tr) (all_safe tail)
    · change inv M pc a (.inr .P) t at tail
      exact after_wait (one_wait (k := k) tr) tail.1
  | main q p =>
    refine regular (h := .main q p) (b := b) (k := k) (t := t) (by simp) ?_ tr tail
    rw [dispatch]
    cases M q <;> cases b <;> simp [choose,firstSlot]
  | second d cmd p =>
    exact regular (h := .second d cmd p) (b := b) (k := k) (t := t) (by simp) (by simp [dispatch]) tr tail
  | ab p =>
    exact regular (h := .ab p) (b := b) (k := k) (t := t) (by simp) (by simp [dispatch]) tr tail
  | a p =>
    exact regular (h := .a p) (b := b) (k := k) (t := t) (by simp) (by simp [dispatch]) tr tail

private theorem collect {x y : Place L × State}
    (path : Walk (Block Numeric.Step (table M pc a)) x y)
    (tail : inv M pc a y.1 y.2) : inv M pc a x.1 x.2 := by
  induction path with
  | nil => exact tail
  | cons step _ ih => exact pull step (ih tail)

theorem extract (path : Walk (Block Numeric.Step (table M pc a))
    (.inr .P,Numeric.zero) (.inr .Q,Numeric.zero)) :
    Normalize.Accepts M (inputState pc a) := by
  have base : Back M pc .Q Numeric.zero := by
    intro p
    rw [role_empty p]
    exact empty_viable
  exact (collect path base).2 rfl

private theorem carry {s t : State} {src dst : Hub L} (hp : src ≠ .P)
    (step : Block Numeric.Step (dispatch M pc) (src,s) (dst,t)) :
    Block Numeric.Step (table M pc a) (.inr src,s) (.inr dst,t) := by
  obtain ⟨b,k,hd,tr⟩ := step
  have ht : table M pc a (.inr src) b =
      (.inr (dispatch M pc src b).1, (dispatch M pc src b).2) := by
    cases src <;> first | rfl | contradiction
  refine ⟨b,k,?_⟩
  simp only [ht]
  exact ⟨congrArg Sum.inr hd,tr⟩

private def data (x : Frame L) : Numeric.State := ⟨x.timer,x.reg⟩

private lemma finish_walk (a : ℕ) (x : Frame L) (stop : M x.pc = .halt) (finish : Finish x)
    (p : Phase) (s : Numeric.State) (hs : role p s = data x) :
    Walk (Block Numeric.Step (table M pc a)) (.inr (.main x.pc p),s) (.inr .Q,Numeric.zero) := by
  obtain ⟨k,l,m,u,v,h₁,h₂,h₃⟩ := clear_chunks x.pc (data x) finish
  obtain ⟨u',hu⟩ := role_surj (Phases.next p) u
  obtain ⟨v',hv⟩ := role_surj (Phases.next (Phases.next p)) v
  refine Walk.cons (y := (.inr (.ab (Phases.next p)),u')) ?_
    (Walk.cons (y := (.inr (.a (Phases.next (Phases.next p))),v')) ?_ (Walk.cons ?_ (.nil _)))
  · apply carry (by simp)
    apply slot_block (p := p) (k := k) (m := .abc) (f := fun _ => .drain) false
    · rw [dispatch, stop]; rfl
    · rwa [hs,hu]
  · apply carry (by simp)
    apply slot_block (p := Phases.next p) (k := l) (m := .ab) (f := fun _ => .idle) false rfl
    rwa [hu,hv]
  · apply carry (by simp)
    apply slot_block (p := Phases.next (Phases.next p))
      (k := m) (m := .a) (f := fun _ => .idle) false rfl
    rwa [hv, role_empty]

private lemma segment_walk (a : ℕ) {x : Frame L} {k : Nat} (seg : Segment M k x)
    (p : Phase) (s : Numeric.State) (hs : role p s = data x) :
    Walk (Block Numeric.Step (table M pc a)) (.inr (.main x.pc p),s) (.inr .Q,Numeric.zero) := by
  induction seg generalizing p s with
  | @done x stop finish => exact finish_walk a x stop finish p s hs
  | @next _ x y step _ ih =>
    obtain ⟨cmd,k,l,mid,offer,h₁,h₂⟩ := (macro_iff M x.pc y.pc (data x) (data y)).mp step
    obtain ⟨b,hb⟩ := choose_of_offer offer p
    obtain ⟨u,hu⟩ := role_surj (Phases.next p) mid
    obtain ⟨v,hv⟩ := role_surj (Phases.next (Phases.next p)) (data y)
    refine Walk.cons (y := (.inr (.second y.pc cmd (Phases.next p)),u)) ?_
      (Walk.cons (y := (.inr (.main y.pc (Phases.next (Phases.next p))),v)) ?_ (ih _ v hv))
    · apply carry (by simp)
      apply slot_block (p := p) (k := k) (m := .grow)
        (f := fun i => .first (cmd i)) b
      · exact hb
      · rwa [hs,hu]
    · apply carry (by simp)
      apply slot_block (p := Phases.next p) (k := l) (m := .grow)
        (f := fun i => .second (cmd i)) false rfl
      rwa [hu,hv]


/-- Exact acceptance from the supplied input, without a variable label set. -/
theorem walk_iff (M : L → Instr L) (pc : L) (a : ℕ) :
    Walk (Block Numeric.Step (table M pc a)) (.inr .P,Numeric.zero) (.inr .Q,Numeric.zero)
      ↔ Normalize.Accepts M (inputState pc a) := by
  refine ⟨extract, ?_⟩
  rintro ⟨k,h⟩
  have seg := (segment_iff (small pc a) k).mpr h
  have tail := segment_walk (pc := pc) a seg 0 (loaded a) (role_zero _)
  refine .cons (y := (.inl false,startState a)) ⟨true,0,rfl,?x⟩
    (.cons (y := (.inl true,middle a)) ⟨false,2*a,rfl,rise_trace a⟩
    (.cons (y := (.inr (.main pc 0),loaded a)) ⟨false,2*a,rfl,fall_trace a⟩ tail))
  exact ⟨_,boot_legal a,rfl⟩

def cleared (M : L → Instr L) (pc : L) : Label L 0 0 → Instr (Label L 0 0) :=
  Normalize.program M pc

theorem halts_iff (M : L → Instr L) (pc : L) (a : ℕ) :
    Walk (Block Numeric.Step (table (cleared M pc) (.orig pc) a))
      (.inr .P,Numeric.zero) (.inr .Q,Numeric.zero) ↔
    Halts M ⟨pc, Normalize.input a 0⟩ := by
  rw [walk_iff]
  exact Normalize.clear_iff (M := M) (a := 0) (b := 0) pc ⟨pc, Normalize.input a 0⟩

end SLC.Load
