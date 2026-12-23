import SLC.Control

/-!
Completeness of the physical control graph for the direct reduction.
Every instruction uses two separately chosen slot lengths. The state
at their shared boundary is the same physical vector for both slots.
-/

namespace SLC.Trip

open SLC.Control SLC.Machine SLC.Phases SLC.Blocks
open SLC.Budgets (Walk)

variable {L : Type} {M : L → Instr L} {pc : L}

private def data (x : Frame L) : Numeric.State := ⟨x.timer,x.reg⟩

private lemma finish_walk (x : Frame L) (stop : M x.pc = .halt) (finish : Finish x)
    (p : Phase) (s : Numeric.State) (hs : role p s = data x) :
    Walk (Block Numeric.Step (dispatch M pc)) (.main x.pc p,s) (.Q,Numeric.zero) := by
  obtain ⟨k,l,m,u,v,h₁,h₂,h₃⟩ := clear_chunks x.pc (data x) finish
  obtain ⟨u',hu⟩ := role_surj (Phases.next p) u
  obtain ⟨v',hv⟩ := role_surj (Phases.next (Phases.next p)) v
  refine Walk.cons (y := (.ab (Phases.next p),u')) ?_
    (Walk.cons (y := (.a (Phases.next (Phases.next p)),v')) ?_ (Walk.cons ?_ (.nil _)))
  · apply slot_block (p := p) (k := k) (m := .abc) (f := fun _ => .drain) false
    · rw [dispatch, stop]; rfl
    · rwa [hs,hu]
  · apply slot_block (p := Phases.next p) (k := l) (m := .ab) (f := fun _ => .idle) false rfl
    rwa [hu,hv]
  · apply slot_block (p := Phases.next (Phases.next p))
      (k := m) (m := .a) (f := fun _ => .idle) false rfl
    rwa [hv, role_empty]

private lemma segment_walk {x : Frame L} {k : Nat} (seg : Segment M k x)
    (p : Phase) (s : Numeric.State) (hs : role p s = data x) :
    Walk (Block Numeric.Step (dispatch M pc)) (.main x.pc p,s) (.Q,Numeric.zero) := by
  induction seg generalizing p s with
  | @done x stop finish => exact finish_walk x stop finish p s hs
  | @next _ x y step _ ih =>
    obtain ⟨cmd,k,l,mid,offer,h₁,h₂⟩ := (macro_iff M x.pc y.pc (data x) (data y)).mp step
    obtain ⟨b,hb⟩ := choose_of_offer offer p
    obtain ⟨u,hu⟩ := role_surj (Phases.next p) mid
    obtain ⟨v,hv⟩ := role_surj (Phases.next (Phases.next p)) (data y)
    refine Walk.cons (y := (.second y.pc cmd (Phases.next p),u)) ?_
      (Walk.cons (y := (.main y.pc (Phases.next (Phases.next p)),v)) ?_ (ih _ v hv))
    · apply slot_block (p := p) (k := k) (m := .grow)
        (f := fun i => .first (cmd i)) b
      · exact hb
      · rwa [hs,hu]
    · apply slot_block (p := Phases.next p) (k := l) (m := .grow)
        (f := fun i => .second (cmd i)) false rfl
      rwa [hu,hv]

theorem trip_walk (M : L → Instr L) (pc : L) (trip : ∃ k, ExactTrip M pc k) :
    Walk (Block Numeric.Step (dispatch M pc)) (Hub.P,Numeric.zero) (Hub.Q,Numeric.zero) := by
  obtain ⟨k, x, init, seg⟩ := trip
  have hp := init.1
  have tail := segment_walk (pc := pc) seg 0 (data x) (role_zero _)
  rw [hp] at tail
  refine .cons (y := (.main pc 0,data x)) ⟨true, 0, rfl, ?_⟩ tail
  apply (warmup_iff pc 0 (data x)).mpr
  change Initialize pc ⟨pc,x.timer,x.reg⟩
  exact ⟨rfl,init.2⟩

end SLC.Trip
