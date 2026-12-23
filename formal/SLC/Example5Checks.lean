import SLC.Example5Guard

/-!
# Additional checks for Example 5

A single trajectory contains all three reported states. The wrong
machine branch is distinguished from the legal numerical transition
to its private control vertex.
-/

namespace SLC.Example5

open SLC.Machine SLC.Numeric SLC.Control SLC.Blocks

theorem false_zero :
    (before.2.reg false).c = 1 ∧
    ¬ Effect .test (before.2.reg false).c.toNat 1 ∧
    (ctl (.main (.orig 1) 2) false).1 = .second (.orig 2) (onCounter false .test) 3 ∧
    (word (ctl (.main (.orig 1) 2) false).2 0).length = 4 := by
  refine ⟨rfl,?_,rfl,rfl⟩
  unfold Effect
  decide

theorem wrong_return :
    atQ.2 ≠ Numeric.zero ∧ atP.2 ≠ Numeric.zero ∧
    atQ.2.timer.active = 90 ∧ atQ.2.timer.other = 4 ∧
    (atQ.2.reg false).c = 1 ∧ (atQ.2.reg true).c = 0 ∧
    (atQ.2.reg false).r = 89 ∧ (atQ.2.reg true).r = 91 := by
  have bad (x : State) (h : (x.reg false).c = 1) : x ≠ Numeric.zero := by
    intro e
    rw [e] at h
    contradiction
  exact ⟨bad _ rfl,bad _ rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stitch {X : Type} {R : X → X → Prop} {s t u v : X}
    (h : Timed R 4007 s t) (g : Timed R 36 t u) (r : Timed R 1 u v) :
    ∃ x : ℕ → X, x 0 = s ∧ x 4007 = t ∧ x 4043 = u ∧ x 4044 = v ∧
      ∀ i < 4044, R (x i) (x (i+1)) := by
  obtain ⟨a,ha,ht,ra⟩ := h.path
  obtain ⟨b,hb,hu,rb⟩ := g.path
  obtain ⟨c,hc,hv,rc⟩ := r.path
  let x (i : ℕ) := if i < 4007 then a i else if i < 4043 then b (i-4007) else c (i-4043)
  have first (i : ℕ) (le : i ≤ 4007) : x i = a i := by
    by_cases h : i = 4007
    · subst i; simpa [x,ht] using hb
    · simp [x,show i < 4007 by omega]
  have middle (i : ℕ) (lo : 4007 ≤ i) (hi : i ≤ 4043) : x i = b (i-4007) := by
    by_cases h : i = 4043
    · subst i; simpa [x,hu] using hc
    · simp [x,show ¬i < 4007 by omega,show i < 4043 by omega]
  refine ⟨x,ha,hb,hc,hv,?_⟩
  intro i hi
  by_cases p : i < 4007
  · rw [first _ p.le,first _ p]
    exact ra i p
  by_cases q : i < 4043
  · rw [middle i (by omega) q.le,middle (i+1) (by omega) q,
      show i+1-4007 = i-4007+1 by omega]
    exact rb _ (by omega)
  rw [show i = 4043 by omega]
  exact rc 0 (by decide)

theorem numeric_times :
    ∃ x : ℕ → Point, x 0 = startPoint ∧ x 4007 = before ∧ x 4043 = atQ ∧ x 4044 = atP ∧
      ∀ i < 4044, rel (x i) (x (i+1)) :=
  stitch honest premature back

end SLC.Example5
