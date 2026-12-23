import SLC.Example5Trace

/-!
Adapted from the project's research/lean54-extra/Extra/FalseGuard.lean.
 # The third clock of every continuation

The cap is proved for every outgoing choice at every compiled vertex. This
includes mode switches, waits, and moves after any further premature exits.
-/

namespace SLC.Example5

open SLC.Clocks SLC.Machine SLC.Numeric SLC.Blocks SLC.Control SLC.Phases

private def CappedC : Shape Offset → Prop
  | .single a => a.accel.C ≤ 1
  | .init a b c d e f g h =>
    a.accel.C ≤ 1 ∧ b.accel.C ≤ 1 ∧ c.accel.C ≤ 1 ∧ d.accel.C ≤ 1 ∧
    e.accel.C ≤ 1 ∧ f.accel.C ≤ 1 ∧ g.accel.C ≤ 1 ∧ h.accel.C ≤ 1
  | .slot a b c d e =>
    a.accel.C ≤ 1 ∧ b.accel.C ≤ 1 ∧ c.accel.C ≤ 1 ∧ d.accel.C ≤ 1 ∧ e.accel.C ≤ 1

private theorem cap_slot (p : Phase) (m : Mode) (f : Bool → Op) :
    CappedC (mapped p (slot m f)) := by
  have eq : CappedC (mapped p (slot m f)) = CappedC (mapped p (slot m fun _ => .idle)) := by
    fin_cases p <;> rfl
  rw [eq]
  fin_cases p <;> cases m <;> simp only [mapped,slot,CappedC] <;> decide

private theorem cap_table (q : Hub Lab) (b : Bool) : CappedC (ctl q b).2 := by
  cases q with
  | P | Q =>
    cases b <;> simp only [ctl,dispatch,Bool.false_eq_true,↓reduceIte,warmup,CappedC] <;> decide
  | main q p =>
    change CappedC (choose p b (table q)).2
    cases table q with
    | halt => exact cap_slot p .abc (fun _ => .drain)
    | inc i d => exact cap_slot p .grow (fun j => .first (onCounter i .inc j))
    | branch i z d =>
      cases b
      · exact cap_slot p .grow (fun j => .first (onCounter i .test j))
      · exact cap_slot p .grow (fun j => .first (onCounter i .dec j))
  | second _ cmd p => exact cap_slot p .grow (fun i => .second (cmd i))
  | ab p => exact cap_slot p .ab (fun _ => .idle)
  | a p => exact cap_slot p .a (fun _ => .idle)

private theorem cap (v : Vertex (Hub Lab)) (b : Bool) :
    (compile ctl v b).2.accel.C ≤ 1 := by
  cases v with
  | root q =>
    have h := cap_table q b
    rw [compile]
    cases hs : (ctl q b).2 <;> rw [hs] at h
    · exact h
    · exact h.1
    · exact h.1
  | inside q a s =>
    have h := cap_table q a
    rw [compile]
    cases hs : (ctl q a).2 <;> rw [hs] at h
    · cases s <;> cases b <;> exact h
    · obtain ⟨_,c,d,e,f,g,i,j⟩ := h
      cases s <;> cases b <;> first | exact c | exact d | exact e | exact f | exact g | exact i | exact j
    · obtain ⟨_,c,d,e,f⟩ := h
      cases s <;> cases b <;> first | exact c | exact d | exact e | exact f

private def evolve (a : ℕ → ℤ) : ℕ → Clock
  | 0 => atP.2.timer.clocks.C
  | t+1 => (evolve a t).step (a t)

/-- Impossible even with no budget constraints. -/
theorem cannot_continue : ¬ PathFrom rel atP 11 := by
  rintro ⟨y,start,steps⟩
  have choices (i : ℕ) : ∃ a : ℤ, a ≤ 1 ∧
      (i < 11 → (y (i+1)).2.timer.clocks.C = (y i).2.timer.clocks.C.step a) := by
    by_cases hi : i < 11
    · obtain ⟨b,_,_,_,eq⟩ := steps i hi
      exact ⟨_,cap (y i).1 b,fun _ => by rw [eq]; rfl⟩
    · exact ⟨0,by decide,fun h => (hi h).elim⟩
  choose a ha using choices
  have obs : ¬ (evolve a 11).Guard :=
    spurious_return (s := evolve a) rfl (fun _ => rfl) (fun i => (ha i).1)
  have by_time (i : ℕ) (hi : i ≤ 11) :
      (y i).2.timer.clocks.C = evolve a i := by
    induction i with
    | zero => rw [start]; rfl
    | succ t ih => rw [(ha t).2 hi, ih (by omega)]; rfl
  obtain ⟨_,_,_,g,_⟩ := steps 10 (by decide)
  rw [← by_time 11 le_rfl] at obs
  exact obs g.2.2.1

end SLC.Example5
