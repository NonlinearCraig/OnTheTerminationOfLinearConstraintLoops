import SLC.Example5Prefix

/-!
Adapted from the project's research/lean54-extra/Extra/FalseTrace.lean.
 # Nine premature exits and one return in Example 5

There are no repetitions inside these slots. A certificate checks each of the
four offsets of the actual dispatch table, including both endpoint guards.
-/

namespace SLC.Example5

open SLC.Machine SLC.Numeric SLC.Control SLC.Phases SLC.Blocks

private def guardCheck (s : State) : Bool := by
  exact decide (
    (s.timer.clocks.A.v ≤ s.timer.clocks.A.x ∧ -s.timer.clocks.A.v ≤ s.timer.clocks.A.x) ∧
    (s.timer.clocks.B.v ≤ s.timer.clocks.B.x ∧ -s.timer.clocks.B.v ≤ s.timer.clocks.B.x) ∧
    (s.timer.clocks.C.v ≤ s.timer.clocks.C.x ∧ -s.timer.clocks.C.v ≤ s.timer.clocks.C.x) ∧
    (s.timer.clocks.D.v ≤ s.timer.clocks.D.x ∧ -s.timer.clocks.D.v ≤ s.timer.clocks.D.x) ∧
    0 ≤ s.timer.active ∧ 0 ≤ s.timer.other ∧
    (0 ≤ (s.reg false).c ∧ 0 ≤ (s.reg false).r) ∧
    (0 ≤ (s.reg true).c ∧ 0 ≤ (s.reg true).r))

private theorem checked_guard {s : State} (h : guardCheck s = true) : Guard s := by
  rw [guardCheck,decide_eq_true_eq] at h
  simpa only [Guard,Clocks.Clock.Guard,Bool.forall_bool] using h

private def verify (s : State) : List Offset → State → Bool
  | [], y => guardCheck s && decide (Numbering.flatten s = Numbering.flatten y)
  | a::l, y => guardCheck s && verify (s.next a) l y

private theorem verified {s t : State} {l : List Offset} (h : verify s l t = true) :
    Legal s l t := by
  induction l generalizing s with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    have eq := congrArg Numbering.readState h.2
    rw [Numbering.read_flatten,Numbering.read_flatten] at eq
    exact ⟨checked_guard h.1,eq⟩
  | cons a l ih =>
    rw [verify,Bool.and_eq_true] at h
    exact (legal_cons _ _ _ _).mpr ⟨checked_guard h.1,ih h.2⟩

/-- All three zero choices use the false branch of the Boolean control table.
The other two choices in the tests would be decrement instructions. -/
private theorem short (q : Hub Lab) (s t : State)
    (ok : verify s (word (ctl q false).2 0) t = true) :
    Timed rel (word (ctl q false).2 0).length (root q,s) (root (ctl q false).1,t) :=
  of_word ctl q false 0 (verified ok).2

def atQ : Point :=
  (root .Q,snapshot 60 60 1952 14595 0 0 (-86) 85 90 4 89 91)
def atP : Point :=
  (root .P,snapshot 60 60 1780 14765 0 0 (-86) 85 90 4 89 91)

private def stage1 := snapshot 46 9 7396 9141 4 3 (-86) 81 86 5 85 91
private def stage2 := snapshot 46 46 6717 9805 (-4) 4 (-83) 85 91 1 90 92
private def stage3 := snapshot 30 46 6066 10494 0 (-4) (-82) 88 87 6 86 93
private def stage4 := snapshot 39 30 5378 11211 3 0 (-90) 89 92 2 91 94
private def stage5 := snapshot 76 39 4674 11891 4 3 (-86) 81 88 7 92 90
private def stage6 := snapshot 76 76 3995 12555 (-4) 4 (-83) 85 93 3 93 95
private def stage7 := snapshot 60 76 3344 13235 0 (-4) (-82) 85 89 8 89 91
private def stage8 := snapshot 60 60 2656 13915 0 0 (-90) 85 94 4 89 91

/-- Control has committed to the zero-test command on counter 0.
The counter is still one at the boundary between the two slots. -/
def claimed : Point := (root (.second (.orig 2) (onCounter false .test) 3),stage1)

theorem claim : Timed rel 4 before claimed :=
  short (.main (.orig 1) 2) before.2 stage1 (by decide +kernel)

private theorem restore : Timed rel 4 claimed (root (.main (.orig 2) 0),stage2) :=
  short (.second (.orig 2) (onCounter false .test) 3) stage1 stage2 (by decide +kernel)

private theorem falseClear :
    Timed rel 16 (root (.main (.orig 2) 0),stage2) (root (.main .stop 0),stage6) := by
  have a := short (.main (.orig 2) 0) stage2 stage3 (by decide +kernel)
  have b := short (.second .clearSecond (onCounter false .test) 1) stage3 stage4 (by decide +kernel)
  have c := short (.main .clearSecond 2) stage4 stage5 (by decide +kernel)
  have d := short (.second .stop (onCounter true .test) 3) stage5 stage6 (by decide +kernel)
  exact ((a.append b).append c).append d

private theorem earlyFinish : Timed rel 12 (root (.main .stop 0),stage6) atQ := by
  have a := short (.main .stop 0) stage6 stage7 (by decide +kernel)
  have b := short (.ab 1) stage7 stage8 (by decide +kernel)
  have c := short (.a 2) stage8 atQ.2 (by decide +kernel)
  exact (a.append b).append c

theorem after_claim : Timed rel 32 claimed atQ :=
  (restore.append falseClear).append earlyFinish

theorem premature : Timed rel 36 before atQ := claim.append after_claim

theorem back : Timed rel 1 atQ atP := by
  have ok : verify atQ.2 (word (ctl .Q true).2 0) atP.2 = true := by decide +kernel
  exact of_word ctl .Q true 0 (verified ok).2

theorem numerical_trace : Timed rel 4007 startPoint before ∧ Timed rel 36 before atQ ∧
    Timed rel 1 atQ atP := ⟨honest,premature,back⟩

end SLC.Example5
