import SLC.TrialProgramClear

/-!
# Voluntary exit after a register-machine prefix

A machine instruction consists of an idle move to a private label and
one actual instruction. The exit operation is available even at a halt.
-/

namespace SLC.TrialProgram

open Universal (advance Steps valid pairInput)
open Register (Instr)

variable {R L : Type} {n p B e t : ℕ}

/-- The machine has no access to the auxiliary cells. -/
def extended (e : ℕ) (x : R → ℕ) : Store R
  | .reg i => x i
  | .alpha => e
  | .c | .scratch _ => 0

theorem good_extended (x : R → ℕ) (he : e ≤ B) : Good B (extended e x) := ⟨he,rfl⟩

theorem mass_extended [Fintype R] (x : R → ℕ) (e : ℕ) :
    mass (extended e x) = (∑ i, x i) + e := by
  simp [mass,extended]

theorem Inst.record {I : Instr R L} {o : Op R} {l : L} (h : Inst I o l) (s : Stats) :
    note o s = {s with t := s.t+1} := by
  cases h <;> rfl

theorem Inst.positive {I : Instr R L} {o : Op R} {l : L} (h : Inst I o l) :
    sign o = 1 := by
  cases h <;> rfl

variable [DecidableEq R] {M : L → Instr R L} {q l r : L}
    {x y z : R → ℕ} {o : Op R}

private theorem extended_update (e : ℕ) (x : R → ℕ) (i : R) (a : ℕ) :
    Function.update (extended e x) (.reg i) a = extended e (Function.update x i a) := by
  funext j
  cases j <;> simp [extended,Function.update_apply]

theorem instruction_sound (h : Inst (M q) o l) (ok : ready o (extended e x)) :
    ∃ y, advance M q x = some (l,y) ∧ next o (extended e x) = extended e y := by
  cases op : M q <;> rw [op] at h <;> cases h
  · exact ⟨_,by simp [advance,op,extended],extended_update _ _ _ _⟩
  · simp only [ready,extended] at ok
    exact ⟨x,by simp [advance,op,ok],rfl⟩
  · simp only [ready,extended] at ok
    exact ⟨_,by simp [advance,op,ok.ne',extended],extended_update _ _ _ _⟩

theorem instruction_complete (a : R) (he : e ≤ B) (h : advance M q x = some (l,y)) :
    M q ≠ .halt ∧ ∃ o, Inst (M q) o l ∧ Legal a p B o (extended e x) ∧
      next o (extended e x) = extended e y := by
  have build (o : Op R) (inst : Inst (M q) o l) (ok : ready o (extended e x))
      (eq : next o (extended e x) = extended e y) :
      ∃ o, Inst (M q) o l ∧ Legal a p B o (extended e x) ∧
        next o (extended e x) = extended e y := by
    refine ⟨o,inst,⟨ok,by rw [inst.positive]; exact (good_extended x he).guard _ _,?_⟩,eq⟩
    rw [eq]
    exact (good_extended y he).guard _ _
  unfold advance at h
  cases op : M q with
  | halt => rw [op] at h; contradiction
  | inc i d =>
    rw [op] at h
    cases h
    refine ⟨nofun,?_⟩
    rw [← op]
    exact build (.inc i) (by rw [op]; exact .inc) trivial (extended_update _ _ _ _)
  | branch i z d =>
    rw [op] at h
    refine ⟨nofun,?_⟩
    rw [← op]
    by_cases hz : x i = 0
    · simp only [if_pos hz] at h
      cases h
      exact build (.test i) (by rw [op]; exact .zero) hz rfl
    · simp only [if_neg hz] at h
      cases h
      exact build (.dec i) (by rw [op]; exact .pos) (Nat.pos_of_ne_zero hz)
        (extended_update _ _ _ _)

variable [Fintype R] (P : Program R L n) {w : List (Op R)} {out : Store R}

theorem simulation_sound {q : L} {x : R → ℕ} {w : List (Op R)} (he : e ≤ B) (path : Run P p B (.sim q) (extended e x) w out) :
    ∃ t l y, Steps P.M t q x l y ∧ out = 0 ∧
      stats w = ⟨0,0,t,mass (extended e y)⟩ ∧
      w.length = 2*t+1+mass (extended e y)+n+1 := by
  generalize hw : w.length = d
  induction d using Nat.strong_induction_on generalizing q x w with
  | ind d ih =>
    cases path with
    | @more _ _ _ _ tail _ edge _ run =>
      cases edge with
      | exit =>
        have endRun := clearing P p B n le_rfl (extended e x) (good_extended _ he)
          (fun i hi => False.elim (Nat.not_le_of_gt i.isLt hi))
        obtain ⟨hy,hs,hl⟩ := endRun.exact_run run
        exact ⟨0,q,x,.nil _ _,hy,hs,by simp only [List.length_cons] at hw; omega⟩
      | enter hn =>
        cases run with
        | @more _ _ o _ rest _ edge' ok inner =>
          cases edge' with
          | execute inst =>
            obtain ⟨y,adv,eq⟩ := instruction_sound (x := x) (e := e) inst ok.1
            rw [show next .idle (extended e x) = extended e x from rfl,eq] at inner
            obtain ⟨t,l,z,hz,zero,rec,hl⟩ := ih rest.length (by simp only [List.length_cons] at hw; omega) inner rfl
            exact ⟨t+1,l,z,.cons adv hz,zero,
              by rw [stats,stats,rec,inst.record]; rfl,
              by simp only [List.length_cons] at hw; omega⟩

theorem simulation_complete (p : ℕ) (he : e ≤ B) (h : Steps P.M t q x l y) :
    ∃ w, Run P p B (.sim q) (extended e x) w 0 ∧ stats w = ⟨0,0,t,mass (extended e y)⟩ := by
  have idle (s : R → ℕ) : Legal P.a p B .idle (extended e s) :=
    ⟨trivial,(good_extended s he).guard _ _,(good_extended s he).guard _ _⟩
  induction h with
  | nil q x =>
    have clear := clearing P p B n le_rfl (extended e x) (good_extended _ he)
      (fun i hi => False.elim (Nat.not_le_of_gt i.isLt hi))
    obtain ⟨w,run⟩ := clear.finish
    exact ⟨_,.more .exit (idle _) run,(clear.exact_run run).2.1⟩
  | @cons t q x k z l y adv _ ih =>
    obtain ⟨w,run,hs⟩ := ih
    obtain ⟨hn,o,inst,ok,eq⟩ := instruction_complete (p := p) P.a he adv
    refine ⟨.idle :: o :: w, .more (.enter hn) (idle _) (.more (.execute inst) ok ?_), ?_⟩
    · rw [show next .idle (extended e x) = extended e x from rfl,eq]
      exact run
    · rw [stats,stats,hs,inst.record]
      rfl

end SLC.TrialProgram
