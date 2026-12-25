import SLC.Branching.Test

/-! # Section 14. A recurrent label that cannot sustain an infinite run -/

namespace SLC.Branching.Countdown
open SLC.Labels

private def first : Vec 1 × Vec 1 →+ ℤ :=
  ⟨⟨fun z => z.1 0,rfl⟩,fun _ _ => rfl⟩

private def second : Vec 1 × Vec 1 →+ ℤ :=
  ⟨⟨fun z => z.2 0,rfl⟩,fun _ _ => rfl⟩

def P : Rows 1 3 := ⟨![first,first-second,second-first], ![0,1,-1]⟩

theorem step (x y : Vec 1) : P.Step x y ↔ 0 ≤ x 0 ∧ y 0 = x 0 - 1 := by
  unfold Rows.Step
  simp only [Fin.forall_fin_succ,P,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.forall_fin_zero,AddMonoidHom.sub_apply]
  change (0 ≤ x 0 ∧ 1 ≤ x 0 - y 0 ∧ -1 ≤ y 0 - x 0 ∧ True) ↔ _
  constructor
  · rintro ⟨a,b,c,_⟩
    exact ⟨a, by omega⟩
  · rintro ⟨a,b⟩
    exact ⟨a, by omega, by omega, trivial⟩

theorem deterministic : Functional P := by
  intro x y z l r
  funext j
  fin_cases j
  exact ((step _ _).mp l).2.trans ((step _ _).mp r).2.symm

theorem terminates : ¬ Nontermination P.Step := by
  rintro ⟨_,x,_,h⟩
  have val (t : ℕ) : x t 0 = x 0 0 - t := by
    induction t with
    | zero => simp
    | succ t ih => rw [((step _ _).mp (h t)).2,ih]; omega
  have nn := ((step _ _).mp (h ((x 0 0).toNat+1))).1
  rw [val] at nn
  omega

abbrev M : Vec 1 →+ Vec 1 := AddMonoidHom.id _

theorem loopLabel (T : Table 1 3) (ht : Represents P M T) : Cycle T 0 1 := by
  have hc : Cone P M 1 := by
    intro i
    fin_cases i <;> decide
  have hl : label P M 1 = 0 := by
    funext j i
    fin_cases j
    exact observe_ray P M i hc
  have e : P.Step 1 0 := (step _ _).mpr (by simp)
  have a := ht _ _ e
  rw [hl,map_zero] at a
  constructor
  · rw [replay,replay]
    dsimp only
    rw [a]
    rfl
  · intro t lt
    have h : t = 0 := by omega
    rw [h,replay]
    exact ⟨_,a⟩

theorem cycle_insufficient :
    Successors.check P 2 = false ∧ Cycle (lookup P M) 0 1 ∧ ¬ Nontermination P.Step :=
  ⟨(Successors.functional _).mpr deterministic,
    loopLabel _ (lookup_correct _ _ deterministic),terminates⟩

end SLC.Branching.Countdown
