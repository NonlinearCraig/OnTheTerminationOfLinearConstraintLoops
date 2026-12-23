import SLC.Paper.Prefix
import SLC.Paper.PolyGeometry

/-! The field-transfer part of Theorem 56. All Boolean outcomes of finitely
many weak affine tests along a finite real trace are reproduced by one
rational trace. In particular a zero value can be preserved by testing both
signs. This suffices for prescribed-start rankings of any depth. -/

namespace SLC
open Chain Transfer Prefix

namespace Prefix.Form

theorem replicate {n N : ℕ} {T : Type} [Fintype T] (A : T → Form n N) (c : T → ℚ)
    (x : Stream n ℝ) : ∃ u, ∀ i, (c i ≤ (A i).rat u ↔ (c i : ℝ) ≤ (A i).real x) := by
  have keep (i : T) : ∃ (M : Form n N) (b : ℚ), (b : ℝ) ≤ M.real x ∧
      ∀ u, b ≤ M.rat u → (c i ≤ (A i).rat u ↔ (c i : ℝ) ≤ (A i).real x) := by
    by_cases h : (c i : ℝ) ≤ (A i).real x
    · exact ⟨A i,c i,h,fun _ ok => iff_of_true ok h⟩
    obtain ⟨b,lb,ub⟩ := exists_rat_btwn (lt_of_not_ge h)
    refine ⟨(A i).neg,-b,?_,fun u hu => iff_of_false ?_ h⟩
    · rw [Rat.cast_neg]
      exact neg_le_neg lb.le
    · have e : (A i).rat u ≤ b := neg_le_neg_iff.mp hu
      exact (e.trans_lt (Rat.cast_lt.mp ub)).not_ge
  choose M b valid eq using keep
  obtain ⟨u,h⟩ := feasible M b x valid
  exact ⟨u,fun i => eq i u (h i)⟩

end Prefix.Form

namespace Reachable.System
variable {I J : Type} {n : ℕ} (P : System n I J ℚ)

noncomputable def real : System n I J ℝ where
  A i := up (P.A i)
  B i := up (P.B i)
  G i := up (P.G i)
  c i := P.c i
  h i := P.h i

noncomputable def tests (t : ℕ) : Index I J t → Form n (t+1) :=
  Sum.elim (fun i => Form.value (P.G i) 0 (Nat.zero_le _)) fun e =>
    (Form.value (P.A e.2) e.1.val e.1.isLt.le).plus
      (Form.value (P.B e.2) (e.1.val+1) e.1.isLt)

theorem satisfies (t : ℕ) (u : Stream n ℚ) :
    P.prefixAt t u ↔ ∀ i, P.rhs t i ≤ (P.tests t i).rat u := by
  unfold prefixAt Faces.Feasible
  apply forall_congr'
  rintro (i|⟨j,i⟩) <;> rfl

theorem satisfies_real (t : ℕ) (x : Stream n ℝ) :
    P.real.prefixAt t x ↔ ∀ i, (P.rhs t i : ℝ) ≤ (P.tests t i).real x := by
  unfold prefixAt Faces.Feasible
  apply forall_congr'
  rintro (i|⟨j,i⟩) <;> rfl

theorem prefix_up {t : ℕ} {u} (h : P.prefixAt t u) : P.real.prefixAt t (lift u) := by
  refine (P.satisfies_real _ _).mpr fun i => ?_
  rw [Form.cast]
  exact Rat.cast_le.mpr ((P.satisfies _ _).mp h i)

theorem reach_up {p q} (h : P.reach p q) : P.real.reach (up p) (up q) := by
  obtain ⟨t,u,ok,rfl,rfl⟩ := (P.reach_iff _ _).mp h
  exact (P.real.reach_iff _ _).mpr ⟨t,lift u,P.prefix_up ok,rfl,rfl⟩

variable [Fintype I] [Fintype J]

/-- A rational trace ending in a step with exactly the requested signs. -/
theorem match_tests {t : ℕ} {x} (h : P.real.prefixAt t x) {T : Type} [Fintype T]
    (L : T → Form n (t+1)) (b : T → ℚ) :
    ∃ u, P.prefixAt t u ∧ ∀ i, b i ≤ (L i).rat u ↔ (b i : ℝ) ≤ (L i).real x := by
  obtain ⟨u,hu⟩ := Form.replicate (Sum.elim (P.tests t) L) (Sum.elim (P.rhs t) b) x
  exact ⟨u,(P.satisfies t u).mpr fun i => (hu (.inl i)).mpr
    ((P.satisfies_real _ _).mp h i), fun i => hu (.inr i)⟩

theorem time_iff (k : ℕ) :
    (∀ t x, x ∈ layer P.step P.start t → t ≤ k) ↔
    (∀ t x, x ∈ layer P.real.step P.real.start t → t ≤ k) := by
  constructor
  · rintro ub (_|t) x hx
    · exact Nat.zero_le _
    obtain ⟨u,init,run,_⟩ := (layer_iff _ _ _ _).mp hx
    have ok := (P.real.prefix_iff _ _).mpr ⟨init,run⟩
    obtain ⟨v,hv⟩ := Form.feasible _ _ _ ((P.satisfies_real t u).mp ok)
    exact ub (t+1) (v (t+1)) (P.at_layer ((P.satisfies _ _).mpr hv) le_rfl)
  · rintro ub (_|t) x hx
    · exact Nat.zero_le _
    obtain ⟨u,init,run,_⟩ := (layer_iff _ _ _ _).mp hx
    have ok := P.prefix_up ((P.prefix_iff _ _).mpr ⟨init,run⟩)
    exact ub (t+1) _ (P.real.at_layer ok le_rfl)

theorem rank_iff (d : ℕ) (a : ℕ → State n ℚ) (b : ℕ → ℚ) :
    Rank P.reach d (ratRows a) b ↔ Rank P.real.reach d (realRows a) (realRhs b) := by
  constructor
  · intro rank p q e
    obtain ⟨t,x,h,rfl,rfl⟩ := (P.real.reach_iff _ _).mp e
    let M (i : Fin d) : Form n (t+1) := Form.value (a i.val) t (by omega)
    let D (i : Fin d) := (M i).plus (Form.value (a i.val) (t+1) le_rfl).neg
    let F : Fin d ⊕ Fin d ⊕ Fin d → Form n (t+1) :=
      Sum.elim M (Sum.elim (fun i => (M i).neg) D)
    let c : Fin d ⊕ Fin d ⊕ Fin d → ℚ := Sum.elim (fun i => -b i.val)
      (Sum.elim (fun i => b i.val) (fun _ => 1))
    obtain ⟨u,hu,same⟩ := P.match_tests h F c
    obtain ⟨i,hi,on,off,drop⟩ := rank _ _ ((P.reach_iff _ _).mpr ⟨t,u,hu,rfl,rfl⟩)
    refine ⟨i,hi,?_,fun j hj => ?_,fun j hj => ?_⟩
    · have aux := same (.inl ⟨i,hi⟩)
      change -b i ≤ ratRows a i (u t) ↔ ((-b i : ℚ) : ℝ) ≤ realRows a i (x t) at aux
      rw [Rat.cast_neg] at aux
      have m := aux.mp (by linarith only [on])
      change 0 ≤ realRows a i (x t) + (b i : ℝ)
      linarith only [m]
    · have aux := same (.inr (.inl ⟨j,hj.trans hi⟩))
      change b j ≤ -ratRows a j (u t) ↔ (b j : ℝ) ≤ -realRows a j (x t) at aux
      have m := aux.mp (by linarith only [off j hj])
      change realRows a j (x t) + (b j : ℝ) ≤ 0
      linarith only [m]
    · have aux := same (.inr (.inr ⟨j,hj.trans_lt hi⟩))
      change 1 ≤ ratRows a j (u t) + -ratRows a j (u (t+1)) ↔
        ((1 : ℚ) : ℝ) ≤ realRows a j (x t) + -realRows a j (x (t+1)) at aux
      rw [Rat.cast_one,← sub_eq_add_neg,← sub_eq_add_neg] at aux
      exact aux.mp (drop j hj)
  · intro rank p q e
    obtain ⟨i,hi,on,off,drop⟩ := rank _ _ (P.reach_up e)
    refine ⟨i,hi,?_,fun j hj => ?_,fun j hj => ?_⟩
    · simp only [realRows,realRhs,row_up] at on
      exact_mod_cast on
    · have g := off j hj
      simp only [realRows,realRhs,row_up] at g
      exact_mod_cast g
    · have g := drop j hj
      simp only [realRows,row_up] at g
      exact_mod_cast g

end Reachable.System
end SLC
