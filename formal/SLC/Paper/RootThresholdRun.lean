import SLC.Paper.RootThresholdDecode

/-!
# Both sign reductions, including the one-step promises

A full run uses the two true column ratios for the chosen signs. The
auxiliary run starts one tick later and has zero data. Lifting the same
polyhedra gives the two corresponding depth instances.
-/

namespace SLC.RootThreshold.Input
open AffineThreshold
noncomputable section
variable {m : ℕ} (P : Input m) (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem traj_box (i : Fin m) (j : ℕ) :
    Box (P.b : K) ((P.traj K (P.choice K) j).2.1 i) ∧
    Box (P.b : K) ((P.traj K (P.choice K) j).2.2.1 i) := by
  have b1 : (1 : K) ≤ P.b := by exact_mod_cast P.b_pos
  have b0 := zero_le_one.trans b1
  have ha : (1 : K) ≤ P.a i := by exact_mod_cast P.pos i
  have hb : (P.a i : K) < P.b := Nat.cast_lt.mpr (P.a_lt i)
  induction j with
  | zero =>
    obtain ⟨lo,hi⟩ := P.choice_box K i
    change Box (P.b : K) (0,1) ∧ Box (P.b : K) (P.choice K i * 0,P.choice K i * 1)
    rw [mul_zero,mul_one]
    exact ⟨⟨le_rfl,b0,zero_le_one,b1⟩,le_rfl,b0,lo,hi⟩
  | succ j ih =>
    rw [P.traj_step]
    exact ⟨pell_box ha hb ih.1,pell_box ha hb ih.2⟩

theorem encode (strict : Bool) (pass : P.Pass K strict) :
    (P.runtime K strict).Path (P.k+1) := by
  refine ⟨P.traj K (P.choice K),fun j hj => ?_⟩
  rw [P.edge]
  have jp : (0 : K) ≤ j := Nat.cast_nonneg j
  have jle : (j : K) ≤ P.k := by exact_mod_cast Nat.le_of_lt_succ hj
  have dp : (0 : K) < (2 : K)⁻¹ ^ j := by positivity
  have du : (2 : K)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity)
    ((inv_le_one₀ (by norm_num : (0 : K) < 2)).mpr (by norm_num))
  have start : (1 : K) ≤ j + (2 : K)⁻¹ ^ j := by
    cases j with
    | zero => simp
    | succ j =>
      have : (1 : K) ≤ ↑(j+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
      linarith
  refine ⟨P.make_domain K strict _ jp jle dp.le du start ?_
    (fun i => ⟨P.choice_box K i,P.traj_box K i j⟩) ?_ ?_,P.traj_step K _ j⟩
  · cases strict
    · exact pass
    · change ((2 : K)⁻¹)^P.k ≤ P.estimate K at pass
      change (2 : K)⁻¹^j - ((P.k : K)-j) ≤ P.estimate K
      by_cases eq : j = P.k
      · rw [eq,sub_self,sub_zero]
        exact pass
      · have earlier : (j : K)+1 ≤ P.k := by exact_mod_cast (show j+1 ≤ P.k by omega)
        have : 0 < ((2 : K)⁻¹)^P.k := by positivity
        linarith
  · cases j with
    | zero =>
      left
      intro i l
      fin_cases l
      · rfl
      · rfl
      · exact mul_zero _
      · change P.choice K i * 1 - P.choice K i = 0
        rw [mul_one,sub_self]
    | succ j =>
      right
      change (1 : K) ≤ ↑(j+1 : ℕ)
      exact_mod_cast Nat.succ_pos _
  · by_cases eq : j = P.k
    · left
      intro i
      rw [eq,P.traj_goal]
      exact (P.ratio_iff K i _).mpr rfl
    · right
      change (j : K)+1 ≤ P.k
      exact_mod_cast (show j+1 ≤ P.k by omega)

theorem gap (strict : Bool) : (P.runtime K strict).TimeGap P.k := by
  constructor
  · let x (j : ℕ) : State K m := (0,0,0,0,(j : K)+1)
    refine ⟨x,fun j hj => ?_⟩
    rw [P.edge]
    have jp : (0 : K) ≤ j := Nat.cast_nonneg j
    have jle : (j : K)+1 ≤ P.k := by exact_mod_cast hj
    have lo : 1 ≤ time (x j) := le_add_of_nonneg_left jp
    have d : half (x j) = 0 := rfl
    have hi : time (x j) ≤ P.k := jle
    refine ⟨P.make_domain K strict _ (zero_le_one.trans lo) hi le_rfl zero_le_one
      (by rw [d,add_zero]; exact lo) ?_ ?_ (.inr lo) (.inl ?_),?_⟩
    · have score0 : P.score K (x j) = 0 := by
        change (∑ i, value (P.sign i) (0 : K)) = 0
        simp [value]
      rw [score0,d]
      split <;> linarith
    · intro i
      have b0 := Nat.cast_nonneg (α := K) P.b
      exact ⟨⟨le_rfl,b0⟩,⟨le_rfl,b0,le_rfl,b0⟩,le_rfl,b0,le_rfl,b0⟩
    · intro i
      unfold goal
      split
      · exact sub_self _
      · change (0 : K) - P.a i * 0 = 0
        rw [mul_zero,sub_self]
    · have act : P.advance K 0 = 0 := funext fun i => map_zero (pell (P.a i : K) P.b)
      simp only [x,step,act,mul_zero,Nat.cast_succ]
  · rintro ⟨x,run⟩
    have dom (j) (hj : j < P.k+1+1) := ((P.edge K strict _ _).mp (run j hj)).1
    have low := (dom 0 (by omega)).tLo
    have high := (dom (P.k+1) (by omega)).tHi
    rw [P.ticks K run _ (by omega),Nat.cast_succ] at high
    linarith

theorem threshold (strict : Bool) :
    let condition := if strict then P.total ≤ 0 else 0 < P.total
    ((P.runtime K strict).Time P.k ↔ condition) ∧
    ((P.depth K strict).Depth P.k ↔ condition) ∧
    (P.runtime K strict).TimeGap P.k ∧ (P.depth K strict).DepthGap P.k := by
  intro condition
  have full : (P.runtime K strict).Path (P.k+1) ↔ P.Pass K strict :=
    ⟨P.decode K strict,P.encode K strict⟩
  have time : (P.runtime K strict).Time P.k ↔ condition := by
    rw [Loop.Time,full,Pass]
    unfold condition
    cases strict
    · simp only [Bool.false_eq_true,↓reduceIte,(P.compare K).1,not_le]
    · simp only [↓reduceIte,(P.compare K).2,not_lt]
  have gap := P.gap K strict
  exact ⟨time,((P.runtime K strict).lift_iff (coord K m) P.k_pos).trans time,gap,
    (P.runtime K strict).lift_gap (coord K m) gap⟩

theorem theorem54 :
    ((P.runtime K false).Time P.k ↔ 0 < P.total) ∧
    ((P.runtime K true).Time P.k ↔ P.total ≤ 0) ∧
    ((P.depth K false).Depth P.k ↔ 0 < P.total) ∧
    ((P.depth K true).Depth P.k ↔ P.total ≤ 0) ∧
    ∀ s, (P.runtime K s).TimeGap P.k ∧ (P.depth K s).DepthGap P.k :=
  ⟨(P.threshold K false).1,(P.threshold K true).1,
    (P.threshold K false).2.1,(P.threshold K true).2.1,fun s => (P.threshold K s).2.2⟩

end
end SLC.RootThreshold.Input
