import SLC.Paper.RootThresholdClock

/-!
# Constructing and decoding runs of the signed-root clock

Pinning and terminal tolerances follow from the boxes at all intermediate
integer times. In a full run the two endpoints fix the columns and all
ratios exactly, independent of whether any radicands are repeated.
-/

namespace SLC.RootThreshold.Input
open AffineThreshold
noncomputable section

variable {m : ℕ} (P : Input m) (K : Type) [Field K]

def traj (z : Fin m → K) (j : ℕ) : State K m :=
  (z,fun i => column (P.a i : K) P.b j,
    fun i => z i • column (P.a i : K) P.b j,
    ((2 : K)⁻¹)^j,(j : K))

theorem traj_step (z : Fin m → K) (j : ℕ) :
    P.traj K z (j+1) = P.step K (P.traj K z j) := by
  have next (i : Fin m) : column (P.a i : K) P.b (j+1) =
      pell (P.a i : K) P.b (column (P.a i : K) P.b j) :=
    Function.iterate_succ_apply' _ _ _
  simp only [traj,step,Nat.cast_succ,pow_succ',next]
  unfold advance
  simp only [map_smul]

theorem traj_goal (z : Fin m → K) (i : Fin m) :
    P.goal K i (P.traj K z P.k) =
    let y := column (P.a i : K) P.b P.k
    let w := z i • y
    if P.sign i then w.2 - y.1 else w.1 - (P.a i : K)*y.2 := by
  unfold goal
  split <;> rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem initial {strict : Bool} {x : State K m} (h : P.Domain K strict x) (ht : time x = 0) :
    x = P.traj K x.1 0 := by
  have pinned (i j) : pin i j x = init j := by
    have a := h.pinning i j
    rw [ht,mul_zero,abs_nonpos_iff,sub_eq_zero] at a
    exact a
  have d : half x = 1 := by linarith [h.start,h.dHi]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext
    (funext fun i => ?_) (Prod.ext ?_ ?_)))
  · exact Prod.ext (pinned i 0) (pinned i 1)
  · have q := pinned i 3
    change (x.2.2.1 i).2 - x.1 i = 0 at q
    change x.2.2.1 i = (x.1 i * 0,x.1 i * 1)
    rw [mul_zero,mul_one]
    exact Prod.ext (pinned i 2) (sub_eq_zero.mp q)
  · change half x = (2 : K)⁻¹ ^ 0
    rwa [pow_zero]
  · change time x = (↑(0 : ℕ) : K)
    rwa [Nat.cast_zero]

theorem ticks {l : ℕ} {strict : Bool} {x : ℕ → State K m}
    (run : ∀ j < l, (P.runtime K strict).Edge (x j) (x (j+1))) (j : ℕ) (hj : j ≤ l) :
    time (x j) = time (x 0) + j := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [((P.edge K strict _ _).mp (run i hj)).2]
    change time (x i) + 1 = _
    rw [ih (by omega),Nat.cast_succ,add_assoc]

def Pass (strict : Bool) : Prop :=
  if strict then ((2 : K)⁻¹)^P.k ≤ P.estimate K else P.estimate K ≤ 0

theorem decode (strict : Bool) (h : (P.runtime K strict).Path (P.k+1)) : P.Pass K strict := by
  obtain ⟨x,run⟩ := h
  have step (j) (hj : j ≤ P.k) := (P.edge K strict _ _).mp (run j (by omega))
  have first := (step 0 (by omega)).1
  have last := (step P.k le_rfl).1
  have t0 : time (x 0) = 0 := by
    linarith [first.tLo,last.tHi,P.ticks K run P.k (by omega)]
  let z := (x 0).1
  have orbit (j : ℕ) (hj : j ≤ P.k) : x j = P.traj K z j := by
    induction j with
    | zero => exact P.initial K first t0
    | succ j ih =>
      rw [(step j (by omega)).2,ih (by omega),P.traj_step]
  rw [orbit _ le_rfl] at last
  have exact_z : z = P.choice K := by
    funext i
    have a := last.final i
    rw [show time (P.traj K z P.k) = (P.k : K) from rfl,sub_self,mul_zero,
      abs_nonpos_iff,P.traj_goal] at a
    exact (P.ratio_iff K i (z i)).mp a
  rw [exact_z] at last
  have test := last.test
  cases strict
  · exact test
  · change (2 : K)⁻¹ ^ P.k - ((P.k : K) - P.k) ≤ P.estimate K at test
    rwa [sub_self,sub_zero] at test

theorem make_domain (strict : Bool) (x : State K m)
    (lo : 0 ≤ time x) (hi : time x ≤ (P.k : K))
    (dlo : 0 ≤ half x) (dhi : half x ≤ 1) (ds : 1 ≤ time x + half x)
    (test : if strict then half x - ((P.k : K)-time x) ≤ P.score K x else P.score K x ≤ 0)
    (box : ∀ i, (0 ≤ x.1 i ∧ x.1 i ≤ P.b) ∧ Box (P.b : K) (x.2.1 i) ∧
      Box (P.b : K) (x.2.2.1 i))
    (pin0 : (∀ i j, pin i j x = init j) ∨ 1 ≤ time x)
    (end0 : (∀ i, P.goal K i x = 0) ∨ time x + 1 ≤ (P.k : K)) :
    P.Domain K strict x := by
  have b1 : (1 : K) ≤ P.b := by exact_mod_cast P.b_pos
  have b0 := zero_le_one.trans b1
  have b2 := le_mul_of_one_le_right b0 b1
  refine ⟨lo,hi,dlo,dhi,ds,test,?_,?_,?_⟩
  · intro i j
    obtain ⟨z,⟨yp,yq,yr,ys⟩,⟨wp,wq,wr,ws⟩⟩ := box i
    fin_cases j
    · exact z
    · exact ⟨yp,yq⟩
    · exact ⟨yr,ys⟩
    · exact ⟨wp,wq⟩
    · exact ⟨wr,ws⟩
  · intro i j
    rcases pin0 with eq|le
    · rw [eq,sub_self,abs_zero]
      exact mul_nonneg b0 lo
    apply le_trans _ (le_mul_of_one_le_right b0 le)
    obtain ⟨⟨zp,zq⟩,⟨yp,yq,yr,ys⟩,⟨wp,wq,wr,ws⟩⟩ := box i
    rw [abs_le]
    fin_cases j
    · change _ ≤ (x.2.1 i).1 - 0 ∧ (x.2.1 i).1 - 0 ≤ _
      constructor <;> linarith
    · change _ ≤ (x.2.1 i).2 - 1 ∧ (x.2.1 i).2 - 1 ≤ _
      constructor <;> linarith
    · change _ ≤ (x.2.2.1 i).1 - 0 ∧ (x.2.2.1 i).1 - 0 ≤ _
      constructor <;> linarith
    · change _ ≤ (x.2.2.1 i).2 - x.1 i - 0 ∧ (x.2.2.1 i).2 - x.1 i - 0 ≤ _
      constructor <;> linarith
  · intro i
    rcases end0 with eq|le
    · rw [eq,abs_zero]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hi)
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
    obtain ⟨_,⟨yp,yq,yr,ys⟩,⟨wp,wq,wr,ws⟩⟩ := box i
    unfold goal
    split
    · change |(x.2.2.1 i).2 - (x.2.1 i).1| ≤ _
      rw [abs_le]
      constructor <;> linarith
    · change |(x.2.2.1 i).1 - (P.a i : K) * (x.2.1 i).2| ≤ _
      have pa : (P.a i : K) ≤ P.b := Nat.cast_le.mpr (P.a_lt i).le
      have pl := mul_nonneg (Nat.cast_nonneg (α := K) (P.a i)) yr
      have pu := mul_le_mul pa ys yr b0
      rw [abs_le]
      constructor <;> linarith

end
end SLC.RootThreshold.Input
