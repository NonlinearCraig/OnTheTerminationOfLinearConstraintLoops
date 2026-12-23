import SLC.Paper.AffineThresholdClock

/-!
# Conic scale update

The difference update of the lifted loop preserves its last coordinate,
so all displacement blocks can be divided by the same positive scale.
Clipping by the constant-scale clock first gives the depth promise even
when there are no input transitions.
-/

namespace SLC.AffineThreshold.Loop

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]
variable (P : Loop K X I) (e : Coordinates K X J)

def lift : Loop K (X × K) (Option I) where
  G
    | none => sndL
    | some i => P.homogenizedGuard i
  b
    | none => 1
    | some _ => 0
  F :=
    { toFun := fun z => z + (P.homogeneous z,z.2)
      map_add' := by
        intro x y
        change x + y + (P.homogeneous (x + y),x.2+y.2) = _
        rw [map_add,add_add_add_comm x (P.homogeneous x,x.2)]
        rfl
      map_smul' := by
        intro a x
        change a • x + (P.homogeneous (a • x),a*x.2) = a • (x + (P.homogeneous x,x.2))
        rw [map_smul,smul_add]
        rfl }
  u := 0

def toDepth (k : ℕ) := (P.clock k 1).lift

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem lift_diff (s : K) (z w : X × K) :
    P.lift.diff.Scaled s z w ↔
    s ≤ z.2 ∧ P.Scaled z.2 z.1 w.1 ∧ w.2 = z.2 := by
  change ((∀ i, s * P.lift.b i ≤ P.lift.G i z) ∧
    w = z + (P.F z.1 + z.2 • P.u,z.2) - z + s • (0 : X × K)) ↔ _
  rw [smul_zero,add_zero,add_sub_cancel_left,Prod.ext_iff]
  constructor
  · rintro ⟨g,f,h⟩
    refine ⟨?_,⟨?_,f⟩,h⟩
    · exact (mul_one s).symm.le.trans (g none)
    · intro i
      rw [mul_comm]
      exact sub_nonneg.mp ((mul_zero s).symm.le.trans (g (some i)))
  · rintro ⟨h,⟨g,f⟩,h'⟩
    refine ⟨?_,f,h'⟩
    rintro (_|i)
    · exact (mul_one s).le.trans h
    · exact (mul_zero s).le.trans (sub_nonneg.mpr ((mul_comm _ _).le.trans (g i)))

theorem unscale {a : K} {x y : X} (h : 0 < a) (step : P.Scaled a x y) :
    P.Edge (a⁻¹ • x) (a⁻¹ • y) := by
  obtain ⟨g,f⟩ := step
  rw [edge_iff,f,smul_add,map_smul,inv_smul_smul₀ h.ne']
  refine ⟨fun i => ?_,rfl⟩
  rw [map_smul,smul_eq_mul,le_inv_mul_iff₀ h]
  exact g i

theorem lift_walk (k : ℕ) :
    (∃ z : ℕ → X × K, ∀ j ≤ k, P.lift.diff.Scaled (0^j) (z j) (z (j+1))) ↔
      P.Path (k+1) := by
  constructor
  · rintro ⟨z,walk⟩
    have scale : 0 < (z 0).2 := lt_of_lt_of_le (by simp : (0 : K) < 0^0)
      ((P.lift_diff _ _ _).mp (walk 0 (Nat.zero_le _))).1
    have same : ∀ j ≤ k, (z j).2 = (z 0).2 := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro h
        exact (((P.lift_diff _ _ _).mp (walk j (by omega))).2.2).trans (ih (by omega))
    refine ⟨fun j => (z 0).2⁻¹ • (z j).1,?_⟩
    intro j hj
    apply P.unscale scale
    rw [← same j (by omega)]
    exact ((P.lift_diff _ _ _).mp (walk j (by omega))).2.1
  · rintro ⟨x,walk⟩
    refine ⟨fun j => (x j,1),?_⟩
    intro j hj
    rw [P.lift_diff]
    refine ⟨?_,walk j (by omega),rfl⟩
    cases j <;> simp

include e in
theorem lift_iff [Fintype I] [Fintype J] {k : ℕ} (hk : 1 ≤ k) :
    P.lift.Depth k ↔ P.Time k := by
  rw [P.lift.depth_iff e.extend hk,P.lift_walk,Time]

include e in
theorem toDepth_iff [Fintype I] [Fintype J] {k : ℕ} (hk : 1 ≤ k) :
    (P.toDepth k).Depth k ↔ P.Time k := by
  rw [toDepth,lift_iff _ e.extend.extend hk,P.clock_preserves]

include e in
theorem lift_gap [Fintype I] [Fintype J] {k : ℕ} (h : P.TimeGap k) :
    P.lift.DepthGap k := by
  refine ⟨(P.lift_iff e (Nat.succ_pos k)).mpr h.2,?_⟩
  intro j hj jk d
  obtain ⟨x,path⟩ := h.1
  exact (P.lift_iff e hj).mp d ⟨x,fun t ht => path t (by omega)⟩

include e in
theorem toDepth_gap [Fintype I] [Fintype J] (k : ℕ) :
    (P.toDepth k).DepthGap k :=
  (P.clock k 1).lift_gap e.extend.extend (P.clock_gap k 1)

include e in
/-- The two threshold equivalences and both promises at positive k.
No nonemptiness hypothesis is needed. -/
theorem theorem50 [Fintype I] [Fintype J] {k : ℕ} (hk : 1 ≤ k) :
    ((P.toTime k).Time k ↔ P.Depth k) ∧ (P.toTime k).TimeGap k ∧
    ((P.toDepth k).Depth k ↔ P.Time k) ∧ (P.toDepth k).DepthGap k :=
  ⟨P.toTime_iff e hk,P.toTime_gap k,P.toDepth_iff e hk,P.toDepth_gap e k⟩

end SLC.AffineThreshold.Loop
