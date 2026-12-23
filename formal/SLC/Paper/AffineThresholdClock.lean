import SLC.Paper.AffineThreshold

/-!
# Two affine clocks

On a run of length k+1 the time variable starts at zero. This forces
the scale to start at one. Setting its multiplier to zero implements
the displacement impulse, while setting it to one preserves ordinary
paths. Both clocks support the dummy k-step run even for empty inputs.
-/

namespace SLC.AffineThreshold.Loop

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]

def fstL : X × K →ₗ[K] X where
  toFun z := z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndL : X × K →ₗ[K] K where
  toFun z := z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : Loop K X I) (e : Coordinates K X J)

def homogenizedGuard (i : I) : X × K →ₗ[K] K :=
  (P.G i).comp fstL - P.b i • sndL

def homogeneous : X × K →ₗ[K] X where
  toFun z := P.F z.1 + z.2 • P.u
  map_add' x y := by
    change P.F (x.1 + y.1) + (x.2 + y.2) • P.u = _
    rw [map_add,add_smul,add_add_add_comm]
  map_smul' a x := by
    change P.F (a • x.1) + (a * x.2) • P.u = a • (P.F x.1 + x.2 • P.u)
    rw [map_smul,smul_add,mul_smul]

def clock (k : ℕ) (δ : K) : Loop K ((X × K) × K) (I ⊕ (Bool × Bool)) where
  G
    | .inl i => (P.homogenizedGuard i).comp fstL
    | .inr (false,false) => sndL
    | .inr (false,true) => -sndL
    | .inr (true,false) => sndL + sndL.comp fstL
    | .inr (true,true) => sndL - sndL.comp fstL
  b
    | .inl _ => 0
    | .inr (false,false) => 0
    | .inr (false,true) => -(k : K)
    | .inr (true,false) => 1
    | .inr (true,true) => -1
  F :=
    { toFun := fun z => ((P.homogeneous z.1, δ * z.1.2),z.2)
      map_add' := by
        intro x y
        change ((P.homogeneous (x.1 + y.1), δ * (x.1.2 + y.1.2)),x.2 + y.2) = _
        rw [map_add,mul_add]
        rfl
      map_smul' := by
        intro a x
        change ((P.homogeneous (a • x.1), δ * (a * x.1.2)),a * x.2) = _
        rw [map_smul,mul_left_comm δ]
        rfl }
  u := ((0,0),1)

def toTime (k : ℕ) := P.diff.clock k 0

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem clock_edge (k : ℕ) (δ : K) (z w : (X × K) × K) :
    (P.clock k δ).Edge z w ↔
    0 ≤ z.2 ∧ z.2 ≤ (k : K) ∧ 1 ≤ z.2 + z.1.2 ∧ -1 ≤ z.2 - z.1.2 ∧
    P.Scaled z.1.2 z.1.1 w.1.1 ∧ w.1.2 = δ * z.1.2 ∧ w.2 = z.2 + 1 := by
  rw [edge_iff]
  change ((∀ i, (P.clock k δ).b i ≤ (P.clock k δ).G i z) ∧
    w = ((P.F z.1.1 + z.1.2 • P.u + 0, δ * z.1.2 + 0),z.2 + 1)) ↔ _
  rw [Prod.ext_iff,Prod.ext_iff]
  simp only [add_zero]
  constructor
  · rintro ⟨g,⟨f,a⟩,t⟩
    refine ⟨g (.inr (false,false)),neg_le_neg_iff.mp (g (.inr (false,true))),
      g (.inr (true,false)),g (.inr (true,true)),⟨?_,f⟩,a,t⟩
    intro i
    rw [mul_comm]
    exact sub_nonneg.mp (g (.inl i))
  · rintro ⟨lo,hi,l,r,⟨g,f⟩,a,t⟩
    refine ⟨?_,⟨f,a⟩,t⟩
    rintro (i|⟨_|_,_|_⟩)
    · exact sub_nonneg.mpr ((mul_comm (P.b i) z.1.2).le.trans (g i))
    · exact lo
    · exact neg_le_neg hi
    · exact l
    · exact r

theorem time_ticks {k : ℕ} {δ : K} {z : ℕ → (X × K) × K} {l : ℕ}
    (run : ∀ j < l, (P.clock k δ).Edge (z j) (z (j+1))) :
    ∀ j ≤ l, (z j).2 = (z 0).2 + j := by
  intro j
  induction j with
  | zero => simp
  | succ i ih =>
    intro hi
    rw [((P.clock_edge k δ _ _).mp (run i hi)).2.2.2.2.2.2,
      ih (by omega),Nat.cast_succ,add_assoc]

theorem clock_gap (k : ℕ) (δ : K) : (P.clock k δ).TimeGap k := by
  constructor
  · refine ⟨fun j => ((0,0),(j : K)+1),?_⟩
    intro j hj
    have hi : (j : K)+1 ≤ k := by exact_mod_cast hj
    have hp : 0 ≤ (j : K) := Nat.cast_nonneg _
    rw [P.clock_edge]
    refine ⟨by dsimp; linarith,hi,by dsimp; linarith,by dsimp; linarith,?_,?_,?_⟩
    · simp [Scaled]
    · exact (mul_zero _).symm
    · simp
  · rintro ⟨z,run⟩
    have lo := ((P.clock_edge k δ _ _).mp (run 0 (by omega))).1
    have hi := ((P.clock_edge k δ _ _).mp (run (k+1) (by omega))).2.1
    rw [P.time_ticks run _ (by omega),Nat.cast_succ] at hi
    linarith

theorem clock_full (k : ℕ) (δ : K) (hδ : δ = 0 ∨ δ = 1) :
    (P.clock k δ).Path (k+1) ↔
      ∃ x : ℕ → X, ∀ j ≤ k, P.Scaled (δ^j) (x j) (x (j+1)) := by
  constructor
  · rintro ⟨z,run⟩
    have first := (P.clock_edge k δ _ _).mp (run 0 (by omega))
    have top := ((P.clock_edge k δ _ _).mp (run k (by omega))).2.1
    rw [P.time_ticks run _ (by omega)] at top
    have init : (z 0).1.2 = 1 := by linarith [first.1,first.2.2.1,first.2.2.2.1]
    have scales : ∀ j ≤ k, (z j).1.2 = δ^j := by
      intro j
      induction j with
      | zero => intro _; simpa only [pow_zero] using init
      | succ i ih =>
        intro hi
        rw [((P.clock_edge k δ _ _).mp (run i (by omega))).2.2.2.2.2.1,
          ih (by omega),pow_succ']
    refine ⟨fun j => (z j).1.1,?_⟩
    intro j hj
    rw [← scales j hj]
    exact ((P.clock_edge k δ _ _).mp (run j (by omega))).2.2.2.2.1
  · rintro ⟨x,walk⟩
    refine ⟨fun j => ((x j,δ^j),(j : K)),?_⟩
    intro j hj
    rw [P.clock_edge]
    refine ⟨Nat.cast_nonneg _,by dsimp; exact_mod_cast Nat.le_of_lt_succ hj,
      ?_,?_,walk j (by omega),pow_succ' _ _,Nat.cast_succ _⟩
    all_goals
      change _ ≤ _
      have hp : 0 ≤ (j : K) := Nat.cast_nonneg _
      cases j with
      | zero => simp
      | succ i =>
        rcases hδ with rfl|rfl
        all_goals
          simp only [pow_succ,mul_zero,one_pow,mul_one,Nat.cast_succ]
          linarith [show 0 ≤ (i : K) from Nat.cast_nonneg _]

theorem clock_preserves (k : ℕ) : (P.clock k 1).Time k ↔ P.Time k := by
  rw [Time,clock_full _ _ _ (Or.inr rfl),Time,Path]
  simp only [one_pow,Nat.lt_succ_iff,Edge]

include e in
theorem toTime_iff [Fintype I] [Fintype J] {k : ℕ} (hk : 1 ≤ k) :
    (P.toTime k).Time k ↔ P.Depth k := by
  rw [toTime,Time,clock_full _ _ _ (Or.inl rfl),P.depth_iff e hk]

theorem toTime_gap (k : ℕ) : (P.toTime k).TimeGap k :=
  P.diff.clock_gap k 0

end SLC.AffineThreshold.Loop
