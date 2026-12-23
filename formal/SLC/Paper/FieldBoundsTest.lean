import SLC.Paper.FieldBoundsCore

/-!
# One integer challenge per rational counterexample

The state denominator scales the constant term. Both denominators scale
the unit decrease. The test compares integers, even on equality faces.
-/

namespace SLC.FieldBounds
open Chain Transfer Reachable Coding
open ReachableBounds (Instance Candidate denom denom_pos)

def value (d A b q i x : ℕ) : ℤ :=
  entry b i * ((q : ℤ)+1) + evalDot d (pick A i) x

def phase (d A b N q x y i : ℕ) : Prop :=
  0 ≤ value d A b q i x ∧
  (∀ j < i, value d A b q j x ≤ 0) ∧
  ∀ j < i+1, ((N : ℤ)+1)*((q : ℤ)+1) + value d A b q j y ≤ value d A b q j x

def prefixTest (z : Instance) (k : ℕ) (c : Candidate) (j q w : ℕ) : Prop :=
  (initial z q (pick w 0) ∧
    ∀ i < j+1, holds z.1 q (pick w i) (pick w (i+1))) →
  ∃ i < k+1, phase z.1.1 c.1 c.2.1 c.2.2 q (pick w j) (pick w (j+1)) i

def Verified (z : Instance) (k : ℕ) (c : Candidate) : Prop :=
  Rank (data z).reach (k+1) (ratRows (slope z.1.1 c)) (intercept c)

def VerifiedReal (z : Instance) (k : ℕ) (c : Candidate) : Prop :=
  Rank (data z).real.reach (k+1) (realRows (slope z.1.1 c)) (realRhs (intercept c))

theorem fields (z : Instance) (k : ℕ) (c : Candidate) :
    Verified z k c ↔ VerifiedReal z k c :=
  (data z).rank_iff _ _ _

def eval (d : ℕ) (c : Candidate) (i : ℕ) (x : State d ℚ) : ℚ :=
  ratRows (slope d c) i x + intercept c i

theorem eval_num (d : ℕ) (c : Candidate) (q i x : ℕ) :
    eval d c i (point d q x) =
    (value d c.1 c.2.1 q i x : ℚ) / (denom c.2.2 * denom q) := by
  have e : row (slope d c i) (point d q x) =
      row (fun j => (vec d (pick c.1 i) j : ℚ)) (point d q x) / denom c.2.2 := by
    simp only [slope,row_apply]
    rw [show point d c.2.2 (pick c.1 i) =
      (fun j => (vec d (pick c.1 i) j : ℚ) / denom c.2.2) from rfl]
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,Finset.sum_mul]
  unfold eval ratRows
  rw [e,dot_eq]
  simp only [value,intercept,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one]
  have eq : (q : ℚ)+1 = denom q := rfl
  rw [eq]
  have h := (denom_pos q).ne'
  have g := (denom_pos c.2.2).ne'
  field_simp
  ring

theorem phase_iff (d k : ℕ) (c : Candidate) (q x y : ℕ) :
    (∃ i < k+1, phase d c.1 c.2.1 c.2.2 q x y i) ↔
      ∃ i < k+1, 0 ≤ eval d c i (point d q x) ∧
        (∀ j < i, eval d c j (point d q x) ≤ 0) ∧
        ∀ j ≤ i, 1 ≤ ratRows (slope d c) j (point d q x) -
          ratRows (slope d c) j (point d q y) := by
  have diff (j) : ratRows (slope d c) j (point d q x) - ratRows (slope d c) j (point d q y) =
      eval d c j (point d q x) - eval d c j (point d q y) := by
    unfold eval
    rw [add_sub_add_right_eq_sub]
  have pos := mul_pos (denom_pos c.2.2) (denom_pos q)
  simp only [phase,diff,eval_num,← sub_div,le_div_iff₀ pos,div_le_iff₀ pos,
    zero_mul,one_mul,le_sub_iff_add_le,Nat.lt_succ_iff]
  simp only [denom,← Int.cast_natCast (R := ℚ),← Int.cast_one (R := ℚ),
    ← Int.cast_zero (R := ℚ),← Int.cast_add,← Int.cast_mul,Int.cast_le]

theorem verified_iff (z : Instance) (k : ℕ) (c : Candidate) :
    Verified z k c ↔ ∀ j q w, prefixTest z k c j q w := by
  simp only [prefixTest,initial_iff,holds_iff z,phase_iff,eval]
  constructor
  · rintro h j q w ⟨init,steps⟩
    exact h _ _ (((data z).reach_iff _ _).mpr
      ⟨j,fun i => point _ q (pick w i),((data z).prefix_iff _ _).mpr ⟨init,steps⟩,rfl,rfl⟩)
  · intro h x y e
    obtain ⟨j,u,p,rfl,rfl⟩ := ((data z).reach_iff _ _).mp e
    obtain ⟨init,steps⟩ := ((data z).prefix_iff _ _).mp p
    obtain ⟨q,w,read⟩ := prefix_code u (j+2)
    specialize h j q w
    rw [read _ (by omega),read j (by omega),read (j+1) (by omega)] at h
    apply h
    refine ⟨init,fun i hi => ?_⟩
    rw [read _ (by omega),read _ (by omega)]
    exact steps i hi

end SLC.FieldBounds

