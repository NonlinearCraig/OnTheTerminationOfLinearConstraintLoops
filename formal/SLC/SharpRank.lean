import SLC.SharpCore

/-!
# Explicit rational coefficients at the sharp depth

Take k+1 phases and spacing r between successive slopes. Choosing
C = 1 + (a−1)r and C b = (k+1) r gives the decrement bound at once.
The same rational numbers work over both fields.
-/

namespace SLC.Sharp

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def component (k : ℕ) (C r : K) (j : ℕ) : (K × K) →ₗ[K] K :=
  form C (-((k : K) - j) * r)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem component_apply (k : ℕ) (C r : K) (j : ℕ) (x : K × K) :
    component k C r j x = C*x.1 + (-((k : K)-j) * r)*x.2 := rfl

theorem explicit {a b C r : K} {k : ℕ} (ha : 1 ≤ a) (hr : 0 ≤ r)
    (hc : C = 1 + (a-1)*r) (hs : C*b = ((k : K)+1)*r) :
    Chain.Rank (Step a b) (k+1) (component k C r) (fun _ => 0) := by
  classical
  rintro x _ ⟨⟨hy,hx,hb⟩,rfl⟩
  have cpos : 0 ≤ C := by rw [hc]; exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ha) hr)
  let Good (i : ℕ) := 0 ≤ component k C r i x
  have last : Good k := by simpa [Good,component_apply] using mul_nonneg cpos hx
  have ex : ∃ i, Good i := ⟨_,last⟩
  let i := Nat.find ex
  have stop : Good i := Nat.find_spec ex
  have before (j : ℕ) (hj : j < i) : component k C r j x ≤ 0 :=
    le_of_not_ge (Nat.find_min ex hj)
  have bound (j : ℕ) (hj : j ≤ i) : component k C r j x ≤ r*x.2 := by
    cases j with
    | zero =>
      have l := mul_le_mul_of_nonneg_left hb cpos
      rw [← mul_assoc,hs] at l
      rw [component_apply]
      push_cast
      linarith only [l]
    | succ j =>
      have off := before j hj
      rw [component_apply] at off ⊢
      push_cast
      linarith only [off]
  simp only [add_zero]
  refine ⟨i,Nat.lt_succ_of_le (Nat.find_min' ex last),stop,before,fun j hj => ?_⟩
  have decrease : component k C r j x - component k C r j (advance a x) =
      C*x.2 - (a-1)*component k C r j x := by
    simp only [component_apply,advance]
    ring
  rw [decrease]
  have le := mul_le_mul_of_nonneg_left (bound j hj) (sub_nonneg.mpr ha)
  linarith only [hy,le,congrArg (fun t => t*x.2) hc]

/-- The tuple is explicitly a pair of sequences of rational coefficients.
Both affine intercepts and the difference between the two interpretations
of the coefficients are zero. -/
def SharedRank (a b : ℚ) (d : ℕ) : Prop :=
  ∃ u v : ℕ → ℚ,
    Chain.Rank (Step a b) d (fun j => form (u j) (v j)) (fun _ => 0) ∧
    Chain.Rank (Step (a : ℝ) (b : ℝ)) d (fun j => form (u j : ℝ) (v j : ℝ)) (fun _ => 0)

theorem shared_rank {a b : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    SharedRank a b d ↔ ⌊(a-1)*b⌋₊ + 1 ≤ d := by
  constructor
  · rintro ⟨u,v,h,_⟩
    exact ((fields ha hb).1 d).mp ⟨_,_,h⟩
  · intro h
    cases d with
    | zero => omega
    | succ k =>
      have hgap : (a-1)*b < (k : ℚ)+1 :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h)
      let r := b / ((k : ℚ) + 1 - (a-1)*b)
      let C := 1 + (a-1)*r
      have hr : 0 ≤ r := div_nonneg hb (sub_nonneg.mpr hgap.le)
      have hc : C = 1 + (a-1)*r := rfl
      have hs : C*b = ((k : ℚ)+1)*r := by
        have eq : r * ((k : ℚ) + 1 - (a-1)*b) = b := div_mul_cancel₀ _ (sub_pos.mpr hgap).ne'
        rw [hc]
        linarith only [eq]
      refine ⟨fun _ => C,fun j => -((k : ℚ)-j)*r,explicit ha hr hc hs,?_⟩
      have f := explicit (k := k) (a := (a : ℝ)) (b := (b : ℝ))
        (C := (C : ℝ)) (r := (r : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hr) (by exact_mod_cast hc) (by exact_mod_cast hs)
      unfold component at f
      simpa only [Rat.cast_mul,Rat.cast_neg,Rat.cast_sub,Rat.cast_natCast] using f

end SLC.Sharp
