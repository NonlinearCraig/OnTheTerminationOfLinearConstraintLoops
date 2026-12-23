import SLC.Sharp

/-!
# Theorem 37, unbounded runtime with depth M + 2 over a field

The ten integer rows implement the three-variable slack construction
with K = 1. A displacement chain gives the lower bound and an explicit
integer tuple gives the upper bound over any linearly ordered field.
-/

namespace SLC.SpectrumFields.Slack

abbrev Point (K : Type) := Fin 3 → K

def A (M : ℕ) : Fin 10 → Point ℤ :=
  ![![0,1,0], ![0,0,1], ![1,0,0], ![-1,M,1],
    ![2,-1,0], ![-2,1,0], ![0,2,0], ![0,-2,0], ![0,0,1], ![0,0,-1]]

def B : Fin 10 → Point ℤ :=
  ![0,0,0,0,![-1,0,0], ![1,0,0], ![0,-1,0], ![0,1,0], ![0,0,-1], ![0,0,1]]

def rhs : Fin 10 → ℤ := ![1,0,0,0,0,0,0,0,0,0]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def rows (C : Fin 10 → Point ℤ) (i : Fin 10) : Point K →ₗ[K] K :=
  Chain.row (fun j => (C i j : K))

def Step (M : ℕ) : Point K → Point K → Prop :=
  Chain.Edge (rows (A M)) (rows B) (fun i => (rhs i : K))

def guard (M : ℕ) (h : K) (x : Point K) : Prop :=
  h ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 0 ∧ x 0 ≤ (M:K)*x 1 + x 2

def advance (x : Point K) : Point K := ![2*x 0 - x 1, 2*x 1, x 2]

theorem edge_iff (M : ℕ) (h : K) (x y : Point K) :
    Chain.Edge (rows (A M)) (rows B) (fun i => h * (rhs i : K)) x y ↔
    guard M h x ∧ y = advance x := by
  simp [Chain.Edge,rows,Chain.row_apply,Fin.forall_fin_succ,Fin.sum_univ_succ,
    A,B,rhs,guard,advance,funext_iff]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,i,j,k⟩
    exact ⟨⟨a,b,c,by linarith only [d]⟩,by linarith only [e,f],le_antisymm g i,
      le_antisymm j k⟩
  · rintro ⟨⟨a,b,c,d⟩,e,g,j⟩
    exact ⟨a,b,c,by linarith only [d],by linarith only [e],by linarith only [e],
      g.le,g.ge,j.le,j.ge⟩

theorem step_iff (M : ℕ) (x y : Point K) :
    Step M x y ↔ guard M 1 x ∧ y = advance x := by
  simpa only [Step,one_mul] using edge_iff M 1 x y

theorem deterministic (M : ℕ) {x y z : Point K} (hy : Step M x y) (hz : Step M x z) :
    y = z := ((step_iff _ _ _).mp hy).2.trans ((step_iff _ _ _).mp hz).2.symm

private theorem block (M : ℕ) (h : K) (x y : Point K) :
    (∀ i, h * (rhs i : K) ≤ rows (A M) i x + rows B i x + rows B i y) ↔
    guard M h x ∧ y = ![x 0 - x 1, x 1, 0] := by
  have eq : (∀ i, h * (rhs i : K) ≤ rows (A M) i x + rows B i x + rows B i y) ↔
      Chain.Edge (rows (A M)) (rows B) (fun i => h * (rhs i : K)) x (x+y) := by
    simp only [Chain.Edge,map_add,add_assoc]
  rw [eq,edge_iff]
  apply and_congr_right
  intro _
  rw [eq_comm,← sub_eq_iff_eq_add',eq_comm]
  have diff : advance x - x = ![x 0 - x 1, x 1, 0] := by
    simp [advance,funext_iff,Fin.forall_fin_succ]
    constructor <;> ring
  rw [diff]

/-- All M+1 homogeneous sources are legal, starting with (M,1,0). -/
theorem chain (M k : ℕ) (hk : k ≤ M+1) :
    Chain.Displacements (rows (K := K) (A M)) (rows B) (fun i => (rhs i : K)) k := by
  let x : Point K := ![(M:K)+1,1,1]
  let y : ℕ → Point K := fun i => ![(M:K)-i,1,0]
  refine ⟨x,y,?_,fun j hj => ?_⟩
  · have f := (block M (1:K) x (y 0)).mpr (by
      simp [x,y,guard,add_nonneg (Nat.cast_nonneg (α := K) M) zero_le_one])
    simpa only [one_mul] using f
  · have le : (j:K) ≤ M := Nat.cast_le.mpr (by omega)
    have f := (block M (0:K) (y j) (y (j+1))).mpr (by
      simp [guard,y,sub_nonneg.mpr le,sub_le_self _ (Nat.cast_nonneg (α := K) j),
        ← sub_sub])
    simpa only [zero_mul] using f

def phase (M : ℕ) : ℕ → Point K →ₗ[K] K
  | 0 => Chain.row ![0,-1,2]
  | j+1 => Chain.row ![2*(M:K)+2,-((M:K)-j)*(2*(M:K)+1),0]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem first (M : ℕ) (x : Point K) : phase M 0 x = 2*x 2 - x 1 := by
  simp [phase,Chain.row_apply,Fin.sum_univ_succ]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem later (M j : ℕ) (x : Point K) : phase M (j+1) x =
    Sharp.component M (2*(M:K)+2) (2*(M:K)+1) j (x 0,x 1) := by
  simp [phase,Chain.row_apply,Fin.sum_univ_succ,Sharp.component_apply]

/-- The first phase 2s−y always decreases. When it is negative the
two-coordinate guard holds with b = M+1/2, giving another M+1 phases. -/
theorem upper (M k : ℕ) (hk : M+2 ≤ k) :
    Chain.Rank (Step (K := K) M) k (phase M) (fun _ => 0) := by
  intro x z he
  obtain ⟨⟨hy,_,hx,hb⟩,rfl⟩ := (step_iff _ _ _).mp he
  have drop : 1 ≤ phase M 0 x - phase M 0 (advance x) := by
    simp [first,advance]
    linarith only [hy]
  simp only [add_zero]
  by_cases on : 0 ≤ phase M 0 x
  · exact ⟨0,by omega,on,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun j h => by rw [Nat.eq_zero_of_le_zero h]; exact drop⟩
  have off := le_of_not_ge on
  have cap : x 0 ≤ ((M:K) + 1/2)*x 1 := by
    rw [first] at off
    linarith only [off,hb]
  have rank := Sharp.explicit (a := (2:K)) (b := (M:K)+1/2) (k := M)
    (C := 2*(M:K)+2) (r := 2*(M:K)+1)
    (by norm_num) (by linarith only [Nat.cast_nonneg (α := K) M]) (by ring) (by ring)
  obtain ⟨i,hi,pos,before,dec⟩ := rank (x 0,x 1) _ ⟨⟨hy,hx,cap⟩,rfl⟩
  simp only [add_zero] at pos before
  refine ⟨i+1,by omega,by rw [later]; exact pos,?_,?_⟩
  · rintro (_|j) hj
    · exact off
    · rw [later]
      exact before j (Nat.lt_of_succ_lt_succ hj)
  · rintro (_|j) hj
    · exact drop
    · rw [later,later]
      exact dec j (Nat.le_of_succ_le_succ hj)

theorem depth (M k : ℕ) :
    (∃ a b, Chain.Rank (K := K) (Step (K := K) M) k a b) ↔ M+2 ≤ k := by
  constructor
  · rintro ⟨a,b,h⟩
    by_contra! hk
    exact Chain.rank_no_chain h (chain M k (by omega))
  · exact fun hk => ⟨_,_,upper M k hk⟩

/-- A fixed amount of slack chosen from n covers the first n sources. -/
theorem runtime (M n : ℕ) : ∃ x, PathFrom (Step (K := K) M) x n := by
  let z : ℕ → Point K := fun j => ![(2:K)^j * ((n:K)-j/2), 2^j, 2^n*n]
  refine ⟨_,z,rfl,fun j hj => (step_iff M _ _).mpr ⟨?_,?_⟩⟩
  · have le : (j:K) ≤ n := Nat.cast_le.mpr hj.le
    have hj0 := Nat.cast_nonneg (α := K) j
    have h₂ : (1:K) ≤ 2 := by norm_num
    have hy : (1:K) ≤ 2^j := one_le_pow₀ h₂
    have y0 := zero_le_one.trans hy
    have lower : 0 ≤ (n:K)-j/2 := by linarith only [le,hj0]
    have cap : (2:K)^j*((n:K)-j/2) ≤ 2^n*n :=
      mul_le_mul (pow_le_pow_right₀ h₂ hj.le) (by linarith only [hj0]) lower
        (zero_le_one.trans (one_le_pow₀ h₂))
    exact ⟨hy,mul_nonneg (zero_le_one.trans (one_le_pow₀ h₂)) (Nat.cast_nonneg _),
      mul_nonneg y0 lower,cap.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) y0))⟩
  · simp [z,advance,pow_succ]
    constructor <;> ring

end SLC.SpectrumFields.Slack
