import SLC.ReachableBoundsAbstract

/-!
# Integer reachable transitions and exact rational tuple verification

An instance pairs an ordinary system code with three more numbers
(initial row count, matrix and right hand side). Initial constraints
are imposed at time zero only. Tuple numerators use the integer coding
of SLC.DepthUpper. The extra code N represents denominator N+1, so the
unit drop is checked against N+1 on the numerators.
-/

namespace SLC.ReachableBounds

open Coding (Input pick vec vecCode system pack unpack)
open Ranking (Affine Multiphase HasDepth)
open DepthUpper (rowsHold decode value)

abbrev Instance := Input × ℕ × ℕ × ℕ
abbrev Candidate := ℕ × ℕ × ℕ

def initial (z : Instance) : Input := (z.1.1,z.2.1,z.2.2.1,0,z.2.2.2)

def Edge (z : Instance) (x y : Vec z.1.1) : Prop :=
  ∃ j : ℕ, ∃ s : ℕ → Vec z.1.1,
    (system (initial z)).Step (s 0) 0 ∧
    (∀ i < j+1, (system z.1).Step (s i) (s (i+1))) ∧ s j = x ∧ s (j+1) = y

def denom (N : ℕ) : ℚ := (N : ℚ) + 1

theorem denom_pos (N : ℕ) : 0 < denom N :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one

def tuple (d k : ℕ) (c : Candidate) (i : Fin (k+1)) : Affine d :=
  let f := decode d k c.1 c.2.1 i
  ⟨fun j => f.coeff j / denom c.2.2, f.constant / denom c.2.2⟩

theorem eval_tuple {d k : ℕ} (c : Candidate) (i : Fin (k+1)) (x : Vec d) :
    (tuple d k c i).eval x = (decode d k c.1 c.2.1 i).eval x / denom c.2.2 := by
  simp only [tuple,Affine.eval,add_div,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,Finset.sum_mul]

/-- All rational affine tuples, including their constant terms, have
an exact representation by this common-denominator syntax. -/
theorem represent {d k : ℕ} (f : Fin (k+1) → Affine d) :
    ∃ c, ∀ i x, (tuple d k c i).eval x = (f i).eval x := by
  obtain ⟨A,b,N,hN,h⟩ := DepthUpper.integer_tuple f
  have hn : 1 ≤ N := by exact_mod_cast hN
  have e : denom (N-1) = N := by
    unfold denom
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
  refine ⟨(A,b,N-1),fun i x => ?_⟩
  simp only [eval_tuple,h,e]
  exact mul_div_cancel_right₀ _ (zero_lt_one.trans_le hN).ne'

def phase (d A b N x y i : ℕ) : Prop :=
  0 ≤ value d A b i x ∧
  (∀ j < i, value d A b j x ≤ 0) ∧
  ∀ j < i+1, ((N : ℤ)+1) + value d A b j y ≤ value d A b j x

theorem phase_iff (d k : ℕ) (c : Candidate) (x y : ℕ) :
    (∃ i < k+1, phase d c.1 c.2.1 c.2.2 x y i) ↔
      ∃ i : Fin (k+1), 0 ≤ (tuple d k c i).eval (vec d x) ∧
        (∀ j < i, (tuple d k c j).eval (vec d x) ≤ 0) ∧
        ∀ j ≤ i, 1 ≤ (tuple d k c j).eval (vec d x) - (tuple d k c j).eval (vec d y) := by
  have pos := denom_pos c.2.2
  simp only [eval_tuple,DepthUpper.eval_decode,← sub_div,le_div_iff₀ pos,div_le_iff₀ pos,
    zero_mul,one_mul,le_sub_iff_add_le]
  simp only [denom,← Int.cast_natCast (R := ℚ),← Int.cast_one (R := ℚ),
    ← Int.cast_zero (R := ℚ),← Int.cast_add,Int.cast_le]
  constructor
  · rintro ⟨i,hi,h₁,h₂,h₃⟩
    exact ⟨⟨i,hi⟩,h₁,fun j hj => h₂ _ hj,fun j hj => h₃ _ (Nat.lt_succ_of_le hj)⟩
  · rintro ⟨i,h₁,h₂,h₃⟩
    refine ⟨i.val,i.isLt,h₁,?_,?_⟩
    · intro j hj
      exact h₂ ⟨j,hj.trans i.isLt⟩ hj
    · intro j hj
      exact h₃ ⟨j,by omega⟩ (Nat.le_of_lt_succ hj)

def prefixTest (z : Instance) (k : ℕ) (c : Candidate) (j w : ℕ) : Prop :=
  (rowsHold (initial z) (pick w 0) 0 ∧
    ∀ i < j+1, rowsHold z.1 (pick w i) (pick w (i+1))) →
  ∃ i < k+1, phase z.1.1 c.1 c.2.1 c.2.2 (pick w j) (pick w (j+1)) i

def Verified (z : Instance) (k : ℕ) (c : Candidate) : Prop :=
  Multiphase (Edge z) fun i => (tuple z.1.1 k c i).eval

private theorem vec_zero (d : ℕ) : vec d 0 = 0 := by
  have zero (i : ℕ) : pick 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold pick at *
      rw [Function.iterate_succ_apply]
      exact ih
  funext i
  simp only [vec,Coding.entry,zero]
  rfl

theorem verified_iff (z : Instance) (k : ℕ) (c : Candidate) :
    Verified z k c ↔ ∀ j w, prefixTest z k c j w := by
  unfold prefixTest
  simp only [DepthUpper.rows_iff,vec_zero,phase_iff]
  constructor
  · rintro h j w ⟨a,b⟩
    exact h _ _ ⟨j,fun i => vec z.1.1 (pick w i),a,b,rfl,rfl⟩
  · rintro h x y ⟨j,s,init,steps,rfl,rfl⟩
    let w := pack (j+2) fun i => vecCode (s i)
    have e (i : ℕ) (hi : i < j+2) : vec z.1.1 (pick w i) = s i := by
      unfold w
      rw [unpack _ _ _ hi,Coding.vec_code]
    have a : (system (initial z)).Step (vec z.1.1 (pick w 0)) 0 := by
      rw [e _ (by omega)]
      exact init
    have b (i : ℕ) (hi : i < j+1) :
        (system z.1).Step (vec z.1.1 (pick w i)) (vec z.1.1 (pick w (i+1))) := by
      rw [e _ (by omega),e _ (by omega)]
      exact steps i hi
    have valid := h j w ⟨a,b⟩
    rw [e _ (by omega),e _ (by omega)] at valid
    exact valid

end SLC.ReachableBounds
