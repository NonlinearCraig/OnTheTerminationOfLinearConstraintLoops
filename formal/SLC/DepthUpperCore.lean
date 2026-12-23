import SLC.Covers
import SLC.Upper
import SLC.Rational

/-!
# Integer witnesses for rational multiphase rankings

The tuple has k+1 components. Two natural numbers encode its rows of
coefficients and constants. The test below checks just one proposed
edge, with bounded quantifiers over the components of the tuple.
-/

namespace SLC.DepthUpper

open SLC.Coding (Input entry pick vec vecCode matrixCode dot evalDot system)
open SLC.Ranking (Affine Multiphase HasDepth)

variable {d k : ℕ}

def rowsHold (p : Input) (x y : ℕ) : Prop :=
  ∀ i < p.2.1, entry p.2.2.2.2 i ≤
    evalDot p.1 (pick p.2.2.1 i) x + evalDot p.1 (pick p.2.2.2.1 i) y

def value (d A b i x : ℕ) := entry b i + evalDot d (pick A i) x

def phase (d A b x y i : ℕ) : Prop :=
  0 ≤ value d A b i x ∧
  (∀ j < i, value d A b j x ≤ 0) ∧
  ∀ j < i+1, 1 + value d A b j y ≤ value d A b j x

def check (p : Input) (k A b x y : ℕ) : Prop :=
  rowsHold p x y → ∃ i < k+1, phase p.1 A b x y i

def decode (d k A b : ℕ) (i : Fin (k+1)) : Affine d :=
  ⟨fun j => (vec d (pick A i.val) j : ℚ), (vec (k+1) b i : ℚ)⟩

theorem rows_iff (p : Input) (x y : ℕ) :
    rowsHold p x y ↔ (system p).Step (vec p.1 x) (vec p.1 y) := by
  simp only [rowsHold,Coding.evalDot_eq]
  exact ⟨fun h i => h _ i.isLt, fun h i hi => h ⟨i,hi⟩⟩

theorem eval_decode (A b : ℕ) (i : Fin (k+1)) (x : ℕ) :
    (decode d k A b i).eval (vec d x) = (value d A b i.val x : ℚ) := by
  simp [decode,Affine.eval,value,Coding.evalDot_eq,dot,vec]

theorem phase_iff (d k A b x y : ℕ) :
    (∃ i < k+1, phase d A b x y i) ↔
      ∃ i : Fin (k+1), 0 ≤ (decode d k A b i).eval (vec d x) ∧
        (∀ j, j < i → (decode d k A b j).eval (vec d x) ≤ 0) ∧
        ∀ j, j ≤ i → 1 ≤ (decode d k A b j).eval (vec d x) -
          (decode d k A b j).eval (vec d y) := by
  simp only [eval_decode,le_sub_iff_add_le,← Int.cast_one (R := ℚ),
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

theorem check_iff (p : Input) (k A b : ℕ) :
    (∀ x y, check p k A b x y) ↔
      Multiphase (system p).Step (fun i => (decode p.1 k A b i).eval) := by
  simp only [check,rows_iff,phase_iff]
  constructor
  · intro h x y
    simpa only [Coding.vec_code] using h (vecCode x) (vecCode y)
  · exact fun h x y => h _ _

/-- Clearing the *augmented* matrix preserves the constant terms, signs
and every unit drop. -/
theorem integer_tuple (f : Fin (k+1) → Affine d) :
    ∃ A b N : ℕ, 1 ≤ (N : ℚ) ∧ ∀ i x, (decode d k A b i).eval x = (f i).eval x * N := by
  let M : Matrix (Fin (k+1)) (Option (Fin d)) ℚ :=
    Matrix.of fun i j => match j with
    | none => (f i).constant
    | some l => (f i).coeff l
  let c : Fin (k+1) → Vec d := fun i j => M.num i (some j)
  let z : Vec (k+1) := fun i => M.num i none
  have hp : 0 < M.den := Nat.pos_of_ne_zero M.den_ne_zero
  have cell (i j) : (M.num i j : ℚ) = M i j * M.den :=
    (div_eq_iff (Nat.cast_pos.mpr hp).ne').mp (M.num_div_den i j)
  refine ⟨matrixCode c,vecCode z,M.den,by exact_mod_cast hp,fun i x => ?_⟩
  simp only [decode,Affine.eval,Coding.matrix_code,Coding.vec_code,c,z,cell]
  simp only [M,Matrix.of_apply,add_mul,Finset.sum_mul,mul_right_comm]

theorem hasDepth_iff (p : Input) :
    HasDepth (system p).Step ↔ ∃ k A b, ∀ x y, check p k A b x y := by
  constructor
  · rintro ⟨k,f,h⟩
    obtain ⟨A,b,N,hN,eval⟩ := integer_tuple f
    refine ⟨k,A,b,(check_iff _ _ _ _).mpr ?_⟩
    intro x y e
    obtain ⟨i,h₁,h₂,h₃⟩ := h x y e
    have nn : 0 ≤ (N : ℚ) := le_trans zero_le_one hN
    dsimp only
    refine ⟨i,by rw [eval]; exact mul_nonneg h₁ nn,?_,?_⟩
    · intro j hj
      rw [eval]
      exact mul_nonpos_of_nonpos_of_nonneg (h₂ j hj) nn
    · intro j hj
      rw [eval,eval,← sub_mul]
      exact one_le_mul_of_one_le_of_one_le (h₃ j hj) hN
  · rintro ⟨k,A,b,h⟩
    exact ⟨k,_,(check_iff _ _ _ _).mp h⟩

/-- Two nested pairs store the tuple length, the matrix and the constants. -/
def test (p : Input) (w e : ℕ) :=
  check p w.unpair.1 w.unpair.2.unpair.1 w.unpair.2.unpair.2 e.unpair.1 e.unpair.2

theorem test_iff (p : Input) :
    HasDepth (system p).Step ↔ ∃ w, ∀ e, test p w e := by
  rw [hasDepth_iff]
  constructor
  · rintro ⟨k,A,b,h⟩
    exact ⟨Nat.pair k (Nat.pair A b),fun e => by simpa [test] using h e.unpair.1 e.unpair.2⟩
  · rintro ⟨w,h⟩
    exact ⟨w.unpair.1,w.unpair.2.unpair.1,w.unpair.2.unpair.2,
      fun x y => by simpa [test] using h (Nat.pair x y)⟩

end SLC.DepthUpper
