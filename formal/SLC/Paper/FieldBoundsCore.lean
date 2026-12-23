import SLC.Paper.RealReach
import SLC.ReachableBounds

/-!
# Finite rational paths in Theorem 56

The system and tuple codes agree with ReachableBounds. A challenge has an
extra denominator q+1, shared by every state of the rational path. All
rows and margins are tested on signed integers after scaling.
-/

namespace SLC.FieldBounds
open Chain Transfer Reachable Coding
open ReachableBounds (Instance Candidate denom denom_pos)

def point (n q x : ℕ) : State n ℚ := fun i => (vec n x i : ℚ) / denom q

def data (z : Instance) : System z.1.1 (Fin z.1.2.1) (Fin z.2.1) ℚ where
  A i j := vec z.1.1 (pick z.1.2.2.1 i.val) j
  B i j := vec z.1.1 (pick z.1.2.2.2.1 i.val) j
  c i := entry z.1.2.2.2.2 i.val
  G i j := vec z.1.1 (pick z.2.2.1 i.val) j
  h i := entry z.2.2.2 i.val

def initial (z : Instance) (q x : ℕ) : Prop :=
  ∀ i < z.2.1, entry z.2.2.2 i * ((q : ℤ)+1) ≤ evalDot z.1.1 (pick z.2.2.1 i) x

def holds (p : Input) (q x y : ℕ) : Prop :=
  ∀ i < p.2.1, entry p.2.2.2.2 i * ((q : ℤ)+1) ≤
    evalDot p.1 (pick p.2.2.1 i) x + evalDot p.1 (pick p.2.2.2.1 i) y

theorem dot_eq (n q a x : ℕ) :
    row (fun i => (vec n a i : ℚ)) (point n q x) =
      (evalDot n a x : ℚ) / denom q := by
  simp only [evalDot_eq,dot,row_apply,point,Int.cast_sum,Int.cast_mul,vec,
    div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem initial_iff (z : Instance) (q x : ℕ) :
    initial z q x ↔ point z.1.1 q x ∈ (data z).start := by
  have e (i : Fin z.2.1) :
      (data z).h i ≤ row ((data z).G i) (point z.1.1 q x) ↔
        entry z.2.2.2 i.val * ((q : ℤ)+1) ≤ evalDot z.1.1 (pick z.2.2.1 i.val) x := by
    simp only [data,dot_eq,le_div_iff₀ (denom_pos q)]
    unfold denom
    norm_cast
  exact ⟨fun h i => (e i).mpr (h _ i.isLt),fun h i hi => (e ⟨i,hi⟩).mp (h _)⟩

theorem holds_iff (z : Instance) (q x y : ℕ) :
    holds z.1 q x y ↔ (data z).step (point z.1.1 q x) (point z.1.1 q y) := by
  have e (i : Fin z.1.2.1) :
      (data z).c i ≤ row ((data z).A i) (point z.1.1 q x) +
        row ((data z).B i) (point z.1.1 q y) ↔
      entry z.1.2.2.2.2 i.val * ((q : ℤ)+1) ≤
        evalDot z.1.1 (pick z.1.2.2.1 i.val) x + evalDot z.1.1 (pick z.1.2.2.2.1 i.val) y := by
    simp only [data,dot_eq,← add_div,le_div_iff₀ (denom_pos q)]
    unfold denom
    norm_cast
  exact ⟨fun h i => (e i).mpr (h _ i.isLt),fun h i hi => (e ⟨i,hi⟩).mp (h _)⟩

theorem den_eq (m : ℕ) (pos : m ≠ 0) : denom (m-1) = m := by
  unfold denom
  rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one,sub_add_cancel]

theorem prefix_code {n : ℕ} (u : ℕ → State n ℚ) (t : ℕ) :
    ∃ q w, ∀ i < t, point n q (pick w i) = u i := by
  let M : Matrix (Fin t) (Fin n) ℚ := Matrix.of fun i => u i.val
  refine ⟨M.den-1,matrixCode (fun i j => M.num i j),fun i hi => ?_⟩
  funext j
  unfold point
  rw [matrix_code _ ⟨i,hi⟩,den_eq _ M.den_ne_zero]
  exact M.num_div_den ⟨i,hi⟩ j

def slope (n : ℕ) (c : Candidate) (i : ℕ) := point n c.2.2 (pick c.1 i)

def intercept (c : Candidate) (i : ℕ) : ℚ := (entry c.2.1 i : ℚ) / denom c.2.2

theorem represent {n : ℕ} (k : ℕ) (a : ℕ → State n ℚ) (b : ℕ → ℚ) :
    ∃ c, ∀ i < k+1, slope n c i = a i ∧ intercept c i = b i := by
  let M : Matrix (Fin (k+1)) (Option (Fin n)) ℚ :=
    Matrix.of fun i j => j.elim (b i.val) (a i.val)
  let A := fun i j => M.num i (some j)
  let B := fun i => M.num i none
  refine ⟨(matrixCode A,vecCode B,M.den-1),fun i hi => ?_⟩
  constructor
  · funext j
    change (vec n (pick (matrixCode A) i) j : ℚ) / denom (M.den-1) = _
    rw [matrix_code A ⟨i,hi⟩,den_eq _ M.den_ne_zero]
    exact M.num_div_den ⟨i,hi⟩ (some j)
  · change (vec (k+1) (vecCode B) ⟨i,hi⟩ : ℚ) / denom (M.den-1) = _
    rw [vec_code,den_eq _ M.den_ne_zero]
    exact M.num_div_den ⟨i,hi⟩ none

end SLC.FieldBounds

