import SLC.Fields
import SLC.Paths
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Finite integral matrices for the Subset Sum construction of §4

Each active scalar in the paper has exactly one column. Both signs of
each equality are separate weak inequalities. The matrices do not
depend on the domain of the states.
-/

namespace SLC.SubsetRows

open Fields Finset

abbrev Pair (n : ℕ) := (i : Fin n) × Fin i.val
abbrev Col (n : ℕ) := Bool ⊕ Fin n ⊕ Pair n
abbrev Side (n : ℕ) := Unit ⊕ (Fin n × Bool) ⊕ (Pair n × Bool × Bool) ⊕ (Bool × Bool)
abbrev Row (n : ℕ) := Unit ⊕ (Bool × Side n) ⊕ (Bool × Bool)
abbrev Form (n : ℕ) := Col n → ℤ

variable {n : ℕ} {K : Type}

/-- Keep precisely the active entries of the two arrays. -/
def pack (n : ℕ) (X : State K) : Col n → K
  | .inl false => X.h
  | .inl true => X.q
  | .inr (.inl i) => X.u i
  | .inr (.inr ⟨i,j⟩) => X.v i j

def unpack [Zero K] (x : Col n → K) : State K where
  h := x (.inl false)
  q := x (.inl true)
  u i := if hi : i < n then x (.inr (.inl ⟨i,hi⟩)) else 0
  v i j := if hi : i < n then
    if hj : j < i then x (.inr (.inr ⟨⟨i,hi⟩,⟨j,hj⟩⟩)) else 0
    else 0

@[simp] theorem pack_unpack [Zero K] (x : Col n → K) : pack n (unpack x) = x := by
  funext j
  rcases j with (_|_)|i|⟨i,j⟩
  · rfl
  · rfl
  · simp [pack, unpack]
  · simp [pack, unpack]

def unit (i : Col n) : Form n := fun j => if i = j then 1 else 0
def h : Form n := unit (.inl false)
def q : Form n := unit (.inl true)
def u (i : Fin n) : Form n := unit (.inr (.inl i))
def v (ij : Pair n) : Form n := unit (.inr (.inr ij))

def lin (a : ℕ → ℕ) : Form n
  | .inr (.inl i) => a i
  | _ => 0

def cross : Form n
  | .inr (.inr ⟨i,j⟩) => (weight i : ℤ) * weight j
  | _ => 0

def orient (b : Bool) (f : Form n) : Form n := if b then -f else f

def side (I : Instance) : Side I.n → Form I.n
  | .inl _ => h
  | .inr (.inl (i,false)) => u i
  | .inr (.inl (i,true)) => h - u i
  | .inr (.inr (.inl (ij,false,false))) => v ij
  | .inr (.inr (.inl (ij,false,true))) => u ij.1 - v ij
  | .inr (.inr (.inl (ij,true,false))) => u ⟨ij.2,lt_trans ij.2.isLt ij.1.isLt⟩ - v ij
  | .inr (.inr (.inl (ij,true,true))) =>
      v ij - (u ij.1 + u ⟨ij.2,lt_trans ij.2.isLt ij.1.isLt⟩ - h)
  | .inr (.inr (.inr (false,b))) => orient b (q - lin weight)
  | .inr (.inr (.inr (true,b))) => orient b (lin I.a - (I.target : ℤ) • h)

def dynamics (n : ℕ) : Bool → Form n
  | false => h + q
  | true => q + lin (fun i => weight i ^ 2) + (2 : ℤ) • cross

/-- The two coefficient matrices and the right hand side of A x + B y ≥ c. -/
def left (I : Instance) : Row I.n → Form I.n
  | .inl _ => h
  | .inr (.inl (false,i)) => side I i
  | .inr (.inl (true,_)) => 0
  | .inr (.inr (k,b)) => orient b (dynamics I.n k)

def right (I : Instance) : Row I.n → Form I.n
  | .inl _ => 0
  | .inr (.inl (false,_)) => 0
  | .inr (.inl (true,i)) => side I i
  | .inr (.inr (k,b)) => -(orient b (unit (.inl k)))

def A (I : Instance) : Matrix (Row I.n) (Col I.n) ℤ := Matrix.of (left I)
def B (I : Instance) : Matrix (Row I.n) (Col I.n) ℤ := Matrix.of (right I)

def rhs : Row n → ℤ
  | .inl _ => 1
  | .inr _ => 0

section Evaluate
variable [CommRing K]

def eval (a : Form n) (x : Col n → K) : K := ∑ j, (a j : K) * x j

@[simp] lemma eval_zero (x : Col n → K) : eval 0 x = 0 := by simp [eval]
@[simp] lemma eval_unit (i : Col n) (x : Col n → K) : eval (unit i) x = x i := by
  simp [eval, unit, ite_mul]
@[simp] lemma eval_add (a b : Form n) (x : Col n → K) :
    eval (a+b) x = eval a x + eval b x := by simp [eval, add_mul, sum_add_distrib]
@[simp] lemma eval_sub (a b : Form n) (x : Col n → K) :
    eval (a-b) x = eval a x - eval b x := by simp [eval, sub_mul, sum_sub_distrib]
@[simp] lemma eval_neg (a : Form n) (x : Col n → K) :
    eval (-a) x = -eval a x := by simp [eval, sum_neg_distrib]
@[simp] lemma eval_smul (k : ℤ) (a : Form n) (x : Col n → K) :
    eval (k • a) x = k * eval a x := by simp only [eval, Pi.smul_apply,
      zsmul_eq_mul, Int.cast_id, Int.cast_mul, mul_sum, mul_assoc]

@[simp] lemma eval_lin (a : ℕ → ℕ) (X : State K) :
    eval (lin a) (pack n X) = ∑ i ∈ range n, (a i : K) * X.u i := by
  simp only [eval, Fintype.sum_sum_type, lin, Int.cast_zero, zero_mul, sum_const_zero,
    zero_add, add_zero, pack, Int.cast_natCast]
  exact Fin.sum_univ_eq_sum_range (fun i => (a i : K) * X.u i) n

@[simp] lemma eval_cross (X : State K) : eval cross (pack n X) = mixed n X.v := by
  simp only [eval, Fintype.sum_sum_type, Fintype.sum_sigma, cross, Int.cast_zero,
    zero_mul, sum_const_zero, zero_add, pack, Int.cast_natCast, Int.cast_mul]
  unfold mixed
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_congr _ _ fun i =>
    Fin.sum_univ_eq_sum_range (fun j => (weight i : K) * weight j * X.v i j) i

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma orient_iff (a : Form n) (x : Col n → K) :
    (0 ≤ eval (orient false a) x ∧ 0 ≤ eval (orient true a) x) ↔ eval a x = 0 := by
  simp only [orient, Bool.false_eq_true, if_false, if_true,
    eval_neg, neg_nonneg]
  exact ⟨fun p => le_antisymm p.2 p.1, fun e => ⟨e.ge,e.le⟩⟩

lemma side_iff (I : Instance) (X : State K) :
    (∀ i, 0 ≤ eval (side I i) (pack I.n X)) ↔ Cone I X := by
  simp only [Sum.forall, Prod.forall, side, orient_iff, Sigma.forall, Fin.forall_iff,
    Bool.forall_bool, h, q, u, v, eval_sub, eval_add, eval_unit, eval_smul, eval_lin,
    Int.cast_natCast, pack, sub_nonneg, sub_eq_zero]
  exact ⟨fun ⟨h₀,h₁,h₂,h₃,h₄⟩ => ⟨h₀ (), h₁, fun i hi j hj =>
    ⟨(h₂ i hi j hj).1.1, (h₂ i hi j hj).1.2, (h₂ i hi j hj).2⟩, h₃,h₄⟩,
    fun e => ⟨fun _ => e.h_nonneg,e.u_range,fun i hi j hj =>
      ⟨⟨(e.v_range i hi j hj).1,(e.v_range i hi j hj).2.1⟩,(e.v_range i hi j hj).2.2⟩,
      e.score_eq,e.balance⟩⟩

/-- Evaluation of the source and target matrix on a single transition. -/
def Step (I : Instance) (x y : Col I.n → K) : Prop :=
  ∀ i, (rhs i : K) ≤ eval (A I i) x + eval (B I i) y

private lemma equal_iff (a b : Form n) (x y : Col n → K) :
    (∀ c, 0 ≤ eval (orient c a) x + eval (-(orient c b)) y) ↔ eval b y = eval a x := by
  simp only [Bool.forall_bool, orient, Bool.false_eq_true, if_false, if_true,
    eval_neg, ← sub_eq_add_neg, sub_nonneg, neg_le_neg_iff]
  exact ⟨fun e => le_antisymm e.1 e.2, fun e => ⟨e.le, e.ge⟩⟩

theorem pack_iff (I : Instance) (X Y : State K) :
    Step I (pack I.n X) (pack I.n Y) ↔ Edge I X Y := by
  change (∀ i, (rhs i : K) ≤ eval (left I i) (pack I.n X) +
    eval (right I i) (pack I.n Y)) ↔ _
  rw [Sum.forall, Sum.forall, Prod.forall, Bool.forall_bool, Prod.forall]
  simp only [left, right, rhs, Int.cast_zero, Int.cast_one,
    eval_zero, add_zero, zero_add, side_iff, equal_iff]
  simp only [Bool.forall_bool, dynamics, eval_add, h, q, eval_unit, pack, eval_lin,
    eval_smul, Int.cast_ofNat, Nat.cast_pow, eval_cross]
  exact ⟨fun ⟨guard, ⟨src,dst⟩, height, step⟩ => ⟨src,dst,guard (),height,step⟩,
    fun e => ⟨fun _ => e.guard, ⟨e.src,e.dst⟩, e.height,e.step⟩⟩

theorem step_iff (I : Instance) (x y : Col I.n → K) :
    Step I x y ↔ Edge I (unpack x) (unpack y) := by
  rw [← pack_iff, pack_unpack, pack_unpack]

theorem run_iff (I : Instance) :
    Nontermination (Step (K := K) I) ↔
      ∃ X : ℕ → State K, ∀ t, Edge I (X t) (X (t+1)) := by
  constructor
  · rintro ⟨_,x,_,hx⟩
    exact ⟨fun t => unpack (x t),fun t => (step_iff _ _ _).mp (hx t)⟩
  · rintro ⟨X,hX⟩
    exact ⟨_,fun t => pack I.n (X t),rfl,fun t => (pack_iff _ _ _).mpr (hX t)⟩

end Evaluate

/-- Unbounded positive integer instances and one bound on every negative real path. -/
theorem path_gap (I : Instance) :
    (Solvable I → Nontermination (Step (K := ℤ) I)) ∧
    (¬ Solvable I → ∀ (x : Col I.n → ℝ) (l : ℕ), PathFrom (Step I) x l → l ≤ lengthBound I) := by
  refine ⟨fun h => (run_iff _).mpr (yes_run _ h),?_⟩
  rintro hn _ l ⟨x,_,hx⟩
  exact no_bound hn (fun t => unpack (x t)) l fun t ht => (step_iff _ _ _).mp (hx t ht)

theorem integer_iff (I : Instance) :
    Nontermination (Step (K := ℤ) I) ↔ Solvable I :=
  (run_iff I).trans (Fields.integer_iff I)

theorem infinite_iff (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (I : Instance) : Nontermination (Step (K := K) I) ↔ Solvable I :=
  (run_iff I).trans (Fields.infinite_iff K I)

def grid (d : ℕ) (x : Col n → ℤ) : Col n → ℚ := fun i => (x i : ℚ) / d

lemma grid_pack (d n : ℕ) (X : State ℤ) :
    grid d (pack n X) = pack n (Fields.grid d X) := by
  funext j
  rcases j with (_|_)|i|⟨i,j⟩ <;> rfl

theorem common_grid_iff (I : Instance) :
    (∃ d : ℕ, 0 < d ∧ ∃ x : ℕ → Col I.n → ℤ,
      ∀ t, Step I (grid d (x t)) (grid d (x (t+1)))) ↔ Solvable I := by
  constructor
  · rintro ⟨d,_,x,hx⟩
    exact (infinite_iff ℚ I).mp ⟨_,fun t => grid d (x t),rfl,hx⟩
  · intro hs
    obtain ⟨d,hd,X,hX⟩ := (Fields.common_grid_iff I).mpr hs
    refine ⟨d,hd,fun t => pack I.n (X t),fun t => ?_⟩
    rw [grid_pack, grid_pack, pack_iff]
    exact hX t

/-! ## Exact dimensions and bit bounds -/

private lemma triangular (n : ℕ) : 2 * Fintype.card (Pair n) + n = n*n := by
  simp only [Pair, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ]
    nlinarith

theorem dimensions (n : ℕ) :
    2 * Fintype.card (Col n) = n*n + n + 4 ∧
    Fintype.card (Row n) = 4 * (n*n) + 15 := by
  have := triangular n
  simp only [Col, Row, Side, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unit, Fintype.card_fin]
  omega

private def Small (a : Form n) (m : ℕ) : Prop := ∀ j, (a j).natAbs ≤ m

private lemma Small.mono {a : Form n} {m k : ℕ} (ha : Small a m) (hle : m ≤ k) :
    Small a k := fun j => (ha j).trans hle

private lemma Small.add {a b : Form n} {m k : ℕ} (ha : Small a m) (hb : Small b k) :
    Small (a+b) (m+k) :=
  fun j => (Int.natAbs_add_le (a j) (b j)).trans (Nat.add_le_add (ha j) (hb j))

private lemma Small.sub {a b : Form n} {m k : ℕ} (ha : Small a m) (hb : Small b k) :
    Small (a-b) (m+k) :=
  fun j => (Int.natAbs_sub_le (a j) (b j)).trans (Nat.add_le_add (ha j) (hb j))

private lemma Small.smul {a : Form n} {m : ℕ} (ha : Small a m) (k : ℤ) :
    Small (k • a) (k.natAbs*m) := by
  intro j
  simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (ha j)

private lemma Small.sign {a : Form n} {m : ℕ} (ha : Small a m) (b : Bool) :
    Small (orient b a) m := by
  intro j
  cases b <;> simpa [orient] using ha j

private lemma unit_small (i : Col n) : Small (unit i) 1 := by
  intro j
  unfold unit
  split <;> decide

private lemma lin_small {m : ℕ} (a : ℕ → ℕ) (ha : ∀ i < n, a i ≤ m) :
    Small (lin (n := n) a) m := by
  rintro (_|i|_)
  · simp [lin]
  · simpa [lin] using ha i i.isLt
  · simp [lin]

private def cap (n b : ℕ) := 2 ^ (6*n+b)

private theorem quadratic {i j : ℕ} (hi : i < n) (hj : j < n) (b : ℕ) :
    weight i * weight j ≤ cap n b := by
  rw [weight,weight,← pow_add, show (8 : ℕ) = 2^3 by rfl, ← pow_mul, cap]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma cross_small (n b : ℕ) : Small (cross (n := n)) (cap n b) := by
  rintro (_|_|⟨i,j⟩)
  · simp [cross]
  · simp [cross]
  · simpa [cross,Int.natAbs_mul] using quadratic i.isLt (j.isLt.trans i.isLt) b

private lemma cap_pos (n b : ℕ) : 1 ≤ cap n b := by unfold cap; exact Nat.pow_pos (by decide)

private lemma side_small (I : Instance) (b : ℕ)
    (ha : ∀ i < I.n, I.a i < 2^b) (ht : I.target < 2^b) (r : Side I.n) :
    Small (side I r) (4 * cap I.n b) := by
  have hcap := cap_pos I.n b
  have hi : 2^b ≤ cap I.n b := Nat.pow_le_pow_right (by decide) (by omega)
  have hH : Small (h (n := I.n)) 1 := unit_small _
  have hQ : Small (q (n := I.n)) 1 := unit_small _
  have hU (i : Fin I.n) : Small (u i) 1 := unit_small _
  have hV (ij : Pair I.n) : Small (v ij) 1 := unit_small _
  rcases r with _|⟨i,_|_⟩|⟨ij,(_|_),(_|_)⟩|⟨(_|_),c⟩
  · exact hH.mono (by omega)
  · exact (hU i).mono (by omega)
  · exact (hH.sub (hU i)).mono (by omega)
  · exact (hV ij).mono (by omega)
  · exact ((hU ij.1).sub (hV ij)).mono (by omega)
  · exact ((hU ⟨ij.2,ij.2.isLt.trans ij.1.isLt⟩).sub (hV ij)).mono (by omega)
  · exact ((hV ij).sub (((hU ij.1).add
      (hU ⟨ij.2,ij.2.isLt.trans ij.1.isLt⟩)).sub hH)).mono (by omega)
  · have hw : ∀ i < I.n, weight i ≤ cap I.n b := by
      intro i h
      have pos : 1 ≤ weight i := by unfold weight; exact Nat.pow_pos (by decide)
      exact (Nat.le_mul_of_pos_right _ pos).trans (quadratic h h b)
    exact ((hQ.sub (lin_small _ hw)).sign c).mono (by omega)
  · have hT : Small ((I.target : ℤ) • (h (n := I.n))) (cap I.n b) :=
      (hH.smul _).mono (by rw [Int.natAbs_natCast,mul_one]; omega)
    have hA := lin_small I.a (fun i h => (ha i h).le.trans hi)
    exact ((hA.sub hT).sign c).mono (by omega)

private lemma dyn_small (n b : ℕ) (k : Bool) :
    Small (dynamics n k) (4 * cap n b) := by
  have hcap := cap_pos n b
  have hH : Small (h (n := n)) 1 := unit_small _
  have hQ : Small (q (n := n)) 1 := unit_small _
  cases k
  · exact (hH.add hQ).mono (by omega)
  · have hw : ∀ i < n, weight i ^ 2 ≤ cap n b := by
      intro i hi
      rw [sq]
      exact quadratic hi hi b
    exact ((hQ.add (lin_small _ hw)).add ((cross_small n b).smul 2)).mono (by
      change 1 + cap n b + 2 * cap n b ≤ _
      omega)

private lemma both_small (I : Instance) (b : ℕ)
    (ha : ∀ i < I.n, I.a i < 2^b) (ht : I.target < 2^b) (r : Row I.n) :
    Small (A I r) (4 * cap I.n b) ∧ Small (B I r) (4 * cap I.n b) := by
  have hcap := cap_pos I.n b
  have zero : Small (0 : Form I.n) (4 * cap I.n b) := by intro j; simp
  rcases r with _|⟨(_|_),i⟩|⟨k,c⟩
  · exact ⟨(unit_small _).mono (by omega),zero⟩
  · exact ⟨side_small I b ha ht i,zero⟩
  · exact ⟨zero,side_small I b ha ht i⟩
  · refine ⟨(dyn_small _ _ k).sign c,?_⟩
    have hu := (unit_small (n := I.n) (.inl k)).sign c
    intro j
    change (-orient c (unit (.inl k)) j).natAbs ≤ _
    rw [Int.natAbs_neg]
    exact (hu j).trans (by omega)

/-- For b-bit input integers, each unsigned magnitude needs at most
6n + b + 3 bits. One extra bit suffices for the sign. -/
theorem coefficient_bits (I : Instance) (b : ℕ)
    (ha : ∀ i < I.n, I.a i < 2^b) (ht : I.target < 2^b) (r : Row I.n) :
    (rhs r).natAbs ≤ 1 ∧ ∀ j,
      (A I r j).natAbs < 2^(6*I.n+b+3) ∧ (B I r j).natAbs < 2^(6*I.n+b+3) := by
  refine ⟨by cases r <;> simp [rhs], fun j => ?_⟩
  have h : 4 * cap I.n b < 2^(6*I.n+b+3) := by
    have pos := cap_pos I.n b
    rw [pow_add, show 2^3 = (8 : ℕ) by rfl]
    change 4 * cap I.n b < cap I.n b * 8
    omega
  obtain ⟨x,y⟩ := both_small I b ha ht r
  exact ⟨(x j).trans_lt h,(y j).trans_lt h⟩

/-- Exact dense storage cost at the proved uniform signed width,
excluding dimension headers. This is a polynomial of total degree 5. -/
theorem dense_bits (n b : ℕ) :
    Fintype.card (Row n) * (2 * Fintype.card (Col n) + 1) * (6*n+b+4) =
    (4 * (n*n)+15) * (n*n+n+5) * (6*n+b+4) := by
  rw [(dimensions n).1,(dimensions n).2]

end SLC.SubsetRows
