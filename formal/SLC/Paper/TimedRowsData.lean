import SLC.Paper.TimedRowsClock
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The matrix-power registers of Lemma 53

Each occurrence has its own dimension, matrix, binary exponent, and choice
of a free variable or the literal 1. An equality row and a weak inequality
row use the same integer linear combination of the resulting registers.
The powers enter the specification, never the compiled tests or update.
-/

namespace SLC.TimedRows

open Matrix

structure Block (n : ℕ) where
  dim : ℕ
  M : Matrix (Fin dim) (Fin dim) ℤ
  a : Fin dim → ℤ
  b : Fin dim → ℤ
  e : ℕ
  arg : Option (Fin n)

structure System where
  n : ℕ
  m : ℕ
  r : ℕ
  term : Fin m → Block n
  weight : Fin r → Fin m → ℤ
  rhs : Fin r → ℤ
  eqn : Fin r → Bool

namespace Block

variable {K : Type} [CommRing K] {n : ℕ} (B : Block n)

def power : ℤ := B.a ⬝ᵥ ((B.M ^ B.e) *ᵥ B.b)

def input (x : Fin n → K) : K :=
  match B.arg with
  | none => 1
  | some j => x j

def column (x : Fin n → K) (t : ℕ) (i : Fin B.dim) : K :=
  (((B.M ^ t) *ᵥ B.b) i : K) * B.input x

def mul (y : Fin B.dim → K) (i : Fin B.dim) : K :=
  ∑ d, (B.M i d : K) * y d

def observe (y : Fin B.dim → K) : K := ∑ d, (B.a d : K)*y d

theorem column_zero (x : Fin n → K) (i : Fin B.dim) :
    B.column x 0 i = (B.b i : K) * B.input x := by simp [column]

theorem column_succ (x : Fin n → K) (t : ℕ) :
    B.column x (t+1) = B.mul (B.column x t) := by
  funext i
  simp only [column,mul,pow_succ',← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]

theorem readout (x : Fin n → K) :
    B.observe (B.column x B.e) = (B.power : K)*B.input x := by
  simp only [observe,column,power,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,mul_assoc]

end Block

namespace System

variable (S : System)

def k : ℕ := max 1 (Finset.univ.sup fun i => (S.term i).e)

theorem k_pos : 1 ≤ S.k := le_max_left _ _

theorem le_k (i : Fin S.m) : (S.term i).e ≤ S.k :=
  (Finset.le_sup (f := fun i => (S.term i).e) (Finset.mem_univ i)).trans (le_max_right _ _)

abbrev Local (i : Fin S.m) := Fin (S.term i).dim
abbrev Y := Σ i : Fin S.m, S.Local i
abbrev Request := S.Y ⊕ Fin S.m ⊕ Fin S.r
abbrev Test := S.Request × Bool

def time : S.Test → ℕ
  | (.inl _,_) => 0
  | (.inr (.inl i),_) => (S.term i).e
  | (.inr (.inr _),_) => 0

theorem time_le : ∀ t, S.time t ≤ S.k := by
  rintro ⟨(_|i|_),_⟩
  · exact Nat.zero_le _
  · exact S.le_k i
  · exact Nat.zero_le _

def both : S.Request → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr r) => S.eqn r

structure Data (K : Type) where
  x : Fin S.n → K
  v : Fin S.m → K
  y : ∀ i : Fin S.m, S.Local i → K

variable {K : Type} [CommRing K]

def value (x : Fin S.n → K) (i : Fin S.m) : K :=
  ((S.term i).power : K)*(S.term i).input x

def row (v : Fin S.m → K) (r : Fin S.r) : K :=
  ∑ i, (S.weight r i : K)*v i

def orbit (x : Fin S.n → K) (j : ℕ) : S.Data K :=
  ⟨x,S.value x,fun i => (S.term i).column x j⟩

def step (d : S.Data K) : S.Data K := ⟨d.x,d.v,fun i => (S.term i).mul (d.y i)⟩

theorem orbit_step (x : Fin S.n → K) (j : ℕ) :
    S.orbit x (j+1) = S.step (S.orbit x j) := by
  simp only [orbit,step,Block.column_succ]

def zeroData (K : Type) [CommRing K] : S.Data K := ⟨0,0,fun _ => 0⟩

theorem step_zero : S.step (S.zeroData K) = S.zeroData K := by
  simp [step,zeroData]
  funext i j
  simp [Block.mul]

def residual : S.Request → S.Data K → K
  | .inl ⟨i,j⟩, d => d.y i j - ((S.term i).b j : K)*(S.term i).input d.x
  | .inr (.inl i), d => d.v i - (S.term i).observe (d.y i)
  | .inr (.inr r), d => S.row d.v r - (S.rhs r : K)

def test (t : S.Test) (d : S.Data K) : K :=
  if S.both t.1 && t.2 then -S.residual t.1 d else S.residual t.1 d

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The original input, interpreted using the integer matrix powers. -/
def Feasible (K : Type) [CommRing K] [LinearOrder K] : Prop :=
  ∃ x : Fin S.n → K, ∀ r, if S.eqn r then S.row (S.value x) r = (S.rhs r : K)
    else S.row (S.value x) r ≤ (S.rhs r : K)

private theorem split_test (eqn : Bool) (a b : K) :
    (∀ s : Bool, (if eqn && s then -(a-b) else a-b) ≤ 0) ↔
      if eqn then a = b else a ≤ b := by
  cases eqn
  · simp
  · simp only [Bool.true_and,if_true]
    constructor
    · intro h
      have le := h false
      have ge := h true
      simp only [Bool.false_eq_true,if_false,if_true] at le ge
      linarith
    · rintro rfl s
      simp

theorem requirements (u : ℕ → S.Data K) :
    (∀ t, S.test t (u (S.time t)) ≤ 0) ↔
    (∀ i j, (u 0).y i j = ((S.term i).b j : K)*(S.term i).input (u 0).x) ∧
    (∀ i, (u (S.term i).e).v i = (S.term i).observe ((u (S.term i).e).y i)) ∧
    (∀ r, if S.eqn r then S.row (u 0).v r = (S.rhs r : K)
      else S.row (u 0).v r ≤ (S.rhs r : K)) := by
  constructor
  · intro h
    exact ⟨fun i j => (split_test true _ _).mp (fun s => h (.inl ⟨i,j⟩,s)),
      fun i => (split_test true _ _).mp (fun s => h (.inr (.inl i),s)),
      fun r => (split_test (S.eqn r) _ _).mp (fun s => h (.inr (.inr r),s))⟩
  · rintro ⟨init,read,row⟩ ⟨(⟨i,j⟩|i|r),s⟩
    · exact (split_test true _ _).mpr (init i j) s
    · exact (split_test true _ _).mpr (read i) s
    · exact (split_test (S.eqn r) _ _).mpr (row r) s

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem registers {u : ℕ → S.Data K}
    (step : ∀ j < S.k+1, u (j+1) = S.step (u j))
    (init : ∀ i j, (u 0).y i j = ((S.term i).b j : K)*(S.term i).input (u 0).x)
    {j : ℕ} (hj : j ≤ S.k) (i : Fin S.m) :
    (u j).v = (u 0).v ∧ (u j).y i = (S.term i).column (u 0).x j := by
  induction j with
  | zero => exact ⟨rfl,funext fun d => (init i d).trans ((S.term i).column_zero _ d).symm⟩
  | succ j ih =>
    obtain ⟨hv,hy⟩ := ih (by omega)
    rw [step j (by omega),Block.column_succ]
    exact ⟨hv,congrArg (S.term i).mul hy⟩

theorem scheduled_iff :
    Scheduled S.k S.step S.time (S.test (K := K)) ↔ S.Feasible K := by
  constructor
  · rintro ⟨u,step,h⟩
    obtain ⟨init,read,rows⟩ := (S.requirements u).mp h
    have v : (u 0).v = S.value (u 0).x := by
      funext i
      obtain ⟨hv,hy⟩ := S.registers step init (S.le_k i) i
      have h := read i
      rw [hv,hy,Block.readout] at h
      exact h
    rw [v] at rows
    exact ⟨(u 0).x,rows⟩
  · rintro ⟨x,h⟩
    refine ⟨S.orbit x,fun j _ => S.orbit_step x j,(S.requirements _).mpr ⟨?_,?_,h⟩⟩
    · exact fun i j => (S.term i).column_zero x j
    · exact fun i => ((S.term i).readout x).symm

abbrev relation := clocked S.k S.step S.time (S.test (K := K))

theorem full_iff : Path (S.relation (K := K)) (S.k+1) ↔ S.Feasible K :=
  Iff.trans ⟨scheduled_of_path _ _ _ _ S.time_le, path_of_scheduled _ _ _ _⟩ S.scheduled_iff

theorem baseline : Path (S.relation (K := K)) S.k :=
  half_path _ _ _ _ S.step_zero

theorem cap {m : ℕ} (p : Path (S.relation (K := K)) m) : m ≤ S.k+1 :=
  clocked_upper _ _ _ _ p

theorem path_iff (m : ℕ) : Path (S.relation (K := K)) m ↔
    m ≤ S.k ∨ m = S.k+1 ∧ S.Feasible K := by
  constructor
  · intro p
    by_cases h : m ≤ S.k
    · exact Or.inl h
    · have eq : m = S.k+1 := le_antisymm (S.cap p) (by omega)
      subst m
      exact Or.inr ⟨rfl,S.full_iff.mp p⟩
  · rintro (small|⟨rfl,feas⟩)
    · obtain ⟨w,h⟩ := S.baseline (K := K)
      exact ⟨w,fun j hj => h j (lt_of_lt_of_le hj small)⟩
    · exact S.full_iff.mpr feas

end System
end SLC.TimedRows
