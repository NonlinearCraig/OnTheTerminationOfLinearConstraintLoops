import SLC.Paper.OrbitClock
import SLC.Paper.MarkovTestClear
import SLC.Paper.MarkovEmbedShift
import Mathlib.Data.Rat.Floor

/-!
# Integer matrix-power queries for Corollary 64

The matrix, input and output are scaled separately. The equality keeps
track of all three factors, including the exponent on the matrix factor.
This works even when every entry of a table is zero.
-/

namespace SLC.SingleOrbit
open Matrix Markov

structure Query (n : ℕ) where
  M : Matrix (Fin n) (Fin n) ℤ
  a : Fin n → ℤ
  v : Fin n → ℤ

variable {n : ℕ}
def Query.term (q : Query n) := OrbitClock.term q.M q.a q.v
def Query.Positive (q : Query n) := OrbitClock.Positive q.M q.a q.v

variable {I : Type} [Fintype I]

def clear (z : I → ℚ) (i : I) : ℤ := ⌊(productDen z : ℚ) * z i⌋

theorem cast_clear (z : I → ℚ) (i : I) :
    (clear z i : ℚ) = (productDen z : ℚ) * z i := by
  obtain ⟨a,h⟩ := productDen_cast z i
  simp [clear,← h]

variable (e : I ≃ Fin n) (M : Matrix I I ℚ) (a v : I → ℚ)

def array (ij : I × I) := M ij.1 ij.2

def compile : Query n where
  M := Matrix.of fun i j => clear (array M) (e.symm i,e.symm j)
  a i := clear a (e.symm i)
  v i := clear v (e.symm i)

variable [DecidableEq I]

theorem state (t : ℕ) (i : I) :
    (↑(((compile e M a v).M ^ t *ᵥ (compile e M a v).v) (e i)) : ℚ) =
      ((productDen (array M) : ℚ)^t * productDen v) * ((M ^ t) *ᵥ v) i := by
  induction t generalizing i with
  | zero => simp [compile,cast_clear]
  | succ t ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,pow_succ' M,← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec,dotProduct,Int.cast_sum,← Equiv.sum_comp e]
    change _ = _ * (∑ j, M i j * ((M ^ t) *ᵥ v) j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Int.cast_mul,ih]
    have entry : ((compile e M a v).M (e i) (e j) : ℚ) =
        (productDen (array M) : ℚ) * M i j := by
      simp [compile,cast_clear,array]
    rw [entry,pow_succ]
    ring

theorem value (t : ℕ) :
    ((compile e M a v).term t : ℚ) =
      (productDen a * ((productDen (array M) : ℚ)^t * productDen v)) *
        (a ⬝ᵥ (M ^ t) *ᵥ v) := by
  rw [Query.term,OrbitClock.term,Int.cast_sum,← Equiv.sum_comp e,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.cast_mul,state]
  have ha : ((compile e M a v).a (e i) : ℚ) = productDen a * a i := by
    simp [compile,cast_clear]
  rw [ha]
  ring

theorem sign (t : ℕ) :
    0 ≤ (compile e M a v).term t ↔ 0 ≤ a ⬝ᵥ (M ^ t) *ᵥ v := by
  have p : 0 < (productDen a * ((productDen (array M) : ℚ)^t * productDen v)) :=
    mul_pos (Nat.cast_pos.mpr (productDen_pos _))
      (mul_pos (pow_pos (Nat.cast_pos.mpr (productDen_pos _)) _) (Nat.cast_pos.mpr (productDen_pos _)))
  have hs : 0 ≤ (compile e M a v).term t ↔ (0 : ℚ) ≤ ((compile e M a v).term t : ℚ) := by norm_cast
  rw [hs,value, mul_nonneg_iff_of_pos_left p]

end SLC.SingleOrbit
