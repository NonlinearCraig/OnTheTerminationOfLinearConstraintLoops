import SLC.Paper.PencilBasisHeight

/-!
# Bit estimates for the integral row basis

Let H bound the input entries and s be the number of source rows.
For H and s at most 2^L, both exponents below are polynomial in n and
L, and affine in L for fixed n.
-/

namespace SLC.PencilBasis

def multWidth (n L : ℕ) := (n+(n+1)*n + (L+1)+3)*(n+(n+1)*n+1)
def rowWidth (n L : ℕ) := 2*L + multWidth n L+2

variable {s n H L : ℕ}

theorem multBound_bits (h : H ≤ 2^L) : multBound n H ≤ 2^(multWidth n L) := by
  have pos : 1 ≤ (2 : ℕ)^L := Nat.pow_pos (by decide)
  have e : H+1 ≤ 2^(L+1) := by rw [pow_succ]; omega
  exact smallBound_bits e

theorem rowBound_bits (hs : s ≤ 2^L) (h : H ≤ 2^L) : rowBound s n H ≤ 2^(rowWidth n L) := by
  have bound : s * (2*H*multBound n H) ≤ 2^(2*L + multWidth n L + 1) := by
    have e := Nat.mul_le_mul hs (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (multBound_bits (n := n) h))
    refine e.trans (le_of_eq ?_)
    rw [← pow_succ',← pow_add,← pow_add]
    congr 1
    omega
  have base : H ≤ 2^(2*L + multWidth n L + 1) :=
    h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [rowBound,rowWidth,pow_succ]
  omega

theorem width_affine (n L : ℕ) :
    multWidth n L = (n+(n+1)*n+1)*L + (n+(n+1)*n+4)*(n+(n+1)*n+1) ∧
    rowWidth n L = (n+(n+1)*n+3)*L + ((n+(n+1)*n+4)*(n+(n+1)*n+1)+2) := by
  unfold rowWidth multWidth
  constructor <;> ring

open Polynomial

/-- The two degree and height controls hold simultaneously with both
factorizations, the inverse identity and full generic row rank. -/
theorem bounded_integral_bits {A B : Matrix (Fin s) (Fin n) ℤ}
    (h : Bounded A B H) (hs : s ≤ 2^L) (hh : H ≤ 2^L) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℤ[X])
      (U : Matrix (Fin r) (Fin s) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      genericRank (pencil A B) = r ∧
      E = U * pencil A B ∧ (pencil A B).map liftQ = V * E.map liftQ ∧
      U.map liftQ * V = 1 ∧ LinearIndependent Qz (generic E).row ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      (∀ i j k, ((U i j).coeff k).natAbs ≤ 2^(multWidth n L)) ∧
      (∀ i j k, ((E i j).coeff k).natAbs ≤ 2^(rowWidth n L)) ∧
      ∃ J : Fin r → Fin n, (E.submatrix id J).det ≠ 0 := by
  obtain ⟨r,E,U,V,hE,hM,dE,dU,dV,hU,he,J,hJ⟩ := bounded_basis h
  exact ⟨r,E,U,V,exact_rank hE hM hJ,hE,hM,UV hE hM hJ,generic_independent hJ,
    dE,dU,dV,fun i j k => (hU i j k).trans (multBound_bits hh),
    fun i j k => (he i j k).trans (rowBound_bits hs hh),J,hJ⟩

end SLC.PencilBasis
