import SLC.Paper.IntegerLiftRight
import SLC.Paper.IntegerLiftGraph
import SLC.Paper.PencilBasisBits

/-!
# Simultaneous bit bounds for Lemmas 34 and 35

The three polynomial matrices and the modulus belong to a single
factorization. All exponents are polynomial in n and L, and affine in L
for fixed n.
-/

namespace SLC.IntegerLift
open Polynomial PencilBasis

def reverseWidth (n L : ℕ) := (n*3 + rowWidth n L + 3)*(n*3+1)
def modulusWidth (n L : ℕ) := (n+(rowWidth n L+1))*n + 1

theorem widths_affine (n L : ℕ) :
    reverseWidth n L = ((n+(n+1)*n+3)*(n*3+1))*L + reverseWidth n 0 ∧
    modulusWidth n L = ((n+(n+1)*n+3)*n)*L + modulusWidth n 0 := by
  unfold reverseWidth modulusWidth rowWidth multWidth
  constructor <;> ring

variable {n s r H L : ℕ} {A B : Matrix (Fin s) (Fin n) ℤ}

theorem RowHeight.mono {V : Matrix (Fin s) (Fin r) ℚ[X]} (h : RowHeight V H) (le : H ≤ L) :
    RowHeight V L := by
  intro i
  obtain ⟨d,dn,dh,hw⟩ := h i
  refine ⟨d,dn,dh.trans le,fun j k => ?_⟩
  obtain ⟨z,zh,e⟩ := hw j k
  exact ⟨z,zh.trans le,e⟩

theorem basis_and_modulus_bits
    (h : Bounded A B H) (hs : s ≤ 2^L) (hh : H ≤ 2^L) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℤ[X])
      (U : Matrix (Fin r) (Fin s) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      genericRank (pencil A B) = r ∧ E = U * pencil A B ∧ rational (pencil A B) = V * rational E ∧
      rational U * V = 1 ∧ LinearIndependent Qz (generic E).row ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧ (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      (∀ i j k, ((U i j).coeff k).natAbs ≤ 2^(multWidth n L)) ∧
      (∀ i j k, ((E i j).coeff k).natAbs ≤ 2^(rowWidth n L)) ∧
      RowHeight V (2^(reverseWidth n L)) ∧
      (∃ I : Fin r → Fin n, (E.submatrix id I).det ≠ 0) ∧
      ∀ I : Fin r → Fin n, (E.submatrix id I).det ≠ 0 →
        (modulus E I).log2 + 1 ≤ modulusWidth n L ∧ Correct A B (P₀ U V) (modulus E I) := by
  obtain ⟨r,E,U,V,rank,hE,hM,_,ind,de,du,dv,hu,he,J,nz⟩ := bounded_integral_bits h hs hh
  have le : H ≤ 2^(rowWidth n L) :=
    hh.trans (Nat.pow_le_pow_right (by decide) (by unfold rowWidth; omega))
  have hm : ∀ i j k, ((pencil A B i j).coeff k).natAbs ≤ 2^(rowWidth n L) :=
    fun i j k => (pencil_height h i j k).trans le
  obtain ⟨W,hw,dw,hz⟩ :=
    bounded_right (pencil A B) E V hm he (fun _ _ => degree_linear _ _) de hM dv
  refine ⟨r,E,U,W,rank,hE,hw,UV hE hw nz,ind,de,du,dw,hu,he,
    hz.mono (smallBound_bits le_rfl),⟨J,nz⟩,?_⟩
  intro I hi
  have e : ∀ i j k, |(E i j).coeff k| ≤ (2 : ℤ)^(rowWidth n L) := by
    intro i j k
    rw [← Int.natCast_natAbs]
    exact_mod_cast he i j k
  refine ⟨by simpa [modulusWidth] using modulus_bits E I hi e de,
    modulus_pos E I hi,degree_projector du dw,projector (pencil A B) E U W hE hw,?_⟩
  exact fun b => (finite_integer_lifting A B E U W I b hE hw dw hi).2.1

theorem bounded_test (h : Bounded A B H) (hs : s ≤ 2^L) (hh : H ≤ 2^L) :
    ∃ m W, m < 2^(modulusWidth n L) ∧ Correct A B W m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨I,nz⟩,hI⟩ := basis_and_modulus_bits h hs hh
  obtain ⟨le,c⟩ := hI I nz
  exact ⟨_,_,(Nat.log2_lt c.pos.ne').mp le,c⟩

end SLC.IntegerLift
