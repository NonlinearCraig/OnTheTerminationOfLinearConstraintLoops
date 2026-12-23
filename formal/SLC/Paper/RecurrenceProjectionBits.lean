import SLC.Paper.RecurrenceProjection
import SLC.Paper.RecurrenceProjectionClear

/-!
# Lemma 66 with polynomial bit widths for integer input

All coefficients share one denominator per output matrix. The bounds for
the matrix numerators, their degrees and the denominators hold together
with the projection identities, for every choice of the maximal minor.
-/

namespace SLC.RecurrenceProjection

open Matrix Polynomial IntegerLift PencilBasis

noncomputable section

variable {m n r a b c d : ℕ}

/-- Simultaneous size estimates for R and the whole family of multipliers. -/
def Sized (P : Matrix (Fin m) (Fin n) ℚ[X]) (r denR numR denZ numZ : ℕ) : Prop :=
  ∃ R : Matrix (Fin n) (Fin n) ℚ[X],
    (∀ i j, (R i j).natDegree ≤ m+1) ∧ Encoded R (m+1) denR numR ∧
    ∀ (J : Fin r → Fin m) (I : Fin r → Fin n),
      ∃ Z : Matrix (Fin n) (Fin m) ℚ[X], Projects P R Z (P.submatrix J I).det ∧
        (∀ i j, (Z i j).natDegree ≤ m+2*r) ∧ Encoded Z (m+2*r) denZ numZ

theorem encoded_factorization {P : Matrix (Fin m) (Fin n) ℚ[X]}
    (L : Matrix (Fin m) (Fin r) ℤ[X]) (W : Matrix (Fin r) (Fin n) ℚ[X])
    (Y : Matrix (Fin n) (Fin r) ℤ[X]) (hP : P = rational L * W) (inverse : W * rational Y = 1)
    (hL : Table L 1 a) (hW : Encoded W 1 d b) (hY : Table Y m c)
    (dw : ∀ i j, (W i j).natDegree ≤ 1) :
    Sized P r d (c+b+(m+1)+r) (d*r) (multiplierBits m r a b c) := by
  obtain ⟨D,N,nz,bound,eq,hN⟩ := hW
  have dl (i j) : (rational L i j).natDegree ≤ 1 :=
    (liftQ_degree (L i j)).le.trans (hL i j).1
  have dy (i j) : (rational Y i j).natDegree ≤ m :=
    (liftQ_degree (Y i j)).le.trans (hY i j).1
  refine ⟨projection W (rational Y),degree_mul dy dw,
    ⟨D,Y*N,nz,bound,?_,hY.mul hN⟩,fun J I =>
      ⟨multiplier (rational L) W (rational Y) J I,projects _ _ _ hP inverse J I,?_,?_⟩⟩
  · rw [rational_mul,eq,Matrix.mul_smul,projection]
  · intro i j
    exact (degree_multiplier _ _ _ dl dw dy J I i j).trans (by omega)
  · refine ⟨D^r,multiplier L N Y J I,pow_ne_zero _ nz,?_,?_,?_⟩
    · rw [abs_pow,pow_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) bound _
    · have sub : (C (D : ℚ) • W).submatrix id I = C (D : ℚ) • W.submatrix id I := rfl
      rw [rational_multiplier,eq,multiplier,sub,Matrix.det_smul,Fintype.card_fin,Int.cast_pow,
        map_pow,multiplier,smul_smul]
    · rw [show m+2*r = r+(m+r) by omega]
      exact multiplier_table hL hN hY J I

def denBits (m n L : ℕ) := reverseWidth m L * n
def reverseBits (m n L : ℕ) := denBits m n L + reverseWidth m L
def numRBits (m n r L : ℕ) := multWidth m L + reverseBits m n L + (m+1) + r
def numZBits (m n r L : ℕ) :=
  multiplierBits m r (rowWidth m L) (reverseBits m n L) (multWidth m L)

variable {H L : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}

theorem lemma66_bits (h : Bounded A B H) (hn : n ≤ 2^L) (hh : H ≤ 2^L) :
    let r := genericRank (PencilBasis.pencil A B)
    Sized (rational (PencilBasis.pencil A B)) r (denBits m n L) (numRBits m n r L)
      (denBits m n L * r) (numZBits m n r L) := by
  have ht : Bounded Aᵀ Bᵀ H := ⟨fun i j => h.ha j i,fun i j => h.hb j i⟩
  obtain ⟨r,E,U,V,rank,_,hP,inv,_,dE,dU,dV,bU,bE,bV,_,_⟩ :=
    basis_and_modulus_bits ht hn hh
  have e : genericRank (PencilBasis.pencil A B) = r :=
    (Matrix.rank_transpose (generic (PencilBasis.pencil A B))).symm.trans rank
  have basis : rational (PencilBasis.pencil A B) = rational Eᵀ * Vᵀ := by
    change (rational (IntegerLift.pencil Aᵀ Bᵀ))ᵀ = _
    rw [hP,transpose_mul]
    rfl
  have split : Vᵀ * rational Uᵀ = 1 := by
    change Vᵀ * (rational U)ᵀ = _
    rw [← transpose_mul,inv,transpose_one]
  have smallE : Table Eᵀ 1 (rowWidth m L) := by
    intro i j
    refine ⟨dE j i,fun k => ?_⟩
    rw [transpose_apply,← Int.natCast_natAbs]
    exact_mod_cast bE j i k
  have smallU : Table Uᵀ m (multWidth m L) := by
    intro i j
    refine ⟨dU j i,fun k => ?_⟩
    rw [transpose_apply,← Int.natCast_natAbs]
    exact_mod_cast bU j i k
  dsimp only
  rw [e]
  exact encoded_factorization Eᵀ Vᵀ Uᵀ basis split smallE (clear_reverse bV dV) smallU
    (fun i j => dV j i)

end
end SLC.RecurrenceProjection
