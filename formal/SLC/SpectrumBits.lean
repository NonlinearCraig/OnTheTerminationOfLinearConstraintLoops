import SLC.SpectrumRows
import SLC.Paper.Denominator

/-!
# The integer data length for a prescribed pair of bounds

Use the signed binary length convention from the denominator example.
The storage bound counts every matrix entry, including zeros.
-/
namespace SLC.Spectrum
open Denominator (signedBits)

variable {n r : ℕ} {t : Option ℕ} {M D : ℕ}

def payload (P : Rows n r) : ℕ :=
  ∑ i, (signedBits (P.rhs i) + ∑ j, (signedBits (P.A i j) + signedBits (P.B i j)))

def lengthBound (d t : Option ℕ) :=
  126 * ((d.getD 0).log2 + 2*(t.getD 0).log2 + 6)

def Small (P : Rows n r) (M : ℕ) (t : Option ℕ) :=
  (∀ i j, |P.A i j| ≤ cost M t) ∧ (∀ i j, |P.B i j| ≤ cost M t) ∧
  ∀ i, |P.rhs i| ≤ cost M t

private theorem width (a : ℕ) : a < 2^(a.log2+1) := by
  by_cases h : a = 0
  · rw [h]; decide
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

private theorem single {z : ℤ} (h : |z| ≤ cost M t) (hd : M ≤ D) :
    signedBits z ≤ D.log2 + 2*(t.getD 0).log2 + 6 := by
  let T := t.getD 0
  let X := 2^(D.log2+1)
  let Y := 2^(T.log2+1)
  have x : M < X := hd.trans_lt (width D)
  have y : T+1 ≤ Y := width T
  have yy := Nat.pow_le_pow_left y 2
  have a : X ≤ X*Y^2 := Nat.le_mul_of_pos_right X (Nat.pow_pos (by omega))
  have b : Y^2 ≤ X*Y^2 := Nat.le_mul_of_pos_left _ (by omega)
  have top : z.natAbs ≤ M+(T+1)^2+2 := by
    unfold cost at h
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have e : 2^(D.log2 + 2*T.log2 + 5) = X*Y^2*4 := by
    rw [show D.log2+2*T.log2+5 = (D.log2+1)+(T.log2+1)*2+2 by omega,
      pow_add,pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
  unfold signedBits
  by_cases zero : z.natAbs = 0
  · simp only [zero,show (0 : ℕ).log2 = 0 by decide]
    omega
  have le : z.natAbs.log2 < D.log2 + 2*T.log2 + 5 := by
    rw [Nat.log2_lt zero,e]
    omega
  change z.natAbs.log2 + 2 ≤ D.log2 + 2*T.log2 + 6
  omega

theorem payload_le {P : Rows n r} {d : Option ℕ} (hn : n ≤ 4) (hr : r ≤ 14)
    (h : Small P M t) (hm : M ≤ d.getD 0) : payload P ≤ lengthBound d t := by
  let b := (d.getD 0).log2 + 2*(t.getD 0).log2 + 6
  have row (i : Fin r) : signedBits (P.rhs i) +
      (∑ j, (signedBits (P.A i j) + signedBits (P.B i j))) ≤ 9*b := by
    have bound (j : Fin n) : signedBits (P.A i j) + signedBits (P.B i j) ≤ b+b :=
      Nat.add_le_add (single (h.1 i j) hm) (single (h.2.1 i j) hm)
    have total := Finset.sum_le_card_nsmul Finset.univ _ (b+b) (fun j _ => bound j)
    simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
    have rhs : signedBits (P.rhs i) ≤ b := single (h.2.2 i) hm
    have := total.trans (Nat.mul_le_mul_right (b+b) hn)
    omega
  have total := Finset.sum_le_card_nsmul Finset.univ _ (9*b) (fun i _ => row i)
  simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  exact total.trans ((Nat.mul_le_mul_right (9*b) hr).trans (by unfold lengthBound; dsimp only [b]; omega))

end SLC.Spectrum
