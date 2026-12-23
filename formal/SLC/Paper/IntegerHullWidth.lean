import SLC.Paper.IntegerHullBounds

/-!
# Polynomial bit bounds

Take b with all input magnitudes at most 2^b and ρ with r < 2^ρ.
The magnitude widths below are polynomial in n,b,ρ and linear in
b+ρ for fixed n. Signs can be stored separately.
-/

namespace SLC.IntegerHull.Box

open Finset
variable {n r b ρ : ℕ}

def rayExponent (n b : ℕ) := (1 + (4*n+1) + b) * (4*n+1)
def edgeBits (n b ρ : ℕ) := (4*n+1) + ρ + rayExponent n b
def denominatorBits (n b : ℕ) := rayExponent n b * (2*n+1) + 1

theorem bound_pow (n b : ℕ) : bound n (2^b) ≤ 2 ^ rayExponent n b := by
  let m := 4*n+1
  have lt : 2 * m * 2^b < 2 * 2^m * 2^b :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide))
      (Nat.pow_pos (by decide))
  unfold rayExponent
  rw [pow_mul,pow_add 2 (1+(4*n+1)) b,pow_add 2 1 (4*n+1),pow_one]
  exact Nat.pow_le_pow_left lt _

theorem count_pow (n : ℕ) (hr : r < 2^ρ) : 4*n+1+r < 2^(4*n+1+ρ) := by
  let m := 4*n+1
  rw [pow_add]
  calc
    m + r ≤ m * (r+1) := by
      have := Nat.mul_le_mul_right r (show 1 ≤ m by unfold m; omega)
      rw [mul_add,mul_one]
      omega
    _ < 2^m * (r+1) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.succ_pos _)
    _ ≤ _ := Nat.mul_le_mul_left _ hr

theorem intBound_lt (n b : ℕ) (hr : r < 2^ρ) :
    intBound n r (2^b) < 2 ^ edgeBits n b ρ := by
  rw [intBound,edgeBits,pow_add]
  exact (Nat.mul_le_mul_left _ (bound_pow n b)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (count_pow n hr) (Nat.pow_pos (by decide)))

theorem denominator_lt (n b : ℕ) :
    bound n (2^b) ^ (2*n+1) < 2 ^ denominatorBits n b := by
  unfold denominatorBits
  rw [pow_succ 2 (rayExponent n b * (2*n+1)),pow_mul 2 (rayExponent n b) (2*n+1)]
  have p : 0 < (2 ^ rayExponent n b) ^ (2*n+1) :=
    Nat.pow_pos (Nat.pow_pos (by decide))
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (bound_pow n b) (2*n+1))
  omega

/-- Bit-length form of the depth conclusion of Theorem 42. -/
theorem denominator_bits (P : Rows n r) (h : Height P (2^b)) :
    ∃ q : ℕ, 0 < q ∧ q < 2 ^ denominatorBits n b ∧
      ∀ m : ℕ, 0 < m → q ∣ m → ∀ k : ℕ,
        IntegerRank (Grid.OnGrid P m) k ↔ Depth (Separations.Over ℚ P) (k+1) := by
  obtain ⟨q,hq,small,keep⟩ := short_denominator P (Nat.pow_pos (by decide)) h
  exact ⟨q,hq,small.trans_lt (denominator_lt n b),keep⟩

def Fits (width : ℕ) (z : ZEdge n) :=
  (∀ j, (z.1 j).natAbs < 2^width) ∧ ∀ j, (z.2 j).natAbs < 2^width

theorem Bounded.fits {x : ZEdge n} (h : Bounded (intBound n r (2^b)) x)
    (hr : r < 2^ρ) : Fits (edgeBits n b ρ) x :=
  ⟨fun j => (h.1 j).trans_lt (intBound_lt n b hr),
    fun j => (h.2 j).trans_lt (intBound_lt n b hr)⟩

/-- In the all-depth equivalence the same bounded list works for every k. -/
theorem augmentation_bits (P : Rows n r) (h : Height P (2^b)) (hr : r < 2^ρ) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Fits (edgeBits n b ρ) (v i)) ∧
      ∀ k : ℕ, IntegerRank P.Step k ↔
        ∃ a b, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  obtain ⟨I,inst,v,size,ok,keep⟩ := bounded_augmentation P (Nat.pow_pos (by decide)) h
  exact ⟨I,inst,v,size,fun i => ⟨(ok i).1,(ok i).2.fits hr⟩,keep⟩

/-- The integer points in an infinite-depth certificate each require
only the stated number of magnitude bits per coordinate. -/
theorem certificate_bits (P : Rows n r) (h : Height P (2^b)) (hr : r < 2^ρ) :
    ¬ Ranking.HasDepth P.Step ↔
      ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
        Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Fits (edgeBits n b ρ) (v i)) ∧
        ∀ k : ℕ, ¬ ∃ a b, Chain.Rank (K := ℚ)
          (Aux.edge P (fun i => liftPair (v i)) 1) (k+1) a b := by
  constructor
  · intro no
    obtain ⟨I,inst,v,small,ok,keep⟩ := augmentation_bits P h hr
    exact ⟨I,inst,v,small,ok,fun k rank => no ⟨k,(keep k).mpr rank⟩⟩
  · rintro ⟨I,inst,v,small,ok,no⟩
    exact (infinite_certificate P).mpr ⟨I,inst,v,small,fun i => (ok i).1,no⟩

end SLC.IntegerHull.Box
