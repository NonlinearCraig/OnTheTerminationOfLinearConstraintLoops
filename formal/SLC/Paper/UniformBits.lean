import SLC.Paper.UniformProjector

/-! The exponent for Lemma 25 is polynomial in the selected rank, the
input coefficient width and the logarithmic width of the number of
columns. At fixed rank it is affine in the two widths. -/

namespace SLC.Uniform
open Matrix Polynomial PencilBasis Saturated

variable {r s d H b ℓ : ℕ}

def gramBits (b ℓ : ℕ) := ℓ + (1+b+b)
def detBits (r d b : ℕ) := (r + (d+1+b))*r
def rawBits (r b ℓ : ℕ) :=
  (r + (1+b + (r + (1+b + detBits r 2 (gramBits b ℓ))))) + 1
def sampleBits (d b : ℕ) := d+1 + (b+1) + (2*d+1)*d
def factorBits (d b : ℕ) := (2*d+1 + sampleBits d b + 3)*(2*d+1+1)
def normalizedBits (r b ℓ : ℕ) := 1 + factorBits (2*r) (rawBits r b ℓ)

private theorem mul_bits {x y m n : ℕ} (hx : x ≤ 2^m) (hy : y ≤ 2^n) :
    x*y ≤ 2^(m+n) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

private theorem add_bits {x y m : ℕ} (hx : x ≤ 2^m) (hy : y ≤ 2^m) :
    x+y ≤ 2^(m+1) := by
  rw [pow_succ,mul_two]
  exact Nat.add_le_add hx hy

theorem gram_bits (hs : s ≤ 2^ℓ) (hh : H ≤ 2^b) :
    gramHeight s H ≤ 2^(gramBits b ℓ) :=
  mul_bits hs (mul_bits (mul_bits (le_refl (2^1)) hh) hh)

theorem det_bits (r d : ℕ) (hh : H ≤ 2^b) :
    detHeight r d H ≤ 2^(detBits r d b) := by
  unfold detHeight detBits
  rw [pow_mul,pow_add,mul_pow (2^r)]
  exact Nat.mul_le_mul
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le r))
    (Nat.pow_le_pow_left (mul_bits Nat.lt_two_pow_self.le hh) r)

theorem raw_bits (r : ℕ) (hs : s ≤ 2^ℓ) (hh : H ≤ 2^b) :
    rawHeight r s H ≤ 2^(rawBits r b ℓ) := by
  have hg := gram_bits hs hh
  have ha : detHeight (r-1) 2 (gramHeight s H) ≤ 2^(detBits r 2 (gramBits b ℓ)) := by
    apply (det_bits _ _ hg).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.sub_le _ _) _) (Nat.sub_le _ _))
  have h2 := mul_bits (le_refl (2^1)) hh
  apply add_bits
  · apply (det_bits _ _ hg).trans
    apply Nat.pow_le_pow_right (by decide)
    omega
  · exact mul_bits Nat.lt_two_pow_self.le (mul_bits h2
      (mul_bits Nat.lt_two_pow_self.le (mul_bits h2 ha)))

theorem sample_bits (d : ℕ) (hh : H ≤ 2^b) :
    sampleHeight d H ≤ 2^(sampleBits d b) := by
  apply mul_bits (mul_bits Nat.lt_two_pow_self.le (add_bits hh (Nat.pow_pos (by decide))))
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le d

theorem factor_bits (d : ℕ) (hh : H ≤ 2^b) :
    factorHeight d H ≤ 2^(factorBits d b) :=
  smallBound_bits (sample_bits d hh)

theorem normalized_bits (r : ℕ) (hs : s ≤ 2^ℓ) (hh : H ≤ 2^b) :
    normalizedHeight r s H ≤ 2^(normalizedBits r b ℓ) :=
  mul_bits (le_refl (2^1)) (factor_bits (2*r) (raw_bits r hs hh))

theorem uniform_bits {D : Matrix (Fin r) (Fin s) ℤ[X]}
    {g h : ℚ[X]} {K : Matrix (Fin s) (Fin s) ℚ[X]}
    (hd : Degrees D 1) (hh : Heights D (2^b)) (hs : s ≤ 2^ℓ)
    (q : Reduction (D.map liftQ) g K h) :
    ∃ c A a, Normalization K h c A a (2*r) (2^normalizedBits r b ℓ) := by
  obtain ⟨c,A,a,p⟩ := uniform_integral hd hh q
  exact ⟨c,A,a,p.mono (normalized_bits _ hs le_rfl)⟩

theorem uniform_projector (D : Matrix (Fin r) (Fin s) ℤ[X])
    (hd : Degrees D 1) (hh : Heights D (2^b)) (lt : r < s)
    (ne : (gram (D.map liftQ)).det ≠ 0) :
    ∃ g K h c A a, Reduction (D.map liftQ) g K h ∧
      Normalization K h c A a (2*r) (2^normalizedBits r b (s.log2+1)) := by
  obtain ⟨g,K,h,q⟩ := reduce (D.map liftQ) lt ne
  have hs : s ≤ 2^(s.log2+1) :=
    ((Nat.log2_lt (Nat.zero_le r |>.trans_lt lt).ne').mp (Nat.lt_succ_self _)).le
  obtain ⟨c,A,a,p⟩ := uniform_bits hd hh hs q
  exact ⟨g,K,h,c,A,a,q,p⟩

end SLC.Uniform
