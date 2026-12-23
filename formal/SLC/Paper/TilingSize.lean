import SLC.Paper.TilingRows

/-!
# Fixed layout and logarithmic coefficient size in Theorem 48

The dimensions depend only on the fixed set of tile types. All bounds
below include the offsets and both sides of the transition.
-/

namespace SLC.Tiling

def rowCount (b : ℕ) := 75 + 6*b + 2*b^2
def cap (b W : ℕ) := 12 + 2*b + 4*W + 4*N W

namespace Family

open Lin

variable {b : ℕ} (W : ℕ)

theorem bits_length (s v : Bool) : (bits (b := b) s v).length = b*2 :=
  every_length _ (fun _ => rfl)

theorem pairs_length (rule : Fin b → Fin b → Bool) (v : Bool) (l : Lin b) :
    (pairs rule W v l).length = b * (b*1) := by
  apply every_length
  intro i
  apply every_length
  intro j
  unfold forbid
  split <;> rfl

theorem row_count (T : Table b) : (compile T W).length = rowCount b := by
  simp only [compile,ends,moves,tileRows,axisBox,clockRows,flagRows,cornerRow,
    List.length_append,bits_length,pairs_length,binary,within,eq,le,List.length_cons,
    List.length_nil,rowCount]
  ring

private theorem bits_fit (s v : Bool) : Fits (cap b W) (bits (b := b) s v) := by
  simp [bits,binary,bitAt,var,cn,cap]
  omega

private theorem pairs_fit (rule : Fin b → Fin b → Bool) (v : Bool) (i : Fin 14) :
    Fits (cap b W) (pairs rule W v (reg false i)) := by
  rw [pairs,fits_every]
  intro j
  rw [fits_every]
  intro k
  unfold forbid
  split <;> simp [reg,bitAt,var,cn,add,allowance,mul,cap]
  omega

private theorem ends_fit (s : Bool) : Fits (cap b W) (ends (b := b) W s) := by
  have pos := bits_fit (b := b) W s false
  simp only [ends,fits_append,pos, and_true]
  simp [clockRows,within,binary,tolerance,cap,reg,var,cn,mul,add,sub,
    Int.natAbs_mul,Int.natAbs_pow,N]
  omega

private theorem moves_fit (b : ℕ) : Fits (cap b W) (moves b) := by
  simp [moves,eq,digitForm,weighted,reg,var,cn,add,mul,cap]
  omega

private theorem tiles_fit (T : Table b) : Fits (cap b W) (tileRows T W) := by
  have u := bits_fit (b := b) W false true
  have h := pairs_fit W T.H false 13
  have v := pairs_fit W T.V true 10
  simp only [tileRows,fits_append,u,h,v,true_and]
  simp [axisBox,flagRows,cornerRow,within,binary,countOnes,weighted,allowance,
    reg,bitAt,var,cn,add,sub,mul,cap]
  omega

theorem compile_fit (T : Table b) : Fits (cap b W) (compile T W) := by
  simp only [compile,fits_append]
  exact ⟨ends_fit W false,ends_fit W true,moves_fit W b,tiles_fit W T⟩

end Family

/-- If the side and alphabet size each fit in k bits, every coefficient
magnitude fits in 2k+5 bits. The signed width can be taken to be 2k+6. -/
theorem cap_bits {W b k : ℕ} (hs : W < 2^k) (hb : b < 2^k) : cap b W < 2^(2*k+5) := by
  have sqle := Nat.pow_le_pow_left hs.le 2
  have pos : 1 ≤ (2 : ℕ)^k := Nat.pow_pos (by decide)
  have big : 2^k ≤ ((2 : ℕ)^k)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ pos
  rw [pow_add,mul_comm 2 k,pow_mul,show (2 : ℕ)^5 = 32 from rfl,cap,N]
  omega

end SLC.Tiling
