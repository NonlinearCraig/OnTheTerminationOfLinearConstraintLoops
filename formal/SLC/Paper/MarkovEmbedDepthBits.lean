import SLC.Paper.MarkovEmbedDepth

/-!
# Bit sizes for the displacement-clock input

All clock coefficients are copied from the input, are small constants, or
encode the time bound, except the diagonal entries of F−I. Subtracting one
needs at most one extra bit in the numerator magnitude.
-/

namespace SLC.MarkovEmbed

open AffineThreshold Markov

variable {m n k s : ℕ} {x : ℚ}

private theorem fits_zero : Fits (s+1) 0 := by
  simp [Fits, show 0 < (2:ℕ)^(s+1) from Nat.pow_pos (by decide)]

private theorem fits_one : Fits (s+1) 1 := by simp [Fits]

private theorem fits_neg_one : Fits (s+1) (-1) := by simp [Fits]

private theorem weaken (h : Fits s x) : Fits (s+1) x :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
    h.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

private theorem minus_one (h : Fits s x) : Fits (s+1) (x-1) := by
  have q : Scaled x.den (x.num.natAbs + x.den) (x-1) := by
    refine ⟨x.num-x.den,?_,?_⟩
    · rw [Int.cast_sub,Int.cast_natCast,mul_sub,Rat.den_mul_eq_num,mul_one]
    · apply abs_le.mpr
      omega
  obtain ⟨le,de⟩ := q.reduced x.den_pos
  have num := h.1
  have den := h.2
  unfold Fits
  rw [pow_succ]
  omega

private theorem unpack_data (j : Fin n) :
    unpack n (Pi.single j.castSucc.castSucc 1) = ((Pi.single j 1,0),0) := by
  simp [unpack,strip,Pi.single_apply]
  funext i
  simp [Pi.single_apply]

private theorem unpack_scale :
    unpack n (Pi.single (Fin.last n).castSucc 1) = ((0,1),0) := by
  simp [unpack,strip]
  rfl

private theorem unpack_clock :
    unpack n (Pi.single (Fin.last (n+1)) 1) = ((0,0),1) := by
  simp [unpack,strip]
  rfl

private theorem pack_fits {z : ClockState n} (data : ∀ i, Fits s (z.1.1 i))
    (scale : Fits s z.1.2) (clock : Fits s z.2) (i : Fin (n+2)) :
    Fits s (pack n z i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [pack,append] using clock
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa [pack,append] using scale
    · simpa [pack,append] using data l

variable (P : Loop ℚ (Fin n → ℚ) (Fin m))

private theorem update_eq (k : ℕ) (z : ClockState n) :
    (P.toTime k).F z = ((P.F z.1.1 - z.1.1 + z.1.2 • P.u,0),z.2) := by
  simp [Loop.toTime,Loop.clock,Loop.diff,Loop.homogeneous]

private theorem update_fits (k : ℕ) (hM : ∀ i, Fits s (tableM P i)) (i j : Fin (n+2)) :
    Fits (s+1) (pack n ((P.toTime k).F (unpack n (Pi.single j 1))) i) := by
  have u (l : Fin n) : Fits (s+1) (P.u l) := by
    simpa [tableM,M] using weaken (hM (l.castSucc,Fin.last n))
  have f (l r : Fin n) : Fits s (P.F (Pi.single r 1) l) := by
    simpa [tableM,M] using hM (l.castSucc,r.castSucc)
  rw [update_eq]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [unpack_clock]
    simp only [map_zero,sub_zero,zero_smul,add_zero]
    exact pack_fits (fun _ => fits_zero) fits_zero fits_one _
  · refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [unpack_scale]
      simp only [map_zero,sub_zero,one_smul,zero_add]
      exact pack_fits u fits_zero fits_zero _
    · rw [unpack_data]
      simp only [zero_smul,add_zero]
      refine pack_fits (fun l => ?_) fits_zero fits_zero _
      simp only [Pi.sub_apply,Pi.single_apply]
      split
      · exact minus_one (f l r)
      · rw [sub_zero]
        exact weaken (f l r)

/-- The update table of the clock adds at most one bit. -/
theorem clock_M_fits (k : ℕ) (hM : ∀ i, Fits s (tableM P i)) :
    ∀ i, Fits (s+1) (tableM (flatten (P.toTime k)) i) := by
  rintro ⟨i,j⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · cases j using Fin.lastCases <;> simp [tableM,M,fits_one,fits_zero]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [tableM,M,Matrix.of_apply,Fin.snoc_castSucc,Fin.snoc_last]
      change Fits (s+1) (pack n ((0,0),1) i)
      exact pack_fits (fun _ => fits_zero) fits_zero fits_one _
    · simp only [tableM,M,Matrix.of_apply,Fin.snoc_castSucc]
      exact update_fits P k hM i j

private theorem guard_fits (k : ℕ) (hW : ∀ i, Fits s (tableW P i)) (i : ClockIndex m)
    (j : Fin (n+2)) : Fits (s+1) ((P.toTime k).G i (unpack n (Pi.single j 1))) := by
  have b (l : Fin m) : Fits (s+1) (-P.b l) := by
    simpa [tableW,W] using weaken (hW (l,Fin.last n))
  have g (l : Fin m) (r : Fin n) : Fits (s+1) (P.G l (Pi.single r 1)) := by
    simpa [tableW,W] using weaken (hW (l,r.castSucc))
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun _ => ?_) j) j
  all_goals
    first | rw [unpack_clock] | rw [unpack_scale] | rw [unpack_data]
    rcases i with i | ⟨_|_,_|_⟩ <;>
      simp [Loop.toTime,Loop.clock,Loop.diff,Loop.homogenizedGuard,Loop.fstL,Loop.sndL]
    all_goals first | exact fits_one | exact fits_zero | exact fits_neg_one | exact b _ | exact g _ _

/-- The new guard constants include k, so the width must cover k as well. -/
theorem clock_W_fits (hk : k < 2^s) (hW : ∀ i, Fits s (tableW P i)) :
    ∀ i, Fits (s+1) (tableW (flatten (P.toTime k)) i) := by
  rintro ⟨i,j⟩
  have h : Fits (s+1) (k : ℚ) := by
    have lt : k < 2^(s+1) := hk.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    simp [Fits,lt]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [tableW,W,Fin.snoc_last,flatten]
    rcases (guards m).symm i with l | ⟨_|_,_|_⟩ <;> simp [Loop.toTime,Loop.clock]
    all_goals first | exact fits_one | exact fits_zero | exact fits_neg_one | exact h
  · simp only [tableW,W,Fin.snoc_castSucc]
    exact guard_fits P k hW _ j

theorem depthOrbit_bits (hk : k < 2^s) (hM : ∀ i, Fits s (tableM P i))
    (hW : ∀ i, Fits s (tableW P i)) :
    (depthOrbit P k).fitsBits (entryBudget (m+4) (n+2) (s+1)) :=
  toOrbit_bits _ _ (clock_M_fits P k hM) (clock_W_fits P hk hW)

end SLC.MarkovEmbed
