import SLC.Paper.TilingEdge

/-!
# From a square tiling to a full integer path

The registers contain the remaining suffix of the tile word and the
suffix W places later. Their values, and a common scale absorbing every
off-time pin, are part of the state, not the output coefficients.
-/

namespace SLC.Tiling

open Selectors TimedRows

variable {b W : ℕ} {T : Table b}

def pad (W : ℕ) (d : ℕ → Fin b) (j : ℕ) : Fin b :=
  if j < N W then d j else ⟨0,Nat.zero_lt_of_lt (d 0).isLt⟩

theorem padded {d : ℕ → Fin b} (hw : 2 ≤ W) (hd : Listing T W d) :
    Listing T W (pad W d) := by
  intro j hj
  obtain ⟨h,v,c⟩ := hd j hj
  refine ⟨fun hc => ?_,fun hr => ?_,?_⟩
  · simpa [pad,hj,(across hw hj hc).1] using h hc
  · simpa [pad,hj,(down hw hr).1] using v hr
  · simpa [pad,hj] using c

/-- The least significant digit is read first. -/
def suffix (d : ℕ → Fin b) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (b : ℤ)*suffix d (j+1) n + (d j).val

theorem suffix_nonneg (d : ℕ → Fin b) (j n : ℕ) : 0 ≤ suffix d j n := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg b) (ih (j+1))) (Int.natCast_nonneg _)

theorem suffix_sum (d : ℕ → Fin b) (j n : ℕ) :
    suffix d j n = ∑ i ∈ Finset.range n, (b : ℤ)^i * ((d (j+i)).val : ℤ) := by
  induction n generalizing j with
  | zero => simp [suffix]
  | succ n ih =>
    rw [suffix,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_succ',mul_assoc,Nat.add_zero,pow_zero,one_mul]
    refine congrArg (· + ((d j).val : ℤ)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show j+1+i = j+(i+1) by omega]

def word (W : ℕ) (d : ℕ → Fin b) (j : ℕ) : ℤ := suffix d j (N W-j)

theorem word_nonneg (W : ℕ) (d : ℕ → Fin b) (j : ℕ) : 0 ≤ word W d j :=
  suffix_nonneg _ _ _

theorem word_step (W : ℕ) (d : ℕ → Fin b) (j : ℕ) :
    word W (pad W d) j = (b : ℤ)*word W (pad W d) (j+1)+(pad W d j).val := by
  unfold word
  by_cases hj : j < N W
  · rw [show N W-j = N W-(j+1)+1 by omega,suffix]
  · rw [show N W-j = 0 by omega,show N W-(j+1) = 0 by omega]
    simp [suffix,pad,hj]

def scale (W : ℕ) (d : ℕ → Fin b) : ℤ :=
  1 + ∑ j ∈ Finset.range (N W+1), (word W d j + word W d (j+W))

theorem room (W : ℕ) (d : ℕ → Fin b) {j : ℕ} (hj : j ≤ N W) :
    1 ≤ scale W d ∧ word W d j ≤ scale W d ∧ word W d (j+W) ≤ scale W d := by
  let f i := word W d i + word W d (i+W)
  have hn (i : ℕ) : 0 ≤ f i := add_nonneg (word_nonneg _ _ _) (word_nonneg _ _ _)
  have le : f j ≤ ∑ i ∈ Finset.range (N W+1), f i :=
    Finset.single_le_sum (fun i _ => hn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have A := word_nonneg W d j
  have C := word_nonneg W d (j+W)
  change 1 ≤ 1+(∑ i ∈ Finset.range (N W+1), f i) ∧
    word W d j ≤ 1+(∑ i ∈ Finset.range (N W+1), f i) ∧
    word W d (j+W) ≤ 1+(∑ i ∈ Finset.range (N W+1), f i)
  change word W d j + word W d (j+W) ≤ _ at le
  omega

def point (W : ℕ) (d : ℕ → Fin b) (j : ℕ) : State b :=
  ⟨j,Clock.full (scale W d) j,word W d j,word W d (j+W),word W d W,0,
    Axis.mark W (j/W),Axis.mark W (j%W),hot (d j),hot (d (j+W))⟩

theorem point_bound (hw : 2 ≤ W) (d : ℕ → Fin b) {j : ℕ} (hj : j ≤ N W) :
    Bound W (point W d j) := by
  obtain ⟨hs,a,c⟩ := room W d hj
  have z := (room W d (side_lt hw).le).2.1
  have hz := word_nonneg W d W
  have ha := word_nonneg W d j
  have hc := word_nonneg W d (j+W)
  refine ⟨⟨Int.natCast_nonneg j,Int.ofNat_le.mpr hj⟩,Clock.full_valid hs hj,⟨ha,hc⟩,
    ?_,?_,by unfold bit point; simp,Int.natCast_nonneg _,box_hot _⟩
  · change near (word W d (j+W)) (word W d W) ((j : ℤ)*scale W d)
    by_cases h : j = 0
    · simp [h]
    · have h' : 1 ≤ (j : ℤ) := by omega
      have slack := le_mul_of_one_le_left (show 0 ≤ scale W d by omega) h'
      unfold near
      omega
  · change near (word W d j) (word W d W) (Clock.slack W (Clock.full (scale W d) j))
    by_cases h : j = W
    · simp [h,Clock.full_slack]
    · have slack := Clock.off_time hs h
      unfold near
      omega

theorem point_local (hw : 2 ≤ W) {d : ℕ → Fin b} (hd : Listing T W d) {j : ℕ}
    (hj : j < N W) : Local T W (point W d j) (point W d (j+1)) 0 := by
  have hr := row_lt hw hj
  have hc := Nat.mod_lt j (by omega : 0 < W)
  obtain ⟨h,v,c⟩ := hd _ hj
  obtain ⟨rbox,rf⟩ := Axis.mark_valid hr
  obtain ⟨cbox,cf⟩ := Axis.mark_valid hc
  refine ⟨box_hot _,rbox,cbox,(near_zero _ _).mpr (valid_hot _).2,
    (near_zero _ _).mpr (valid_hot _).2, (near_zero _ _).mpr ?_,rf,cf,
    (pair_iff hc).mpr h,(pair_iff hr).mpr v,(corner_iff hw hr hc).mpr c⟩
  change (j : ℤ) = (W : ℤ)*↑(j/W)+↑(j%W)
  exact_mod_cast (Nat.div_add_mod j W).symm

theorem path_of_tiled (hw : 2 ≤ W) (tile : Tiled T W) : Path (Edge T W) (N W) := by
  obtain ⟨d,hd⟩ := (listing_iff T hw).mp tile
  let a := pad W d
  refine ⟨point W a,fun j hj =>
    ⟨point_bound hw _ hj.le,point_bound hw _ hj,Int.natCast_succ j,
      Clock.full_tick _ _,?_,?_,rfl,rfl,?_⟩⟩
  · simpa [point] using word_step W d j
  · simp only [point,digit_hot,show j+1+W = j+W+1 by omega]
    exact word_step W d (j+W)
  · have zero : relax W (point W a j).δ = 0 := by simp [point,relax]
    rw [zero]
    exact point_local hw (padded hw hd) hj

theorem full_iff (hw : 2 ≤ W) : Path (Edge T W) (N W) ↔ Tiled T W :=
  ⟨tiled_of_path hw,path_of_tiled hw⟩

end SLC.Tiling
