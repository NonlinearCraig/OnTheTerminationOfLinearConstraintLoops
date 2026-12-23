import SLC.Paper.RegularSignsAverage
import SLC.Paper.RegularSignsAverageCone

/-! # Positive discounted sums and prefix coordinates in Lemma 65 -/

namespace SLC.RegularSigns.Shift.Average
open Finset Filter Topology
open RegularSigns.Polynomial (BoundedSum)
noncomputable section

variable {β : ℝ} {u : Seq}

def OK (β : ℝ) (u : Seq) := (∀ n, 0 ≤ u n) ∧ BoundedSum (fun n => β^n * u n)

def part (β : ℝ) (u : Seq) (j N : ℕ) := ∑ i ∈ range N, β^i * u (j+i)

def total (β : ℝ) (u : Seq) (j : ℕ) := ⨆ N, part β u j N

theorem OK.upper (ok : OK β u) (hb : 0 < β) (j : ℕ) :
    BddAbove (Set.range (part β u j)) := by
  obtain ⟨M,hM⟩ := ok.2
  refine ⟨M / β^j,?_⟩
  rintro _ ⟨N,rfl⟩
  rw [le_div_iff₀ (pow_pos hb j),mul_comm,part,mul_sum]
  have h := hM (j+N)
  rw [sum_range_add] at h
  apply le_trans _ (le_trans (le_add_of_nonneg_left
    (sum_nonneg (s := range j) (fun i _ => mul_nonneg (pow_pos hb i).le (ok.1 i)))) h)
  exact le_of_eq (sum_congr rfl fun i _ => by rw [pow_add,mul_assoc])

theorem OK.limit (ok : OK β u) (hb : 0 < β) (j : ℕ) :
    Tendsto (part β u j) atTop (𝓝 (total β u j)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ?_) (ok.upper hb j)
  rw [part,part,sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (pow_pos hb _).le (ok.1 _))

theorem OK.split (ok : OK β u) (hb : 0 < β) (j : ℕ) :
    total β u j = u j + β * total β u (j+1) := by
  have h : (fun n => part β u j (n+1)) = fun n => u j + β * part β u (j+1) n := by
    funext n
    rw [part,sum_range_succ',pow_zero,one_mul,Nat.add_zero,add_comm,part,mul_sum]
    exact congrArg (u j + ·) (sum_congr rfl fun i _ => by
      rw [pow_succ',mul_assoc,show j+(i+1) = j+1+i by omega])
  apply tendsto_nhds_unique ((ok.limit hb j).comp (tendsto_add_atTop_nat 1))
  rw [Function.comp_def,h]
  exact tendsto_const_nhds.add ((ok.limit hb _).const_mul _)

theorem OK.positive (ok : OK β u) (hb : 0 < β)
    (often : ∀ N, ∃ n ≥ N, 0 < u n) (j : ℕ) : 0 < total β u j := by
  obtain ⟨n,hn,h⟩ := often j
  apply lt_of_lt_of_le _ (le_ciSup (ok.upper hb j) (n-j+1))
  unfold part
  apply lt_of_lt_of_le _ (single_le_sum
    (f := fun i => β^i * u (j+i)) (fun i _ => mul_nonneg (pow_pos hb i).le (ok.1 _))
    (mem_range.mpr (Nat.lt_succ_self (n-j))))
  change 0 < β^(n-j) * u (j+(n-j))
  rw [Nat.add_sub_of_le hn]
  exact mul_pos (pow_pos hb _) h

theorem OK.divergent (ok : OK β u) (div : ¬ BoundedSum u) : β < 1 := by
  by_contra! h
  obtain ⟨M,hM⟩ := ok.2
  exact div ⟨M,fun n => (sum_le_sum (s := range n) fun i _ =>
    le_mul_of_one_le_left (ok.1 i) (one_le_pow₀ h)).trans (hM n)⟩

def count (β : ℝ) : Seq := fun _ => if β < 1 then 1 else 0

def acc (β : ℝ) (u : Seq) : Seq := fun n => if β < 1 then ∑ i ∈ range n, u i else 0

theorem count_ok (hb : 0 < β) : OK β (count β) := by
  by_cases h : β < 1
  · refine ⟨fun _ => by simp [count,h],(1-β)⁻¹,fun n => ?_⟩
    simp only [count,if_pos h,mul_one]
    rw [← one_div,le_div_iff₀ (sub_pos.mpr h),sum_mul]
    have aux (i : ℕ) : β^i * (1-β) = β^i - β^(i+1) := by rw [mul_sub,mul_one,pow_succ]
    simp only [aux,sum_range_sub',pow_zero]
    exact sub_le_self _ (pow_pos hb _).le
  exact ⟨fun _ => by simp [count,h],0,by simp [count,h]⟩

theorem count_total (hb : 0 < β) (h : β < 1) (j : ℕ) :
    (1-β) * total β (count β) j = 1 := by
  have eq : total β (count β) (j+1) = total β (count β) j := rfl
  have p := (count_ok hb).split hb j
  rw [eq,show count β j = 1 from if_pos h] at p
  linarith only [p]

theorem OK.acc_ok (ok : OK β u) (hb : 0 < β) : OK β (Average.acc β u) := by
  by_cases h : β < 1
  · let G (n : ℕ) := ∑ i ∈ range n, u i
    have nn (n : ℕ) : 0 ≤ G n := sum_nonneg fun _ _ => ok.1 _
    obtain ⟨M,upper⟩ := ok.2
    refine ⟨fun n => by simpa only [Average.acc,if_pos h] using nn n,
      β*M / (1-β),fun n => ?_⟩
    simp only [Average.acc,if_pos h]
    change ∑ i ∈ range n, β^i * G i ≤ _
    rw [le_div_iff₀ (sub_pos.mpr h)]
    have tel : (∑ i ∈ range n, β^i * G i) * (1-β) =
        β * (∑ i ∈ range n, β^i * u i) - β^n * G n := by
      induction n with
      | zero => simp [G]
      | succ n ih =>
        rw [sum_range_succ,sum_range_succ,add_mul,ih,pow_succ,
          show G (n+1) = G n + u n from sum_range_succ _ _]
        ring
    rw [tel]
    exact (sub_le_self _ (mul_nonneg (pow_pos hb n).le (nn n))).trans
      (mul_le_mul_of_nonneg_left (upper n) hb.le)
  exact ⟨fun _ => by simp [Average.acc,h],0,by simp [Average.acc,h]⟩

theorem OK.acc_total (ok : OK β u) (hb : 0 < β) (h : β < 1) (j : ℕ) :
    (1-β) * total β (acc β u) (j+1) =
      acc β u j + u j + β * total β u (j+1) := by
  have next (i) : Average.acc β u (i+1) = Average.acc β u i + u i := by
    simp only [Average.acc,if_pos h,sum_range_succ]
  have sum : total β (Average.acc β u) (j+1) = total β (Average.acc β u) j + total β u j := by
    apply tendsto_nhds_unique ((ok.acc_ok hb).limit hb _)
    have eq : part β (Average.acc β u) (j+1) =
        fun n => part β (Average.acc β u) j n + part β u j n := by
      funext n
      simp only [part,show ∀ i, j+1+i = j+i+1 by intro i; omega,next,mul_add,sum_add_distrib]
    rw [eq]
    exact ((ok.acc_ok hb).limit hb _).add (ok.limit hb _)
  linarith only [sum,(ok.acc_ok hb).split hb j,ok.split hb j]

end
end SLC.RegularSigns.Shift.Average
