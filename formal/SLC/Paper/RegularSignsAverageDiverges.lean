import SLC.Paper.RegularSignsAverageTrace

/-! # Divergence of coordinates survives normalized averaging -/

namespace SLC.RegularSigns.Shift.Average
open Finset
open RegularSigns.Polynomial (BoundedSum)
noncomputable section

variable {β η : ℝ} {u : Seq} {A : ℕ → Obs}

theorem trace_diverges (he : 0 < η) (hb : 0 < β) (sum : η+β = 1)
    (init : A 0 = initial) (good : ∀ m, Good m (A m))
    (cnt : ∀ m, A (m+1) (count β) = A m (avg η β (count β)))
    (pref : ∀ m, A (m+1) (acc β u) = A m (avg η β (acc β u)))
    (next : ∀ m, A (m+1) u = A m (avg η β u))
    (ok : OK β u) (div : ¬ BoundedSum u) : ¬ BoundedSum (trace A u) := by
  have h : β < 1 := by linarith only [sum,he]
  have diff : η = 1-β := by linarith only [sum]
  have one : avg η β (count β) = count β := by
    funext j
    exact diff.symm ▸ (show (1-β) * total β (count β) (j+1) = count β j by
      rw [count_total hb h]; exact (if_pos h).symm)
  have mass (m : ℕ) : A m (count β) = 1 := by
    induction m with
    | zero => rw [init]; exact if_pos h
    | succ m ih => rw [cnt,one,ih]
  let G (n : ℕ) := A n (acc β u)
  let z := trace A u
  have lower (n : ℕ) : ∑ j ∈ range n, u j ≤ G n := by
    let c := ∑ j ∈ range n, u j
    have nn := (good n).nn (acc β u - c • count β) (by
      intro m hm
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,acc,count,if_pos h,mul_one,sub_nonneg]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => ok.1 i))
    rw [map_sub,map_smul,mass,smul_eq_mul,mul_one] at nn
    exact sub_nonneg.mp nn
  have recursor : η • avg η β (acc β u) =
      η • acc β u + η • u + β • avg η β u := by
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,avg]
    have eq := ok.acc_total hb h j
    rw [← diff] at eq
    rw [eq]
    ring
  have step (n : ℕ) : η * G (n+1) = η * G n + η * z n + β * z (n+1) := by
    have p := congrArg (A n) recursor
    simp only [map_add,map_smul,smul_eq_mul,← pref,← next] at p
    exact p
  have base : G 0 = 0 := by
    unfold G
    rw [init]
    change acc β u 0 = 0
    simp [acc]
  have total_eq (n : ℕ) : η * G n =
      η * (∑ j ∈ range n, z j) + β * (∑ j ∈ range n, z (j+1)) := by
    induction n with
    | zero => simp [base]
    | succ n ih => rw [step,ih,sum_range_succ,sum_range_succ]; ring
  rintro ⟨M,bd⟩
  apply div
  refine ⟨M / η,fun n => ?_⟩
  apply (lower n).trans
  rw [le_div_iff₀ he,mul_comm,total_eq]
  have small : ∑ j ∈ range n, z (j+1) ≤ M := by
    have p : ∑ j ∈ range (n+1), z j ≤ M := bd _
    rw [sum_range_succ'] at p
    exact (le_add_of_nonneg_right ((good 0).nn u (fun i _ => ok.1 i))).trans p
  exact (add_le_add (mul_le_mul_of_nonneg_left (bd n) he.le)
    (mul_le_mul_of_nonneg_left small hb.le)).trans_eq (by rw [← add_mul,sum,one_mul])

end
end SLC.RegularSigns.Shift.Average
