import SLC.Paper.RegularSignsAverageDiverges
import SLC.Paper.RegularSignsMobius
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Strict rate compression and unconditional regularization (Lemma 65)

Average all window coordinates together with the optional prefix sums
and a mass coordinate. The overlap identities give the transformed
polynomial equations. Apply ordinary existence to this new system and
transfer its regular witness back through the change of rate.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
open RegularSigns.Polynomial (BoundedSum)
noncomputable section

variable {I L : Type} [Fintype L]

namespace Average

theorem transformed (Q : I → L → ℝ[X]) (v : L → Seq) {b : ℕ}
    (deg : ∀ i j, (Q i j).natDegree ≤ b) (input : Input Q v)
    {η β : ℝ} (he : 0 < η) (hb : 0 < β) (norm : β < 1 → η+β = 1)
    (ok : ∀ j, OK β (v j)) :
    ∃ u : L → Seq, Input (fun i j => warp η β b (Q i j)) u ∧
      ∀ j, ¬ BoundedSum (v j) → η+β = 1 ∧ ¬ BoundedSum (u j) := by
  let f : Unit ⊕ L ⊕ L × Fin (b+1) → Seq := Sum.elim (fun _ => count β)
    (Sum.elim (fun j => acc β (v j)) (fun a => lag a.2.val (v a.1)))
  have ready : ∀ d, OK β (f d) := by
    rintro (_|j|⟨j,i⟩)
    · exact count_ok hb
    · exact (ok j).acc_ok hb
    · exact (ok j).lag_ok hb i.val
  obtain ⟨A,init,good,step⟩ := iterate he hb f ready
  have tracked (j) : Tracks η β b A (v j) :=
    fun i hi m => step m (.inr (.inr (j,⟨i,Nat.lt_succ_of_le hi⟩)))
  have next (j m) : A (m+1) (v j) = A m (avg η β (v j)) :=
    tracked j 0 (Nat.zero_le _) m
  refine ⟨fun j => trace A (v j),⟨kernel tracked ok hb deg input.1,?_,?_⟩,?_⟩
  · exact fun j m => (good m).nn _ (fun n _ => (ok j).1 n)
  · intro j m
    refine ⟨m+1,Nat.le_succ _,?_⟩
    change 0 < A (m+1) (v j)
    rw [next]
    exact (good m).pos _ fun n _ => mul_pos he ((ok j).positive hb (input.2.2 j) _)
  intro j div
  have eq := norm ((ok j).divergent div)
  exact ⟨eq,trace_diverges he hb eq init good (fun m => step m (.inl ()))
    (fun m => step m (.inr (.inl j))) (next j) (ok j) div⟩

end Average

variable [Fintype I]

theorem compress (ord : Ordinary I L) (Q : I → L → ℝ[X]) (v : L → Seq) (r : ℝ)
    (input : Input Q v) (hr : 0 < r) (wt : Weighted v r) :
    ∃ t, Witness Q v t ∧ (∀ a ∈ t, a < r) := by
  let β := r⁻¹
  let η := if β < 1 then 1-β else 1
  have hb : 0 < β := inv_pos.mpr hr
  have he : 0 < η := by unfold η; split; exact sub_pos.mpr ‹_›; exact zero_lt_one
  have norm (h : β < 1) : η+β = 1 := by rw [show η = 1-β from if_pos h,sub_add_cancel]
  let b := ∑ i, ∑ j, (Q i j).natDegree
  have deg (i j) : (Q i j).natDegree ≤ b := by
    have a : (Q i j).natDegree ≤ ∑ j, (Q i j).natDegree :=
      single_le_sum (f := fun j => (Q i j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact a.trans (single_le_sum (f := fun i => ∑ j, (Q i j).natDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  obtain ⟨u,valid,div⟩ := Average.transformed Q v deg input he hb norm
    (fun j => ⟨input.2.1 j,wt j⟩)
  obtain ⟨t,w⟩ := ord _ u valid
  simpa only [β,inv_inv] using unwarp he hb deg div w

/-- For any finite polynomial matrix there is a prescribed-support regular
solution, with at most one rate per column. -/
theorem ordinary (I J : Type) [Fintype I] [Fintype J] : Ordinary I J :=
  regularization_of_compression fun _ _ _ => compress

end
end SLC.RegularSigns.Shift
