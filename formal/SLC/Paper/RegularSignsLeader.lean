import SLC.Paper.RegularSignsDegree
import SLC.Paper.RegularSignsAverageComplete

/-! # Leading coordinates for the bounded-degree replacement -/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {μ : ℝ} {t : Finset ℝ} {x : Seq}

/-- A nonzero positive-rate block has a strict exponential margin in one
of the two signs. The sign need not be known in advance. -/
theorem Block.strict (h : Block μ x) (hp : 0 < μ) (ne : x ≠ 0) :
    Margin μ 0 x ∨ Margin μ 0 (-x) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨g,inv⟩ := Mobius.inverse zero_lt_one zero_lt_one hp m
  rcases (Mobius.classify zero_lt_one zero_lt_one hp inv le_rfl
      (show Mobius.Killed μ m x from hm)).2 with z|pos|neg
  · exact (ne z).elim
  · exact .inl pos.1
  exact .inr neg.1

private theorem margin_negligible (hp : 0 < μ) (h : Margin μ 0 x) (small : Minor μ 0 x) :
    False := by
  obtain ⟨c,hc,N,hN⟩ := h
  obtain ⟨M,hM⟩ := small _ (half_pos hc)
  let n := N+M+1
  have eq := (hN n (by unfold n; omega)).trans
    ((le_abs_self _).trans (hM n (by unfold n; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hc)
    (monomial_pos hp 0 (by unfold n; omega : 0 < n))).not_ge eq

theorem leader (u : ℝ → Seq) (pos : ∀ a ∈ t, 0 < a) (h : ∀ a ∈ t, Block a (u a))
    (hm : μ ∈ t) (margin : Margin μ 0 (∑ a ∈ t, u a)) :
    ∃ s ∈ t, μ ≤ s ∧ Margin s 0 (u s) ∧ (∀ a ∈ t, s < a → u a = 0) := by
  classical
  have ne : (t.filter fun s => u s ≠ 0).Nonempty := by
    by_contra no
    apply margin_negligible (pos _ hm) margin
    exact Mobius.minor_sum u id (pos _ hm) pos h fun a ha nz =>
      (no ⟨a,mem_filter.mpr ⟨ha,nz⟩⟩).elim
  obtain ⟨s,hs,top⟩ := exists_max_image _ id ne
  obtain ⟨mem,nz⟩ := mem_filter.mp hs
  have earlier (a : ℝ) (ha : a ∈ t) (ne : u a ≠ 0) : a ≤ s :=
    top _ (mem_filter.mpr ⟨ha,ne⟩)
  refine ⟨s,mem,?_,?_,fun a ha lt => Classical.byContradiction fun nd =>
    lt.not_ge (earlier a ha nd)⟩
  · by_contra! lt
    exact margin_negligible (pos _ hm) margin (Mobius.minor_sum u id (pos _ hm) pos h
      fun a ha ne => (earlier _ ha ne).trans_lt lt)
  rcases (h _ mem).strict (pos _ mem) nz with p|q
  · exact p
  have small : Minor s 0 (∑ a ∈ t.erase s, u a) := Mobius.minor_sum u id (pos _ mem)
    (fun _ h => pos _ (mem_of_mem_erase h)) (fun _ ha => h _ (mem_of_mem_erase ha))
    (fun a ha nz => lt_of_le_of_ne (earlier _ (mem_of_mem_erase ha) nz) (mem_erase.mp ha).1)
  have minus : Minor s 0 (-(∑ a ∈ t.erase s, u a)) := by
    intro δ hp
    obtain ⟨N,hN⟩ := small δ hp
    exact ⟨N,fun n hn => by rw [Pi.neg_apply,abs_neg]; exact hN n hn⟩
  have bad : Margin s 0 (-(∑ a ∈ t, u a)) := by
    rw [← add_sum_erase _ _ mem,neg_add]
    exact q.add_minor minus
  obtain ⟨N,hN⟩ := margin.positive (pos _ hm)
  obtain ⟨M,hM⟩ := bad.positive (pos _ mem)
  exact ((hN (N+M) (by omega)).not_ge (neg_pos.mp (hM (N+M) (by omega))).le).elim

theorem dominant (u : ℝ → Seq) (pos : ∀ a ∈ t, 0 < a) (h : ∀ a ∈ t, Block a (u a))
    (hm : μ ∈ t) (main : ∀ n, μ^n ≤ u μ n) (top : ∀ a ∈ t, μ < a → u a = 0) :
    Margin μ 0 (∑ a ∈ t, u a) := by
  classical
  have large : Margin μ 0 (u μ) := by
    refine ⟨1,zero_lt_one,0,fun n _ => ?_⟩
    simpa only [monomial,pow_zero,mul_one,one_mul] using main n
  have small : Minor μ 0 (∑ a ∈ t.erase μ, u a) := by
    apply Mobius.minor_sum u id (pos _ hm) (fun _ h => pos _ (mem_of_mem_erase h))
      (fun _ ha => h _ (mem_of_mem_erase ha))
    intro a ha ne
    exact lt_of_le_of_ne (le_of_not_gt (fun lt => ne (top a (mem_of_mem_erase ha) lt)))
      (mem_erase.mp ha).1
  rw [← add_sum_erase _ _ hm]
  exact large.add_minor small

end
end SLC.RegularSigns.Shift
