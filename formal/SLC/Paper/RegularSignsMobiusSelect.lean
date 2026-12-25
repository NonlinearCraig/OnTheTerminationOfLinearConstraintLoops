import SLC.Paper.RegularSignsMobiusSign

/-! # Selecting the highest responding rate after the Möbius transform -/

namespace SLC.RegularSigns.Shift.Mobius
open Finset
noncomputable section

variable {η β μ ν : ℝ} {t : Finset ℝ}

theorem rate_strict (he : 0 < η) (hb : 0 < β) (hm : 0 < μ) (lt : μ < ν) :
    rate η β μ < rate η β ν := by
  apply (div_lt_div_iff₀ (add_pos he (mul_pos hb hm)) (add_pos he (mul_pos hb (hm.trans lt)))).mpr
  linarith only [mul_lt_mul_of_pos_left lt he]

theorem rate_cap (he : 0 < η) (hb : 0 < β) (hp : 0 < μ) : rate η β μ < β⁻¹ := by
  rw [← one_div,lt_div_iff₀ hb,mul_comm]
  exact sub_pos.mp (rate_gap he hb hp)

theorem rate_one (he : 0 < η) (hb : 0 < β) (fixes : η+β = 1) (le : 1 ≤ μ) :
    1 ≤ rate η β μ := by
  have eq : rate η β 1 = 1 := by simp [rate,fixes]
  rcases le.eq_or_lt with rfl|lt
  · exact eq.ge
  exact eq.ge.trans (rate_strict he hb zero_lt_one lt).le

private theorem impossible {x : Seq} (hp : 0 < μ) (margin : Margin μ 0 x)
    (small : Minor μ 0 x) : False := by
  obtain ⟨c,hc,N,hN⟩ := margin
  obtain ⟨M,hM⟩ := small _ (half_pos hc)
  let n := M + N + 1
  have eq := (hN n (by unfold n; omega)).trans
    ((le_abs_self _).trans (hM n (by unfold n; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hc)
    (monomial_pos hp 0 (by unfold n; omega : 0 < n))).not_ge eq

theorem minor_sum (x : ℝ → Seq) (ρ : ℝ → ℝ)
    (hp : 0 < μ) (pos : ∀ s ∈ t, 0 < ρ s) (h : ∀ s ∈ t, Block (ρ s) (x s))
    (lt : ∀ s ∈ t, x s ≠ 0 → ρ s < μ) : Minor μ 0 (∑ s ∈ t, x s) := by
  rw [show (∑ s ∈ t, x s) = fun n => ∑ s ∈ t, x s n by funext n; rw [Finset.sum_apply]]
  apply Minor.sum hp t x
  intro s hs
  by_cases hz : x s = 0
  · rw [hz]
    exact Minor.zero hp _
  exact (h s hs).minor (pos s hs) (lt s hs hz)

/-- A displayed lower margin need not use the highest rate. Find the
highest nonzero block and prove it is positive, then use its transformed
margin. Thus the choice of witnesses does not impose a leading-rate
normal form on the induction hypothesis. -/
theorem transfer_margin (he : 0 < η) (hb : 0 < β) {x y : ℝ → Seq}
    (pos : ∀ s ∈ t, 0 < s) (hx : ∀ s ∈ t, Block s (x s))
    (hy : ∀ s ∈ t, Block (rate η β s) (y s))
    (same : ∀ s ∈ t, (x s = 0 ∧ y s = 0) ∨
      (Margin s 0 (x s) ∧ Margin (rate η β s) 0 (y s)) ∨
      (Margin s 0 (-x s) ∧ Margin (rate η β s) 0 (-y s)))
    (hm : μ ∈ t) (margin : Margin μ 0 (∑ a ∈ t, x a)) :
    ∃ s ∈ t, μ ≤ s ∧ Margin (rate η β s) 0 (∑ a ∈ t, y a) := by
  classical
  have nonempty : (t.filter fun s => x s ≠ 0).Nonempty := by
    by_contra no
    apply impossible (pos μ hm) margin
    exact minor_sum x id (pos μ hm) pos hx fun s hs ne =>
      (no ⟨s,mem_filter.mpr ⟨hs,ne⟩⟩).elim
  obtain ⟨s,hs,greatest⟩ := exists_max_image _ id nonempty
  obtain ⟨mem,nz⟩ := mem_filter.mp hs
  have bound (a : ℝ) (ha : a ∈ t) (ne : x a ≠ 0) : a ≤ s :=
    greatest a (mem_filter.mpr ⟨ha,ne⟩)
  have le : μ ≤ s := by
    by_contra! lt
    exact impossible (pos μ hm) margin (minor_sum x id (pos μ hm) pos hx
      fun a ha ne => (bound _ ha ne).trans_lt lt)
  have earlier (a : ℝ) (ha : a ∈ t.erase s) (ne : x a ≠ 0) : a < s :=
    lt_of_le_of_ne (bound _ (mem_of_mem_erase ha) ne) (mem_erase.mp ha).1
  have sp := pos s mem
  have first := minor_sum (t := t.erase s) x id sp (fun _ h => pos _ (mem_of_mem_erase h))
    (fun _ h => hx _ (mem_of_mem_erase h)) earlier
  have second : Minor (rate η β s) 0 (∑ a ∈ t.erase s, y a) := by
    apply minor_sum y (rate η β) (rate_pos he hb sp)
      (fun _ h => rate_pos he hb (pos _ (mem_of_mem_erase h)))
      (fun _ h => hy _ (mem_of_mem_erase h))
    intro a ha ne
    have aPos := pos a (mem_of_mem_erase ha)
    apply rate_strict he hb aPos
    apply earlier _ ha
    intro zero
    rcases same a (mem_of_mem_erase ha) with h|h|h
    · exact ne h.2
    · exact impossible aPos h.1 (by rw [zero]; exact Minor.zero aPos _)
    exact impossible aPos h.1 (by rw [zero,neg_zero]; exact Minor.zero aPos _)
  rcases same s mem with zero|ok|bad
  · exact (nz zero.1).elim
  · refine ⟨s,mem,le,?_⟩
    rw [← add_sum_erase _ _ mem]
    exact ok.2.add_minor second
  have neg : Margin s 0 (-(∑ a ∈ t, x a)) := by
    rw [← add_sum_erase _ _ mem,neg_add]
    have minor : Minor s 0 (-(∑ a ∈ t.erase s, x a)) := by
      intro ε hp
      obtain ⟨N,hN⟩ := first ε hp
      exact ⟨N,fun n hn => by rw [Pi.neg_apply,abs_neg]; exact hN n hn⟩
    exact bad.1.add_minor minor
  obtain ⟨N,hN⟩ := margin.positive (pos μ hm)
  obtain ⟨M,hM⟩ := neg.positive sp
  exact ((hN (N+M) (by omega)).not_ge (neg_pos.mp (hM (N+M) (by omega))).le).elim

end
end SLC.RegularSigns.Shift.Mobius
