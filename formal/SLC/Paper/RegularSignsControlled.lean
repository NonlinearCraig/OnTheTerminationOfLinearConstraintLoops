import SLC.Paper.RegularSignsRounding
import SLC.Paper.RegularSignsGrowth

/-! # Quantitative margins directly from positive-root differences -/

namespace SLC.RegularSigns
open Polynomial

variable {f : ℕ → ℝ} {r s : ℝ}

private theorem forward_control (hr : 0 < r) (hs : 0 < s) (st : Stable f)
    (h : Margin s 0 (diff r f)) :
    ∃ a : ℝ, 0 < a ∧ (Margin a 0 f ∨ Margin a 0 (fun n => -f n)) := by
  obtain ⟨N,pos|nonpos⟩ := st
  · obtain ⟨M,hM⟩ := h.positive hs
    refine ⟨r,hr,.inl (ratio_margin hr (max N M) (pos _ (by omega)) fun n hn => ?_)⟩
    exact (sub_pos.mp (hM n (by omega))).le
  have nn (n : ℕ) (hn : N ≤ n) : f n ≤ 0 := nonpos.elim
    (fun z => (z _ hn).le) (fun p => (p _ hn).le)
  obtain ⟨c,hc,M,hM⟩ := h
  refine ⟨s,hs,.inr ⟨_,div_pos hc hr,max N M,fun n hn => ?_⟩⟩
  have bound := hM n (by omega)
  rw [diff] at bound
  rw [div_mul_eq_mul_div,div_le_iff₀ hr]
  linarith only [bound,nn (n+1) (by omega)]

theorem Split.controlled (h : Split f) : ∃ a : ℝ, 0 < a ∧ Controlled a 0 f := by
  induction h with
  | zero => exact ⟨1,zero_lt_one,.inr (.inr fun _ => rfl)⟩
  | @step r u hr d ih =>
    obtain ⟨s,hs,hp|hn|hz⟩ := ih
    · obtain ⟨a,ha,good⟩ := forward_control hr hs (Split.step hr d).stable hp
      exact ⟨a,ha,good.imp_right Or.inl⟩
    · have neg : Margin s 0 (diff r (fun n => -u n)) := by
        have eq : diff r (fun n => -u n) = fun n => -diff r u n := by
          funext n; simp only [diff]; ring
        rw [eq]
        exact hn
      have stable : Stable (fun n => -u n) := by
        simpa only [neg_one_mul] using ((Split.step hr d).scale (-1)).stable
      obtain ⟨a,ha,left|right⟩ := forward_control hr hs stable neg
      · exact ⟨a,ha,.inr (.inl left)⟩
      exact ⟨a,ha,.inl (by simpa only [neg_neg] using right)⟩
    have geo (n : ℕ) : u n = u 0 * r^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sub_eq_zero.mp (hz n),ih,pow_succ]
        ring
    refine ⟨r,hr,?_⟩
    rcases lt_trichotomy (u 0) 0 with neg|zero|pos
    · refine .inr (.inl ⟨_,neg_pos.mpr neg,0,fun n _ => ?_⟩)
      simpa only [monomial,pow_zero,mul_one,neg_mul] using (neg_le_neg (geo n).le)
    · exact .inr (.inr fun n => by rw [geo,zero,zero_mul])
    exact .inl ⟨_,pos,0,fun n _ => by rw [monomial,pow_zero,mul_one,geo n]⟩

theorem Controlled.of_positive (hr : 0 < r) (h : Controlled r 0 f) (pos : ∀ n, 0 < f n) :
    Margin r 0 f := by
  rcases h with p|q|z
  · exact p
  · obtain ⟨N,hN⟩ := q.positive hr
    exact ((pos N).not_ge (neg_pos.mp (hN N le_rfl)).le).elim
  exact ((pos 0).ne' (z _)).elim

end SLC.RegularSigns
