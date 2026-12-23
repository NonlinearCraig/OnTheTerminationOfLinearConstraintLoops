import SLC.Paper.SaturatedLocal

/-! # Controlling both ends of the unit interval for polynomial gluing -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

namespace Patch
variable {s n : ℕ} {L : Matrix (Fin n) (Fin s) ℝ[X]} {c : Fin s → ℝ}
  {x y : ℝ} {p : ℝ[X]}

/-- At either end, a polynomial positive on one side dominates a sufficiently
high power of the distance to that endpoint. -/
theorem order (pos : ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, 0 < p.eval t) :
    ∃ d : ℕ, ∀ D ≥ d, ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, |t-y| ^ D ≤ p.eval t := by
  by_cases nz : p = 0
  · exact ⟨0, fun _ _ => pos.mono fun t ht => by simp [nz] at ht⟩
  obtain ⟨q, eq, nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz y
  have n : q.eval y ≠ 0 := by simpa only [dvd_iff_isRoot, IsRoot] using nd
  let k := p.rootMultiplicity y
  refine ⟨k+1, fun D g => ?_⟩
  have absq : Continuous (fun t => |q.eval t|) := q.continuous.abs
  have absy : Continuous (fun t => |t-y| ^ (D-k)) :=
    (continuous_id.sub continuous_const).abs.pow _
  have lt : |y-y| ^ (D-k) < |q.eval y| := by
    rw [sub_self, abs_zero, zero_pow (show D-k ≠ 0 by omega)]
    exact abs_pos.mpr n
  have near := (absy.continuousAt.eventually_lt absq.continuousAt lt).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
  filter_upwards [pos, near] with t ht u
  calc
    |t-y| ^ D = |t-y|^k * |t-y|^(D-k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    _ ≤ |t-y|^k * |q.eval t| := mul_le_mul_of_nonneg_left u.le (by positivity)
    _ = |p.eval t| := by nth_rw 1 [eq]; simp [abs_mul, k]
    _ = p.eval t := abs_of_pos ht

/-- The factor of the common margin that a patch can absorb without
disturbing the endpoint where its objective must stay positive. -/
def dist (y t : ℝ) : ℝ := if y = 0 then t else if y = 1 then 1-t else 1

def rest (y : ℝ) : ℝ[X] := if y = 0 then 1-X else if y = 1 then X else X*(1-X)

theorem dist_cont : Continuous (dist y) := by
  unfold dist
  split_ifs <;> fun_prop

theorem dist_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ne : t ≠ y) : 0 < dist y t := by
  unfold dist
  split_ifs with h k
  · exact lt_of_le_of_ne ht.1 (fun eq => ne (eq.symm.trans h.symm))
  · exact sub_pos.mpr (lt_of_le_of_ne ht.2 (fun eq => ne (eq.trans k.symm)))
  · exact one_pos

theorem rest_pos {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < (rest y).eval t := by
  unfold rest
  split_ifs <;> simp only [eval_sub, eval_one, eval_X, eval_mul]
  exacts [sub_pos.mpr ht.2, ht.1, mul_pos ht.1 (sub_pos.mpr ht.2)]

theorem decomp (t : ℝ) : (rest y).eval t * dist y t = t*(1-t) := by
  unfold rest dist
  split_ifs <;> simp [mul_comm]

theorem rest_diag (hy : y ∈ Set.Icc (0:ℝ) 1) : 0 < (rest y).eval y := by
  rcases hy.1.eq_or_lt with e|lo
  · simp [rest, ← e]
  rcases hy.2.eq_or_lt with e|hi
  · simp [rest, e]
  exact rest_pos ⟨lo, hi⟩

theorem off_center (pos : ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, 0 < p.eval t) (D : ℕ) :
    ∃ b > (0:ℝ), ∀ t ∈ Set.Ioo (0:ℝ) 1, -b * dist y t ^ D ≤ p.eval t := by
  obtain ⟨V, vo, yV, near⟩ := mem_nhdsWithin.mp pos
  have comp : IsCompact (Set.Icc (0:ℝ) 1 \ V) := isCompact_Icc.diff vo
  have cont : ContinuousOn (fun t => p.eval t / dist y t ^ D) (Set.Icc (0:ℝ) 1 \ V) :=
    p.continuous.continuousOn.div (dist_cont.pow D).continuousOn
      (fun _ h => pow_ne_zero _ (dist_pos h.1 (fun e => h.2 (e ▸ yV))).ne')
  obtain ⟨b, lo⟩ := comp.bddBelow_image cont
  refine ⟨|b|+1, by positivity, ?_⟩
  intro t ht
  by_cases v : t ∈ V
  · have dn : 0 ≤ dist y t := by
      unfold dist
      split_ifs
      exacts [ht.1.le, (sub_pos.mpr ht.2).le, zero_le_one]
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (pow_nonneg dn D)).trans (near ⟨v,ht⟩).le
  have mt : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  apply (le_div_iff₀ (pow_pos (dist_pos mt (fun e => v (e ▸ yV))) D)).mp
  exact le_trans (by linarith [neg_abs_le b] : -(|b|+1) ≤ b) (lo ⟨t, ⟨mt,v⟩, rfl⟩)

end Patch
end
end SLC.Saturated
