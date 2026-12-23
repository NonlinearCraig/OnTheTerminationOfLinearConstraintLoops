import SLC.Paper.SaturatedPatchBase

/-! # A common scale for the local witnesses in Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s n : ℕ} {L : Matrix (Fin n) (Fin s) ℝ[X]} {c : Fin s → ℝ}
  {x y : ℝ} {p : Fin s → ℝ[X]}

namespace Patch

private theorem prepare (f : LocalFamily L c x) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ∃ p : Fin s → ℝ[X], L *ᵥ p = 0 ∧
      (∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, 0 < (p i).eval t) ∧
      0 ≤ c ⬝ᵥ (fun i => (p i).eval x) ∧ (y=x → 0 < c ⬝ᵥ (fun i => (p i).eval x)) := by
  obtain ⟨p, eq, pos, obj⟩ := f y hy
  by_cases e : y = x
  · exact ⟨p,eq,pos,(obj e).le,obj⟩
  let a := (X - C x : ℝ[X]) ^ 2
  have ap : 0 < a.eval y := by simpa [a] using sq_pos_of_ne_zero (sub_ne_zero.mpr e)
  refine ⟨a • p, by rw [mulVec_smul, eq, smul_zero], ?_, ?_, fun h => (e h).elim⟩
  · have near := (a.continuousAt.eventually (lt_mem_nhds ap)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
    filter_upwards [near, pos] with t ht pt i
    rw [Pi.smul_apply, smul_eq_mul, eval_mul]
    exact mul_pos ht (pt i)
  · simp [a, dotProduct]

private theorem endpoint_margin
    (pos : ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, 0 < (p i).eval t)
    (edge : y=0 ∨ y=1) :
    ∃ d : ℕ, ∀ D ≥ d, ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, dist y t ^ D ≤ (p i).eval t := by
  choose d hd using fun i => order (pos.mono fun _ h => h i)
  refine ⟨univ.sup d, fun D le => Filter.eventually_all.mpr fun i => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hd i D ((le_sup (mem_univ i)).trans le)] with t ht good
  have e : dist y t = |t-y| := by
    rcases edge with rfl|rfl
    · simp [dist, abs_of_pos ht.1]
    · simp [dist, abs_of_neg (sub_neg.mpr ht.2)]
  rwa [e]

private theorem interior_margin [Nonempty (Fin s)]
    (pos : ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, 0 < (p i).eval t)
    (lo : 0 < y) (hi : y < 1) (D : ℕ) :
    ∃ δ > (0:ℝ), ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, δ * dist y t ^ D ≤ (p i).eval t := by
  have gt := mem_of_mem_nhdsWithin (show y ∈ Set.Ioo 0 1 from ⟨lo,hi⟩) pos
  obtain ⟨j, _, min⟩ := exists_min_image univ (fun i => (p i).eval y) univ_nonempty
  obtain ⟨δ, dp, lt⟩ := exists_between (gt j)
  refine ⟨δ, dp, Filter.eventually_all.mpr fun i => ?_⟩
  have l : δ < (p i).eval y := lt.trans_le (min i (mem_univ i))
  have near := ((p i).continuousAt.eventually (lt_mem_nhds l)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
  exact near.mono fun t h => by simpa [dist, lo.ne', hi.ne] using h.le

private theorem normalize (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (eq : L *ᵥ p = 0) (pos : ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, 0 < (p i).eval t)
    (nn : 0 ≤ c ⬝ᵥ (fun i => (p i).eval x))
    (obj : y=x → 0 < c ⬝ᵥ (fun i => (p i).eval x)) (D : ℕ)
    (margin : ∃ δ > (0:ℝ), ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, δ * dist y t ^ D ≤ (p i).eval t) :
    ∃ q : Fin s → ℝ[X], L *ᵥ q = 0 ∧
      (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i, -((t*(1-t)) ^ D) ≤ (q i).eval t) ∧
      (∃ δ > (0:ℝ), ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, δ * (t*(1-t)) ^ D ≤ (q i).eval t) ∧
      0 ≤ c ⬝ᵥ (fun i => (q i).eval x) ∧ (y=x → 0 < c ⬝ᵥ (fun i => (q i).eval x)) := by
  choose b bp below using fun i => off_center (pos.mono fun _ h => h i) D
  let a := 1 + ∑ i, b i
  have ap : 0 < a := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => (bp i).le)
  let r := C a⁻¹ * rest y ^ D
  have ev (t : ℝ) (i : Fin s) :
      ((r • p) i).eval t = a⁻¹ * ((rest y).eval t ^ D) * (p i).eval t := by
    simp [r]
  have value : c ⬝ᵥ (fun i => ((r • p) i).eval x) =
      (a⁻¹ * (rest y).eval x ^ D) * (c ⬝ᵥ (fun i => (p i).eval x)) := by
    simp only [ev]
    simp only [dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have nonneg : 0 ≤ c ⬝ᵥ (fun i => ((r • p) i).eval x) := by
    rw [value]
    have z : 0 ≤ (rest y).eval x := by
      unfold rest
      split_ifs <;> simp only [eval_one, eval_X, eval_sub, eval_mul]
      exacts [sub_nonneg.mpr hx.2, hx.1, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    exact mul_nonneg (mul_nonneg (inv_pos.mpr ap).le (pow_nonneg z _)) nn
  refine ⟨r • p, by rw [mulVec_smul, eq, smul_zero], ?_, ?_, nonneg, ?_⟩
  · intro t ht i
    have le : b i ≤ a := by
      have m : b i ≤ ∑ j, b j := single_le_sum (fun j _ => (bp j).le) (mem_univ i)
      exact m.trans (le_add_of_nonneg_left zero_le_one)
    have z : 0 ≤ dist y t := by
      unfold dist
      split_ifs
      exacts [ht.1.le, (sub_pos.mpr ht.2).le, zero_le_one]
    have lower : -a * dist y t ^ D ≤ (p i).eval t :=
      (mul_le_mul_of_nonneg_right (neg_le_neg le) (pow_nonneg z _)).trans (below i t ht)
    rw [ev, ← decomp (y := y), mul_pow]
    calc
      _ = a⁻¹ * ((rest y).eval t ^ D) * (-a * dist y t ^ D) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left lower
        (mul_pos (inv_pos.mpr ap) (pow_pos (rest_pos ht) _)).le
  · obtain ⟨δ, dp, near⟩ := margin
    refine ⟨a⁻¹ * δ, mul_pos (inv_pos.mpr ap) dp, ?_⟩
    filter_upwards [near, self_mem_nhdsWithin] with t good ht i
    rw [ev, ← decomp (y := y), mul_pow]
    calc
      _ = a⁻¹ * ((rest y).eval t ^ D) * (δ * dist y t ^ D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (good i)
        (mul_pos (inv_pos.mpr ap) (pow_pos (rest_pos ht) _)).le
  · intro e
    rw [value]
    apply mul_pos _ (obj e)
    rw [← e]
    exact mul_pos (inv_pos.mpr ap) (pow_pos (rest_diag hy) _)

end Patch

theorem LocalFamily.patches (f : LocalFamily L c x) (hx : x ∈ Set.Icc 0 1) :
    ∃ m : ℝ → ℝ, (∀ t ∈ Set.Ioo 0 1, 0 < m t) ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, ∃ p : Fin s → ℝ[X], L *ᵥ p = 0 ∧
        (∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i, -m t ≤ (p i).eval t) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝[Set.Ioo 0 1] y, ∀ i, δ * m t ≤ (p i).eval t) ∧
        0 ≤ c ⬝ᵥ (fun i => (p i).eval x) ∧ (y = x → 0 < c ⬝ᵥ (fun i => (p i).eval x)) := by
  haveI : Nonempty (Fin s) := by
    by_contra h
    letI : IsEmpty (Fin s) := not_nonempty_iff.mp h
    obtain ⟨p, _, _, z⟩ := f x hx
    simpa [dotProduct] using z rfl
  choose p hp using Patch.prepare f
  have z : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have o : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨l, left⟩ := Patch.endpoint_margin (hp 0 z).2.1 (Or.inl rfl)
  obtain ⟨r, right⟩ := Patch.endpoint_margin (hp 1 o).2.1 (Or.inr rfl)
  let D := max l r
  refine ⟨fun t => (t*(1-t))^D, fun t ht => pow_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) _, ?_⟩
  intro y hy
  obtain ⟨eq,pos,nn,obj⟩ := hp y hy
  apply Patch.normalize hx hy eq pos nn obj D
  rcases hy.1.eq_or_lt with e|lo
  · subst y
    exact ⟨1,one_pos,by simpa using left D (le_max_left _ _)⟩
  rcases hy.2.eq_or_lt with e|hi
  · subst y
    exact ⟨1,one_pos,by simpa using right D (le_max_right _ _)⟩
  exact Patch.interior_margin pos lo hi D

end
end SLC.Saturated
