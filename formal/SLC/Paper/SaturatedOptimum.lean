import SLC.Paper.SaturatedEliminate

/-! # The simplex fiber, its optimum and its right limit at zero -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s : ℕ} (R : Matrix (Fin s) (Fin s) ℝ[X]) (c : Fin s → ℝ)

/-- The normalized nonnegative fiber at t. -/
def feasibleSet (t : ℝ) : Set (Fin s → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ R.map (evalRingHom t) *ᵥ v = 0 ∧ ∑ i, v i = 1}

def phi (t : ℝ) := sSup ((fun v => c ⬝ᵥ v) '' feasibleSet R t)

private theorem simple_bound {t : ℝ} {v} (h : v ∈ feasibleSet R t) (i) : v i ≤ 1 :=
  (single_le_sum (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2.2

private theorem compact_fiber (t : ℝ) : IsCompact (feasibleSet R t) := by
  have closed : IsClosed (feasibleSet R t) := by
    have eq : feasibleSet R t = Set.Ici 0 ∩
        ({v | R.map (evalRingHom t) *ᵥ v = 0} ∩ {v | ∑ i, v i = 1}) := rfl
    rw [eq]
    have lin : Continuous fun v => R.map (evalRingHom t) *ᵥ v := by
      apply continuous_pi
      intro i
      change Continuous (fun v : Fin s → ℝ => ∑ j, (R i j).eval t * v j)
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have sumcont : Continuous (fun z : Fin s → ℝ => ∑ i, z i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    exact isClosed_Ici.inter ((isClosed_eq lin continuous_const).inter
      (isClosed_eq sumcont continuous_const))
  exact (isCompact_Icc (a := (0 : Fin s → ℝ)) (b := 1)).of_isClosed_subset closed
    (fun _ h => ⟨h.1, simple_bound R h⟩)

/-- The supremum in the definition is attained at every nonempty fiber. -/
theorem phi_max {t : ℝ} (ne : (feasibleSet R t).Nonempty) :
    ∃ v ∈ feasibleSet R t, c ⬝ᵥ v = phi R c t ∧ ∀ x ∈ feasibleSet R t, c ⬝ᵥ x ≤ c ⬝ᵥ v := by
  have cont : Continuous (fun v => c ⬝ᵥ v) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  obtain ⟨v, hv, top⟩ := (compact_fiber R t).exists_isMaxOn ne cont.continuousOn
  refine ⟨v, hv, ?_, fun _ h => top h⟩
  have big : IsGreatest ((fun x => c ⬝ᵥ x) '' feasibleSet R t) (c ⬝ᵥ v) :=
    ⟨⟨v, hv, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact top hx⟩
  exact big.csSup_eq.symm

theorem le_phi {t : ℝ} {v} (h : v ∈ feasibleSet R t) : c ⬝ᵥ v ≤ phi R c t := by
  obtain ⟨_, _, eq, le⟩ := phi_max R c ⟨v,h⟩
  exact (le v h).trans_eq eq

private theorem phi_bound {t : ℝ} (ne : (feasibleSet R t).Nonempty) :
    phi R c t ≤ ∑ i, |c i| := by
  obtain ⟨v, hv, eq, _⟩ := phi_max R c ne
  rw [← eq]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hv.1 i)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (simple_bound R hv i))

/-- Quantifier-free threshold rows before eliminating the vector v. -/
private def tests (b : ℝ) : Fin s ⊕ (Fin s × Bool) ⊕ (Bool ⊕ Unit) → Parametric.Row s
  | .inl i => ⟨fun j => if j = i then 1 else 0, 0⟩
  | .inr (.inl (i, false)) => ⟨R i, 0⟩
  | .inr (.inl (i, true)) => ⟨fun j => -R i j, 0⟩
  | .inr (.inr (.inl false)) => ⟨fun _ => 1, 1⟩
  | .inr (.inr (.inl true)) => ⟨fun _ => -1, -1⟩
  | .inr (.inr (.inr _)) => ⟨fun i => C (c i), C b⟩

private theorem tests_iff (b t : ℝ) :
    Parametric.Feasible (tests R c b) t ↔ ∃ v ∈ feasibleSet R t, b ≤ c ⬝ᵥ v := by
  unfold Parametric.Feasible
  apply exists_congr
  intro v
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, Parametric.gap, tests,
    eval_neg, eval_C, eval_one, eval_zero, neg_mul, one_mul,
    sum_neg_distrib, sub_nonpos, neg_le_neg_iff, apply_ite (Polynomial.eval t),
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [feasibleSet, Set.mem_setOf_eq, funext_iff, mulVec, dotProduct, Matrix.map_apply,
    Pi.zero_apply, Polynomial.coe_evalRingHom]
  constructor
  · rintro ⟨h1, h2, ⟨h3a, h3b⟩, h4⟩
    exact ⟨⟨h1, fun i => by linarith [(h2 i).1, (h2 i).2], by linarith⟩, h4 ()⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, fun i => ⟨by linarith [h2 i], by linarith [h2 i]⟩, ⟨by linarith, by linarith⟩, fun _ => h4⟩

/-- Every fixed superlevel test stabilizes on some punctured right
neighborhood of zero. Different levels may need different neighborhoods. -/
theorem phi_level (ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), (feasibleSet R t).Nonempty) (b : ℝ) :
    Parametric.Stable (fun t => b ≤ phi R c t) := by
  obtain ⟨q, hq⟩ := Parametric.feasible_stable (tests R c b)
  refine ⟨q, ?_⟩
  filter_upwards [ne, hq] with t ht eq
  rw [tests_iff] at eq
  refine Iff.trans ?_ eq
  constructor
  · intro h
    obtain ⟨v, hv, e, _⟩ := phi_max R c ht
    exact ⟨v, hv, h.trans_eq e.symm⟩
  · rintro ⟨v, hv, le⟩
    exact le.trans (le_phi R c hv)

/-- Stable superlevel tests plus the uniform upper bound imply
existence of the right limit. An eventual positive floor makes it positive. -/
theorem phi_limit (ne : ∀ᶠ t in 𝓝[>] (0 : ℝ), (feasibleSet R t).Nonempty)
    {b : ℝ} (pos : 0 < b) (floor : ∀ᶠ t in 𝓝[>] (0 : ℝ), b ≤ phi R c t) :
    ∃ y : ℝ, 0 < y ∧ Tendsto (phi R c) (𝓝[>] 0) (𝓝 y) := by
  let S := {d : ℝ | ∀ᶠ t in 𝓝[>] (0 : ℝ), d ≤ phi R c t}
  have nonempty : S.Nonempty := ⟨b, floor⟩
  have bounded : BddAbove S := by
    refine ⟨∑ i, |c i|, fun d hd => ?_⟩
    obtain ⟨t, h, h'⟩ := (ne.and hd).exists
    exact h'.trans (phi_bound R c h)
  refine ⟨sSup S, pos.trans_le (le_csSup bounded (show b ∈ S from floor)), ?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨d, hd, lt⟩ := exists_lt_of_lt_csSup nonempty ha
    exact Filter.Eventually.mono hd (fun _ => lt.trans_le)
  · intro a ha
    obtain ⟨q, hq⟩ := phi_level R c ne a
    have no : ¬ q := by
      intro h
      apply ha.not_ge
      exact le_csSup bounded (show a ∈ S from hq.mono fun _ e => e.mpr h)
    exact hq.mono fun _ e => lt_of_not_ge fun h => no (e.mp h)

end
end SLC.Saturated
