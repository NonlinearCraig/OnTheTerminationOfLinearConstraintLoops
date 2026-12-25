import SLC.Paper.SaturatedLocal

/-! # All local polynomial witnesses for the fixed matrix of Theorem 24 -/

namespace SLC.Saturated
open Matrix Polynomial Finset Filter Topology
noncomputable section

variable {s n : ℕ} {K R : Matrix (Fin s) (Fin s) ℝ[X]}
  {L : Matrix (Fin n) (Fin s) ℝ[X]} {h : ℝ[X]} {c : Fin s → ℝ}

theorem Acts.of_Q (p : Acts L K h) (ne : h ≠ 0) {z : Fin s → ℝ[X]}
    (eq : Q K h *ᵥ z = 0) : L *ᵥ z = 0 := by
  rw [Q, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at eq
  have e : h • (L *ᵥ z) = 0 := by
    rw [← mulVec_smul, eq, mulVec_mulVec, p.kill, zero_mulVec]
  funext i
  exact (mul_eq_zero.mp (show h * (L *ᵥ z) i = 0 from congrFun e i)).resolve_left ne

theorem Interior.right [Nonempty (Fin s)] (inter : Interior R) :
    ∃ z, R *ᵥ z = 0 ∧ (∀ᶠ t in 𝓝[Set.Ioo 0 1] (1 : ℝ), ∀ i, 0 < (z i).eval t) := by
  let f := compRingHom (1-X : ℝ[X])
  have rev : Interior (R.map f) := by
    intro t lo hi
    have e : (R.map f).map (evalRingHom t) = R.map (evalRingHom (1-t)) := by
      ext i j
      simp [f, eval_comp]
    unfold feasibleSet
    rw [e]
    exact inter (1-t) (by linarith) (by linarith)
  obtain ⟨y, eq, pos⟩ := rev.left
  refine ⟨f ∘ y, ?_, ?_⟩
  · have e : (R.map f).map f = R := by
      apply Matrix.ext
      intro i j
      simp [f, comp_assoc]
    funext i
    have h := RingHom.map_mulVec f (R.map f) y i
    rw [eq, Pi.zero_apply, map_zero, e] at h
    exact h.symm
  · obtain ⟨δ, dp, e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp pos
    change 0 < δ at dp
    have near : ∀ᶠ t in 𝓝[Set.Ioo 0 1] (1 : ℝ), 1 - δ < t :=
      (lt_mem_nhds (show 1 - δ < 1 by linarith) : ∀ᶠ t : ℝ in 𝓝 1, 1 - δ < t).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [near, self_mem_nhdsWithin] with t ht ht'
    have le : t < 1 := ht'.2
    intro i
    have v : 0 < (y i).eval (1-t) := e (show 1-t ∈ Set.Ioo 0 δ from ⟨by linarith, by linarith⟩) i
    simpa [f, eval_comp] using v

def point (ranking : Bool) : ℝ := if ranking then 0 else 1/2

def Conditions (R : Matrix (Fin s) (Fin s) ℝ[X]) (c : Fin s → ℝ) (ranking : Bool) : Prop :=
  Interior R ∧ if ranking then
    ∃ y : ℝ, 0 < y ∧ Tendsto (phi R c) (𝓝[>] 0) (𝓝 y)
  else 0 < phi R c (1/2)

private theorem choose_interior [Nonempty (Fin s)] {ranking : Bool}
    (cond : Conditions R c ranking) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    ∃ v, R.map (evalRingHom t) *ᵥ v = 0 ∧ (∀ i, 0 < v i) ∧
      (t = point ranking → 0 < c ⬝ᵥ v) := by
  by_cases hit : t = point ranking
  · cases ranking with
    | true => exact False.elim (lo.ne' hit)
    | false =>
      have h : 0 < phi R c t := hit ▸ cond.2
      obtain ⟨b, bp, le⟩ := exists_between h
      obtain ⟨v, pos, eq, obj⟩ := cond.1.cone lo hi le
      exact ⟨v, eq, pos, fun _ =>
        (mul_pos bp (Finset.sum_pos (fun i _ => pos i) univ_nonempty)).trans_le obj⟩
  · obtain ⟨v, hv, pos⟩ := cond.1 t lo hi
    exact ⟨v, hv.2.1, pos, fun eq => (hit eq).elim⟩

theorem local_family [Nonempty (Fin s)] (p : Acts L K h) (nh : ∀ t : ℝ, h.eval t ≠ 0)
    {ranking : Bool} (cond : Conditions (Q K h) c ranking) : LocalFamily L c (point ranking) := by
  have ne : h ≠ 0 := fun e => nh 0 (by rw [e, eval_zero])
  rintro t ⟨lo, hi⟩
  rcases lo.eq_or_lt with z | lt
  · subst t
    have aux : ∃ y, LocalLeft (Q K h) y ∧
        (0 = point ranking → 0 < c ⬝ᵥ (fun i => (y i).eval (point ranking))) := by
      cases ranking with
      | true =>
        obtain ⟨y, l, h⟩ := cond.1.ranking_left (c := c) cond.2
        exact ⟨y, l, fun _ => h⟩
      | false =>
        obtain ⟨y, l⟩ := cond.1.left
        exact ⟨y, l, by norm_num [point]⟩
    obtain ⟨y, ⟨eq, pos⟩, obj⟩ := aux
    exact ⟨y, p.of_Q ne eq, pos.filter_mono (nhdsWithin_mono _ Set.Ioo_subset_Ioi_self), obj⟩
  rcases hi.eq_or_lt with z | u
  · subst t
    obtain ⟨y, eq, pos⟩ := cond.1.right
    exact ⟨y, p.of_Q ne eq, pos, by cases ranking <;> norm_num [point]⟩
  obtain ⟨v, eq, pos, obj⟩ := choose_interior cond lt u
  have onto : Function.Surjective (evalRingHom t) := fun a => ⟨C a, eval_C⟩
  obtain ⟨y, sol, val⟩ := (p.values (evalRingHom t) (nh t) onto v).mpr
    ((p.image_iff (evalRingHom t) (nh t) v).mpr eq)
  refine ⟨y, sol, ?_, ?_⟩
  · apply Filter.eventually_all.mpr
    intro i
    have gt : 0 < (y i).eval t := by
      change 0 < ((evalRingHom t) ∘ y) i
      rw [val]
      exact pos i
    exact ((y i).continuousAt.eventually (lt_mem_nhds gt)).filter_mono nhdsWithin_le_nhds
  · intro hit
    rw [← hit]
    change 0 < c ⬝ᵥ ((evalRingHom t) ∘ y)
    rw [val]
    exact obj hit

end
end SLC.Saturated
