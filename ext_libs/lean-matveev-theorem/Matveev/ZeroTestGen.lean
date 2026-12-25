module

public import Matveev.ZeroTestS

/-!
# A generic zero test over a number field ([M] (17.2), (18.1))

Blueprint M6c5b. Let `L` be a number field and `γ = Σ_u k_u δ_u p_u ∈ L` with `k_u ∈ ℤ`,
`|k_u|q_u ≤ c`, `w(δ_u) ≤ e^{E(w)}` at every place `w`, and `p ≠ 0`. Suppose that at the place
of an embedding `σ'`: `|σ'γ| ≤ e^{E(v_{σ'})} S_{σ'} c Y`, with `S_{σ'} = Σ_u |σ'p_u|q_u⁻¹`. Then
`γ = 0` as soon as `Σ_w E(w) + [L:ℚ](ln c + ln √|U|) + ln ‖p‖ + κ_{σ'} ln Y < 0`
(`zero_test_gen`). This is the argument of `ZeroTestS` with abstract inputs. It is used over
`K_n = K(ϑ^{1/2})` in §18.
-/

@[expose] public section

open Real Finset Height AdmissibleAbsValues NumberField

namespace Matveev

set_option maxHeartbeats 1000000 in -- the assembly over all places
/-- **The generic zero test** (see the module docstring). -/
theorem zero_test_gen {L : Type*} [Field L] [NumberField L] {U : Type*} [Fintype U]
    [Nonempty U] (γ : L) (k : U → ℤ) (δ p : U → L)
    (hγ : γ = ∑ u, (k u : L) * δ u * p u) (q : U → ℝ) (hq : ∀ u, 0 < q u) {c : ℝ} (hc : 0 < c)
    (hk : ∀ u, |(k u : ℝ)| * q u ≤ c) (E : AbsoluteValue L ℝ → ℝ) (hE : FinNA E)
    (hδ : ∀ u (w : AbsoluteValue L ℝ), w (δ u) ≤ exp (E w)) (hp : p ≠ 0) (σ' : L →+* ℂ)
    {Y : ℝ} (hY0 : 0 < Y)
    (hσ : ‖σ' γ‖ ≤ exp (E (place σ')) * ((∑ u, ‖σ' (p u)‖ * (q u)⁻¹) * c * Y))
    {Et Lp : ℝ} (hEt : placeSum E ≤ Et) (hLp : log (wLen (fun u ↦ (q u)⁻¹) p) ≤ Lp)
    (hneg : Et + Module.finrank ℚ L * (log c + log √(Fintype.card U : ℝ)) + Lp +
      (by classical exact ((archAbsVal (K := L)).count (place σ') : ℝ)) * log Y < 0) :
    γ = 0 := by
  classical
  by_contra hΓ
  set w : U → ℝ := fun u ↦ (q u)⁻¹ with hw
  have hw0 : ∀ u, 0 < w u := fun u ↦ inv_pos.mpr (hq u)
  have hJ0 : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hsJ : 0 < √(Fintype.card U : ℝ) := sqrt_pos.mpr hJ0
  have hvΓ : ∀ v : AbsoluteValue L ℝ, 0 < v γ := fun v ↦ v.pos hΓ
  -- the archimedean places
  have harch : ∀ v ∈ archAbsVal (K := L), log (v γ) ≤
      E v + (log c + log √(Fintype.card U : ℝ)) + log (wArch w v p) +
        (if v = place σ' then log Y else 0) := by
    intro v hv
    have hW := wArch_pos w hw0 v hp
    by_cases hvσ : v = place σ'
    · subst hvσ
      simp only [↓reduceIte]
      have hS : ∑ u, ‖σ' (p u)‖ * (q u)⁻¹ ≤ √(Fintype.card U : ℝ) * wArch w (place σ') p := by
        unfold wArch
        simp only [place_apply, hw]
        exact sum_le_sqrt_card_mul (fun u ↦ ‖σ' (p u)‖ * (q u)⁻¹)
      have h2 : (place σ') γ ≤ exp (E (place σ')) *
          (√(Fintype.card U : ℝ) * wArch w (place σ') p * c * Y) := by
        rw [place_apply]
        refine hσ.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
        gcongr
      have h3 := log_le_log (hvΓ _) h2
      rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul (by positivity) hY0.ne',
        log_mul (by positivity) hc.ne', log_mul hsJ.ne' hW.ne'] at h3
      linarith
    · simp only [hvσ, ↓reduceIte, add_zero]
      have h1 : v γ ≤ c * exp (E v) * (√(Fintype.card U : ℝ) * wArch w v p) := by
        rw [hγ]
        refine (v.sum_le _ _).trans ?_
        have hterm : ∀ u, v ((k u : L) * δ u * p u) ≤ c * exp (E v) * (v (p u) * w u) := by
          intro u
          rw [map_mul, map_mul, arch_intCast hv]
          have h1 := hk u
          have h2 := hδ u v
          have hq0 := hq u
          calc |(k u : ℝ)| * v (δ u) * v (p u)
              = (|(k u : ℝ)| * q u) * v (δ u) * (v (p u) * w u) := by
                rw [hw]; field_simp
            _ ≤ c * exp (E v) * (v (p u) * w u) := by
                have : 0 ≤ v (p u) * w u := by have := hw0 u; positivity
                gcongr
        refine (sum_le_sum fun u _ ↦ hterm u).trans ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold wArch
        exact sum_le_sqrt_card_mul _
      have h3 := log_le_log (hvΓ v) h1
      rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (exp_pos _).ne', log_exp,
        log_mul hsJ.ne' hW.ne'] at h3
      linarith
  -- the finite places
  have hna : ∀ v : nonarchAbsVal (K := L), log (v.val γ) ≤
      E v.val + log (⨆ u, v.val (p u)) := by
    intro v
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
    have hsup : 0 < ⨆ u, v.val (p u) :=
      lt_of_lt_of_le (v.val.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
    have h1 : v.val γ ≤ exp (E v.val) * ⨆ u, v.val (p u) := by
      rw [hγ]
      have h := abv_dot_le_iSup (isNonarchimedean v.val v.prop) (fun u ↦ (k u : L) * δ u) p
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg_of_nonnegHomClass _ _))
      refine ciSup_le fun u ↦ ?_
      rw [map_mul]
      have := nonarch_intCast_le_one v.prop (k u)
      calc v.val (k u : L) * v.val (δ u) ≤ 1 * exp (E v.val) :=
            mul_le_mul this (hδ u v.val) (v.val.nonneg _) zero_le_one
        _ = exp (E v.val) := one_mul _
    have h3 := log_le_log (hvΓ _) h1
    rw [log_mul (exp_pos _).ne' hsup.ne', log_exp] at h3
    exact h3
  -- sum over the places
  have h0 := placeSum_log hΓ
  unfold placeSum at h0
  have hFΓ : FinNA fun v : AbsoluteValue L ℝ ↦ log (v γ) := FinNA.comp hΓ log_one
  have hFsup : FinNA fun v : AbsoluteValue L ℝ ↦ log (⨆ u, v (p u)) := by
    have hm := hasFiniteMulSupport_iSup (x := p) hp
    refine Set.Finite.subset hm fun v hv ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
    intro h; rw [h, log_one] at hv; exact hv rfl
  have hA1 := Multiset.sum_map_le_sum_map _ _ harch
  have hA2 : ((archAbsVal (K := L)).map fun v ↦ E v + (log c + log √(Fintype.card U : ℝ)) +
        log (wArch w v p) + (if v = place σ' then log Y else 0)).sum =
      ((archAbsVal (K := L)).map E).sum +
        Module.finrank ℚ L * (log c + log √(Fintype.card U : ℝ)) +
        ((archAbsVal (K := L)).map fun v ↦ log (wArch w v p)).sum +
        ((archAbsVal (K := L)).count (place σ') : ℝ) * log Y := by
    rw [Multiset.sum_map_add, Multiset.sum_map_add, Multiset.sum_map_add, sum_map_ite_eq,
      Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    have hcard : ((archAbsVal (K := L)).card : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast totalWeight_eq_finrank (K := L)
    rw [hcard]
  have hN1 : ∑ᶠ v : nonarchAbsVal (K := L), log (v.val γ) ≤
      ∑ᶠ v : nonarchAbsVal (K := L), (E v.val + log (⨆ u, v.val (p u))) :=
    finsum_le_finsum hFΓ (hE.add hFsup) hna
  have hN2 : ∑ᶠ v : nonarchAbsVal (K := L), (E v.val + log (⨆ u, v.val (p u))) =
      ∑ᶠ v : nonarchAbsVal (K := L), E v.val +
        ∑ᶠ v : nonarchAbsVal (K := L), log (⨆ u, v.val (p u)) :=
    finsum_add_distrib hE hFsup
  have hlog := log_wLen_eq w hw0 hp
  unfold placeSum at hEt
  linarith


/-- `‖p‖_w > 0` for `p ≠ 0`. -/
lemma wLen_pos {L : Type*} [Field L] [NumberField L] {U : Type*} [Fintype U] (w : U → ℝ)
    (hw : ∀ j, 0 < w j) {p : U → L} (hp : p ≠ 0) : 0 < wLen w p := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hp
  have : Nonempty U := ⟨j₀⟩
  have hsup : ∀ v : AbsoluteValue L ℝ, 0 < ⨆ u, v (p u) := fun v ↦
    lt_of_lt_of_le (v.pos hj₀) (Finite.le_ciSup_of_le j₀ le_rfl)
  unfold wLen
  refine mul_pos (Multiset.prod_pos fun x hx ↦ ?_) ?_
  · obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
    exact wArch_pos w hw v hp
  · have hm := hasFiniteMulSupport_iSup (x := p) hp
    rw [finprod_eq_prod _ hm]
    exact prod_pos fun v _ ↦ hsup v.val

end Matveev
