module

public import Matveev.Kummer18
public import Matveev.ExpPart

/-!
# The Kummer splitting ([M] (18.3)–(18.4))

Blueprint M6c5g1. Let `t_u ∈ 𝓜ₙ` and `a_u ∈ K` (`u ∈ U`) with `Σ_u σ(a_u)ω_{t_u} = 0` in `ℂ`,
`ω_t = e^{½t·ℓ}`. Group the `u` by the class of `t_u` in `𝓜ₙ/2𝓜ₙ`. In the class of `u`, with
representative `r`, `ω_{t_u} = σ(ᾱ^{μ_u})ω_{t_r}`, `μ_u = (t_u − t_r)/2 ∈ 𝓜ₙ`. The roots of
distinct classes are linearly independent over `K` (`kummer_sqrt_indep`, with
`half_mem_of_ratio`), so every class sum vanishes. The class of `0` gives
`Σ_{u : t_u/2 ∈ 𝓜ₙ} a_u ᾱ^{t_u/2} = 0` (`kummer_split`).
-/

@[expose] public section

open Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [NumberField K] in
/-- `ω_t = σ(ᾱ^{(t − t')/2})ω_{t'}`. -/
lemma halfRoot_eq_mul (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) (t t' : ι → ℝ)
    (h : (1 / 2 : ℝ) • (t - t') ∈ fracMult σ α ℓ) :
    halfRoot ℓ t = σ (expPart σ α ℓ h) * halfRoot ℓ t' := by
  rw [← expPart_exp h]
  unfold halfRoot
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

open Classical in
/-- **The Kummer splitting** (see the module docstring). -/
theorem kummer_split (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) {U : Type*} [Fintype U]
    (t : U → ι → ℝ) (ht : ∀ u, t u ∈ fracMult σ α ℓ) (a : U → K)
    (hrel : ∑ u, σ (a u) * halfRoot ℓ (t u) = 0) :
    ∑ u, (if h : (1 / 2 : ℝ) • t u ∈ fracMult σ α ℓ then a u * expPart σ α ℓ h else 0) = 0 := by
  classical
  set G := fracMult σ α ℓ with hG
  let r : Setoid U :=
    { r := fun u u' ↦ (1 / 2 : ℝ) • (t u - t u') ∈ G
      iseqv := ⟨fun u ↦ by simp only [sub_self, smul_zero]; exact zero_mem G,
        fun {u u'} h ↦ by
          have := neg_mem h; rwa [← smul_neg, neg_sub] at this,
        fun {u u' u''} h h' ↦ by
          have := add_mem h h'; rwa [← smul_add, sub_add_sub_cancel] at this⟩ }
  have hr : ∀ u u', u ≈ u' ↔ (1 / 2 : ℝ) • (t u - t u') ∈ G := fun _ _ ↦ Iff.rfl
  -- the representatives and the coefficients `μ_u`
  have hμ : ∀ u, (1 / 2 : ℝ) • (t u - t (⟦u⟧ : Quotient r).out) ∈ G := fun u ↦
    (hr _ _).mp (Setoid.symm (Quotient.mk_out u))
  set Acoef : Quotient r → K := fun c ↦
    ∑ u ∈ univ.filter (fun u ↦ (⟦u⟧ : Quotient r) = c), a u * expPart σ α ℓ (hμ u) with hAdef
  set β : Quotient r → ℂ := fun c ↦ halfRoot ℓ (t c.out) with hβdef
  -- the class decomposition of the relation
  have hrel' : ∑ c ∈ (univ : Finset (Quotient r)), σ (Acoef c) * β c = 0 := by
    rw [← hrel, ← sum_fiberwise univ (fun u ↦ (⟦u⟧ : Quotient r))]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hAdef, map_sum, sum_mul]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' : (⟦u⟧ : Quotient r) = c := (mem_filter.mp hu).2
    subst hu'
    rw [map_mul, mul_assoc, ← halfRoot_eq_mul σ α ℓ (t u) _ (hμ u)]
  -- Kummer: all the class sums vanish
  have hK := kummer_sqrt_indep σ β (fun c ↦ halfRoot_ne_zero ℓ _)
    (fun c ↦ ⟨expPart σ α ℓ (ht c.out), by rw [hβdef]; simp only; rw [halfRoot_sq, expPart_exp (ht c.out)]⟩)
    (fun c c' hcc' γ hγ ↦ hcc' (by
      have h := half_mem_of_ratio σ α ℓ (ht c.out) (ht c'.out) hγ
      have := Quotient.sound ((hr _ _).mpr h)
      rwa [Quotient.out_eq, Quotient.out_eq] at this))
    univ Acoef hrel'
  -- the class of `0`
  by_cases h0 : ∃ u₀, (1 / 2 : ℝ) • t u₀ ∈ G
  · obtain ⟨u₀, hu₀⟩ := h0
    set c₀ : Quotient r := ⟦u₀⟧ with hc₀
    set v := c₀.out with hvdef
    have hv : (1 / 2 : ℝ) • t v ∈ G := by
      have h1 : (1 / 2 : ℝ) • (t v - t u₀) ∈ G := (hr _ _).mp (Quotient.mk_out u₀)
      have := add_mem hu₀ h1
      rwa [← smul_add, add_sub_cancel] at this
    have hiff : ∀ u, (1 / 2 : ℝ) • t u ∈ G ↔ (⟦u⟧ : Quotient r) = c₀ := by
      intro u
      constructor
      · intro hu
        apply Quotient.sound
        rw [hr]
        have := sub_mem hu hu₀
        rwa [← smul_sub] at this
      · intro hu
        have h1 : (1 / 2 : ℝ) • (t u - t u₀) ∈ G := (hr _ _).mp (Quotient.exact hu)
        have := add_mem h1 hu₀
        rwa [← smul_add, sub_add_cancel] at this
    have hA0 := hK c₀ (mem_univ _)
    calc ∑ u, (if h : (1 / 2 : ℝ) • t u ∈ G then a u * expPart σ α ℓ h else 0)
        = ∑ u, (if (⟦u⟧ : Quotient r) = c₀ then
            a u * expPart σ α ℓ (hμ u) * expPart σ α ℓ hv else 0) := by
          refine sum_congr rfl fun u _ ↦ ?_
          by_cases hu : (1 / 2 : ℝ) • t u ∈ G
          · have hu' := (hiff u).mp hu
            rw [dite_eq_left hu, ite_eq_left hu', mul_assoc]
            congr 1
            apply σ.injective
            rw [map_mul, ← expPart_exp, ← expPart_exp, ← expPart_exp, ← Complex.exp_add]
            congr 1
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ ↦ ?_
            have e : (⟦u⟧ : Quotient r).out = v := by rw [hu']
            rw [e]
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            push_cast; ring
          · rw [dite_eq_right hu, ite_eq_right (fun h ↦ hu ((hiff u).mpr h))]
      _ = Acoef c₀ * expPart σ α ℓ hv := by
          rw [← sum_filter, hAdef, sum_mul]
      _ = 0 := by rw [hA0, zero_mul]
  · push Not at h0
    exact sum_eq_zero fun u _ ↦ by rw [dite_eq_right (h0 u)]

end Matveev
