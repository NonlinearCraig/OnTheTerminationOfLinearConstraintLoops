module

public import Matveev.Phi185
public import Matveev.KummerSplit

/-!
# The splitting of §18 and the step `(s, n) → (s + 1, 0)` ([M] (18.3)–(18.4))

Blueprint M6c5g2–g3. Let `x = 2y + 1` and `λ_u = 2^{−s}(l − v₀)`, `λ'_u = λ_u/2`.
* The mixed sum `Φ^{mix}_s(x, m̃) = Σ_{u ∈ L_{s+1}} d₀Δ^{[m₀]}(2^{S−s−1}x, l₀, H)·Δ_s(m̃)·ᾱ^{xλ'_u}·p_u`
  (`phiMix`) has the level-`(s+1)` exponentials but the level-`s` binomials `Δ_s`. It is the
  class-`0` part of `Φ'_s(x/2, m̃)` in the Kummer splitting, so it vanishes once
  `Φ'_s(x/2, m̃) = 0` (`phiMix_eq_zero`).
-/

@[expose] public section

open Real Finset

namespace Matveev

/-- A sum that vanishes off `p` is a sum over the subtype `p`. -/
lemma sum_eq_sum_subtype {α M : Type*} [Fintype α] [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : α → M) (h : ∀ x, ¬ p x → f x = 0) :
    ∑ x, f x = ∑ x : {x // p x}, f x.1 := by
  rw [← sum_filter_of_ne (p := p) (fun x _ hx ↦ by_contra fun hp ↦ hx (h x hp))]
  exact sum_subtype _ (by simp) f

section

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [NumberField K] in
/-- `ᾱ^{μ₁ + μ₂} = ᾱ^{μ₁}ᾱ^{μ₂}`. -/
lemma expPart_add_eq (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) {μ₁ μ₂ μ : ι → ℝ}
    (h₁ : μ₁ ∈ fracMult σ α ℓ) (h₂ : μ₂ ∈ fracMult σ α ℓ) (h : μ ∈ fracMult σ α ℓ)
    (e : μ = μ₁ + μ₂) : expPart σ α ℓ h = expPart σ α ℓ h₁ * expPart σ α ℓ h₂ := by
  apply σ.injective
  rw [map_mul, ← expPart_exp h₁, ← expPart_exp h₂, ← expPart_exp h, ← Complex.exp_add,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [e, Pi.add_apply]; push_cast; ring

end

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- `λ_s = λ_{s+1} + λ_{s+1}`. -/
lemma lam_succ (s : ℕ) (l : {l // l ∈ A.L₀}) : A.lam s l = A.lam (s + 1) l + A.lam (s + 1) l := by
  unfold lam
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  field_simp
  ring

lemma inLs_of_succ {s : ℕ} {l : {l // l ∈ A.L₀}} (h : A.inLs (s + 1) l) : A.inLs s l := by
  unfold inLs at h ⊢
  rw [A.lam_succ]
  exact add_mem h h

/-- `½λ_s = λ_{s+1}`. -/
lemma half_lam (s : ℕ) (l : {l // l ∈ A.L₀}) : (1 / 2 : ℝ) • A.lam s l = A.lam (s + 1) l := by
  rw [A.lam_succ]
  ext j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The coefficient of `p_u` in the mixed sum (zero off `L_{s+1}`). -/
noncomputable def coeffMix (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    K := by
  classical
  exact if h : A.inLs (s + 1) u.2 then
    algebraMap ℚ K (polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s - 1) (m A.j₀) u.1 x *
        binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) (A.inLs_of_succ h) A.hN) m) *
      expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)
  else 0

/-- **The mixed sum** `Φ^{mix}_s(x, m̃)`: level-`(s+1)` exponentials, level-`s` binomials. -/
noncomputable def phiMix (s : ℕ) (x : ℤ) (m : ι → ℕ) : K :=
  ∑ u, A.coeffMix s x m u * A.p u

variable (B : HalfData A.σ A.α A.ℓ)

/-- **The class-`0` part**: `Φ'_s(x/2, m̃) = 0` in `K_n` implies `Φ^{mix}_s(x, m̃) = 0` in `K`,
`x = 2y + 1`. -/
theorem phiMix_eq_zero (s : ℕ) (y : ℤ) (m : ι → ℕ) (hH : A.phiHalf B s y m = 0) :
    A.phiMix s (2 * y + 1) m = 0 := by
  classical
  set U := {u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀} // A.inLs s u.2}
  set t : U → ι → ℝ := fun u ↦ A.lam s u.1.2 with htdef
  have ht : ∀ u : U, t u ∈ A.lat := fun u ↦ u.2
  set a : U → K := fun u ↦ (A.kHalf s (2 * y + 1) m u.1 : K) *
    expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ u.2 y) * A.p u.1 with hadef
  -- the relation in `ℂ`
  have hrel : ∑ u, A.σ (a u) * halfRoot A.ℓ (t u) = 0 := by
    have h0 := congrArg (fun z : B.halfField ↦ (z : ℂ)) hH
    simp only [ZeroMemClass.coe_zero] at h0
    unfold phiHalf at h0
    rw [show ((∑ u, (A.kHalf s (2 * y + 1) m u : B.halfField) * A.deltaH B s y u *
        A.ιL B (A.p u) : B.halfField) : ℂ) = B.halfField.val (∑ u,
        (A.kHalf s (2 * y + 1) m u : B.halfField) * A.deltaH B s y u * A.ιL B (A.p u)) from rfl,
      map_sum] at h0
    rw [sum_eq_sum_subtype (fun u ↦ A.inLs s u.2) _ (fun u hu ↦ by
      have : A.deltaH B s y u = 0 := by unfold deltaH; simp [hu]
      simp [this])] at h0
    rw [← h0]
    refine sum_congr rfl fun u _ ↦ ?_
    have hd : B.halfField.val (A.deltaH B s y u.1) =
        A.σ (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ u.2 y)) * halfRoot A.ℓ (t u) := by
      unfold deltaH
      simp only [u.2, ↓reduceDIte, map_mul]
      exact congrArg₂ (· * ·) rfl (B.exists_half u.2).choose_spec.1
    have hv2 : B.halfField.val (A.ιL B (A.p u.1)) = A.σ (A.p u.1) := rfl
    simp only [map_mul, map_intCast, hd, hv2, hadef]
    ring
  have hK := kummer_split A.σ A.α A.ℓ t ht a hrel
  -- the class-`0` part is the mixed sum
  unfold phiMix
  rw [sum_eq_sum_subtype (fun u ↦ A.inLs s u.2) _ (fun u hu ↦ by
    have : ¬ A.inLs (s + 1) u.2 := fun h ↦ hu (A.inLs_of_succ h)
    unfold coeffMix; simp [this])]
  rw [← hK]
  refine sum_congr rfl fun u _ ↦ ?_
  have hiff : (1 / 2 : ℝ) • t u ∈ A.lat ↔ A.inLs (s + 1) u.1.2 := by
    rw [htdef]; simp only; rw [A.half_lam]; rfl
  by_cases h1 : A.inLs (s + 1) u.1.2
  · have h2 := hiff.mpr h1
    rw [dite_eq_left h2]
    unfold coeffMix
    rw [dite_eq_left h1]
    have hk := A.kHalf_eq s (2 * y + 1) m u.1 u.2
    have hkK : (A.kHalf s (2 * y + 1) m u.1 : K) =
        algebraMap ℚ K (A.ratHalf s (2 * y + 1) m u.1 u.2) := by
      rw [← hk, map_intCast]
    have he := expPart_add_eq A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ u.2 y) h2
      (AddSubgroup.zsmul_mem _ h1 (2 * y + 1)) (by
        rw [htdef]; simp only; rw [A.half_lam, A.lam_succ s]
        ext j; simp only [Pi.add_apply, Pi.smul_apply]; simp only [zsmul_eq_mul, smul_eq_mul]
        push_cast; ring)
    rw [hadef]; simp only
    rw [hkK, he, ratHalf]
    ring
  · rw [dite_eq_right (fun h ↦ h1 (hiff.mp h))]
    unfold coeffMix
    rw [dite_eq_right h1, zero_mul]

end AuxSetup

end Matveev
