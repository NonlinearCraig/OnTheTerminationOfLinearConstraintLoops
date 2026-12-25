module

public import Matveev.Split18

/-!
# The step `(s, n) → (s + 1, 0)` ([M] §18, end)

Blueprint M6c5g3. In the mixed sum `Φ^{mix}_s(x, m̃)` the binomials are
`Δ(N(χ̃(λ_u) − w_s), m̃)` with `χ̃(λ_u) = 2χ̃(λ'_u)`, i.e. `Δ(2N(y_u − w_s/2), m̃)` with
`y_u = χ̃(λ'_u)`. Those of `Φ_{s+1}(x, m̃)` are `Δ(N(y_u − w_{s+1}), m̃)`, polynomials of degree `m_j`
in `y_{u,j}`. The other factors depend on `m̃` only through `m₀`. So Lemma 3.1
(`lemma31_vanish_prod`) turns the vanishing of all `Φ^{mix}_s(x, ·)` into that of all
`Φ_{s+1}(x, ·)` (`phiS_succ_of_mix`). With (18.1) (`Hyp.phiHalf_eq_zero`) and the splitting
(`phiMix_eq_zero`): (17.1) at `(s, n)` implies (17.1) at `(s + 1, 0)` (`Hyp.van_succ_zero`).
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable (A : AuxSetup K ι)

/-- The common factor `d₀Δ^{[m₀]}(2^{S−s−1}x, l₀, H)·σ(ᾱ^{xλ'_u})·σ(p_u)` (zero off `L_{s+1}`). -/
noncomputable def coefMixT (s : ℕ) (x : ℤ) (m₀ : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    ℂ := by
  classical
  exact if h : A.inLs (s + 1) u.2 then
    ((polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s - 1) m₀ u.1 x : ℚ) : ℂ) *
      A.σ (expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)) * A.σ (A.p u)
  else 0

lemma sigma_algebraMap (q : ℚ) : A.σ (algebraMap ℚ K q) = (q : ℂ) := by
  rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast]

/-- The term of the mixed sum, with the binomials in the form of Lemma 3.1. -/
lemma sigma_mix (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.σ (A.coeffMix s x m u * A.p u) = A.coefMixT s x (m A.j₀) u *
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        ((2 * ((intLattice ι).relIndex A.lat : ℂ)) * (A.yv (s + 1) u j - A.wv s j / 2)) := by
  classical
  unfold coeffMix coefMixT
  by_cases h : A.inLs (s + 1) u.2
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, sigma_algebraMap]
    rw [binomPart_eq A s u.2 (A.inLs_of_succ h) m]
    have hp : ∀ j : A.Jdx, ((intLattice ι).relIndex A.lat : ℂ) *
        (((A.chiT (A.lam s u.2) j : ℝ) : ℂ) - -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
          shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ)) =
        (2 * ((intLattice ι).relIndex A.lat : ℂ)) * (A.yv (s + 1) u j - A.wv s j / 2) := by
      intro j
      unfold yv wv
      rw [A.lam_succ s u.2, A.chiT_add]
      push_cast; ring
    simp only [hp]
    ring
  · simp [h]

/-- The term of `Φ_{s+1}(x, m̃)`, with the same common factor. -/
lemma sigma_phiS_succ (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.σ (A.coeffS (s + 1) x m u * A.p u) = A.coefMixT s x (m A.j₀) u *
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (A.yv (s + 1) u j - A.wv (s + 1) j)) := by
  classical
  unfold coeffS coefMixT
  by_cases h : A.inLs (s + 1) u.2
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, sigma_algebraMap]
    rw [binomPart_eq A (s + 1) u.2 h m]
    have e : A.P.S - (s + 1) = A.P.S - s - 1 := by omega
    rw [e]
    unfold yv wv
    ring
  · simp [h]

/-- **Lemma 3.1 across the levels**: if `Φ^{mix}_s(x, m̃') = 0` for all `‖m̃'‖ ≤ M`, then
`Φ_{s+1}(x, m̃) = 0` for `‖m̃‖ ≤ M`. -/
theorem phiS_succ_of_mix (s : ℕ) (x : ℤ) (M : ℕ)
    (hmix : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiMix s x m' = 0) (m : ι → ℕ)
    (hm : ∑ j, m j ≤ M) : A.phiS (s + 1) x m = 0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ) with hNdef
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero hN
  -- the binomial equations at level `s`, for the multi-indices with `j₀`-coordinate `m j₀`
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefMixT s x (m A.j₀) u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval
        ((2 * N) * (A.yv (s + 1) u j - A.wv s j / 2)) = 0 := by
    intro mt hmt
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; have := A.sum_eq_j₀_add m; omega
    have h0 := congrArg A.σ (hmix m' hm')
    rw [map_zero] at h0
    unfold phiMix at h0
    rw [map_sum] at h0
    simp only [A.sigma_mix, hj] at h0
    rw [← h0]
    refine sum_congr rfl fun u _ ↦ congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  -- Lemma 3.1 with `r_j = Δ(N(Y − w_{s+1,j}), m_j)`
  set r : A.Jdx → Polynomial ℂ := fun j ↦
    (mBinom ℂ (m j)).comp (Polynomial.C N * (Polynomial.X - Polynomial.C (A.wv (s + 1) j)))
    with hrdef
  have hr : ∀ j, (r j).natDegree ≤ m j := by
    intro j
    rw [hrdef]; simp only
    rw [Polynomial.natDegree_comp, natDegree_mBinom, natDegree_lin hN, mul_one]
  have hd : ∑ j : A.Jdx, m j ≤ M - m A.j₀ := by have := A.sum_eq_j₀_add m; omega
  have hv := lemma31_vanish_prod h2N (fun j ↦ A.wv s j / 2) (A.coefMixT s x (m A.j₀))
    (A.yv (s + 1)) (M - m A.j₀) hbin r (fun j ↦ m j) hr hd
  apply A.σ.injective
  rw [map_zero, ← hv]
  unfold phiS
  rw [map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [A.sigma_phiS_succ]
  refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
  simp only [hrdef, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  rfl

end

variable {A : AuxSetup K ι} {a : ι → ℝ}

/-- **The step `(s, n) → (s + 1, 0)`** ([M] §18): (17.1) at `(s, n)` implies (17.1) at
`(s + 1, 0)`, for `s + 1 ≤ S`. -/
theorem Hyp.van_succ_zero (hA : A.Hyp a) {s : ℕ} (hs : s + 1 ≤ A.P.S) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : log ‖A.Lam‖ <
      -(1.14 * (2 ^ (A.P.n + 1) * ((2 * (A.P.n : ℝ) + 1) / A.P.κ + 2) * A.P.D * A.P.G)))
    (hind : A.Van s A.P.n) : A.Van (s + 1) 0 := by
  obtain ⟨B⟩ := HalfData.exists A.σ A.α A.ℓ A.hN
  intro x hx m hm
  have hx' : ∃ y : ℤ, x = 2 * y + 1 := by
    have hx2 := hx
    rw [MData.Xset, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero s)] at hx2
    obtain ⟨k, -, hk⟩ := mem_image.mp hx2
    exact ⟨k, hk.symm⟩
  obtain ⟨y, rfl⟩ := hx'
  have hMpos := MData.Mnu_pos A.hP (s + 1) (Nat.zero_le A.P.n)
  set M : ℕ := (A.P.Mnu (s + 1) 0).toNat with hMdef
  have hMc : (M : ℤ) = A.P.Mnu (s + 1) 0 := Int.toNat_of_nonneg hMpos.le
  refine A.phiS_succ_of_mix s (2 * y + 1) M (fun m' hm' ↦ A.phiMix_eq_zero B s y m'
    (hA.phiHalf_eq_zero B hs hp hLp hL₀c hκ hΛ hind y hx m' ?_)) m ?_
  · rw [← hMc]; exact_mod_cast hm'
  · have : ((∑ j, m j : ℕ) : ℤ) ≤ M := by rw [hMc]; exact hm
    exact_mod_cast this

end AuxSetup

end Matveev
