module

public import Matveev.Baker.Lemma7Numerics
public import Matveev.Baker.Lemma6

/-!
# Baker's Chapter 3 Lemma 7, assembled

Blueprint C9, complete. With Baker's parameters (`t = 2^a`, `M = mexp N m`, `k = 2^{aM}`,
`L = 2^{a(M−2m)}`, `L₋₁ = h − 1`), the integers `p` of Lemma 6 (`lemma6`) make the proxies at the
fractional points vanish:

`ξ'(l) = Σ_i p(i) F_i(l/k) ∏_r e^{l λ_r ℓ_r/k} e^{l λₙ ℓₙ/k} = 0` for `0 ≤ l ≤ h Y_c`

(`lemma7`), under Lemma 6's hypotheses at `J_max`, `HN9` (parameters only) and `Hδ9` (the
approximation `|ℓ̃ₙ − ℓₙ| ≤ δ'`).
-/

@[expose] public section

open Real Finset Height NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}

/-- **Baker's Chapter 3 Lemma 7.** Under the hypotheses of `lemma6` (with `1 ≤ J_max`),
`|ℓₙ| ≤ B_ℓ`, `HN9` and `Hδ9`, the integers `p` of Lemma 6 also make all the proxies at the
points `l/k`, `0 ≤ l ≤ h Y_c`, vanish. -/
theorem lemma7 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax Yc : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ Jmax)
    (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0)
    (hYc : (Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1)))
    (HN9 : Z9 N ((Module.finrank ℚ K * (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) :
          ℝ) (a * mexp N m : ℕ) (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N (siegelConst K) Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (Hδ9 : log δ' + h * (Z9 N ((Module.finrank ℚ K *
          (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        CE9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) (2 ^ (a * mexp N m - Jmax) : ℕ)
          ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * mexp N m) : ℕ) g (cP6 N (siegelConst K) Ga) Bℓ +
        CF9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Bℓ + 4) ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      (∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J))) ∧
      ∀ l ≤ h * Yc, ξFrac (box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m)))) p h
        (2 ^ (a * mexp N m)) l (fun r ↦ Complex.exp (ℓ r / (2 ^ (a * mexp N m) : ℕ)))
        (Complex.exp (ℓn / (2 ^ (a * mexp N m) : ℕ))) = 0 := by
  obtain ⟨p, P, hp0, hP1, hlogP, hpP, hvan⟩ := lemma6 hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0
    hlog hHα hHβ₀ hHβ hΛ hδ hδa hδb hGa hδGa hGb hδGb iα iαn iβ iβ₀ gα gαn gβ gβ₀ ha hm hh hJ
    hkh hg hBcg hGbg hHβg HN1 Hδ
  refine ⟨p, P, hp0, hP1, hlogP, hpP, hvan, fun l hl ↦ ?_⟩
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  obtain ⟨hnum, hsmall, hlk, hsmall'⟩ := lemma7_numerics (N := N) (D := Module.finrank ℚ K)
    (J := Jmax) (Yc := Yc) (l := l) (P := P) (δa := δa) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) (T := 2 ^ (a * mexp N m - Jmax))
    (R₀ := h * 2 ^ (a * Jmax)) (t := 2 ^ a) (e := a * mexp N m) (k := 2 ^ (a * mexp N m))
    rfl rfl rfl rfl rfl rfl rfl ha hm hh hJ1 hJ hkh hδa hδGa hg hB hBcg hBℓ hP1 hlogP hGa hl hYc
    HN9 hδ Hδ9
  exact ξFrac_eq_zero hℓ hℓn hδa hδGa iα iαn gα gαn rfl hP1 hpP hB hβc hβ₀c hℓc hℓB hℓnB hlt hΛ
    hδ (hvan Jmax le_rfl) le_rfl (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha) hm hsmall hlk hsmall' hnum

end Matveev.Baker.AlgData
