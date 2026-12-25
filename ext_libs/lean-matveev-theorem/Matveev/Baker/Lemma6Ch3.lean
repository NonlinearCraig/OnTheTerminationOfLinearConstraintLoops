module

public import Matveev.Baker.ExtrapCh3

/-!
# Baker's Chapter 3 Lemma 6: the step in terms of three numerical conditions

Blueprint C8c, stages 1–2. `proxVanish_step` (`ExtrapCh3.lean`) needs
`(M + E) q^{R₀ s} + E + ε < |∏ ℓ^m| |σ ξ|` for every nonzero new proxy `ξ`. We split this into

* a **Liouville bound** `e^{−V} ≤ |∏ ℓ^m| |σ ξ|` for nonzero proxies (`exp_neg_le_norm_proxy`,
  from `log_norm_ξ3_ge`, with `V = T·B + h(V_l^{m₀} ξ) + m₀ log V_l`), and
* three **numerical conditions**, each `< e^{−V}/4`: the Schwarz term `M q^{R₀ s}`, the
  interpolation error `E`, and the proxy error `ε` (`proxVanish_step_of_exp`).

Stage 3 (the numerics for Baker's parameters) verifies the three conditions.
-/

@[expose] public section

open Real Metric Finset Height

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

/-- **The step, with exponential conditions.** If every nonzero new proxy satisfies
`e^{−V} ≤ |∏ ℓ^m| |σ ξ|`, `q = 2ρ/(R−ρ) ≤ 1`, and `M q^{R₀ s}`, `E` and `ε` are each
`< e^{−V}/4`, then the proxies vanish at the new points. -/
theorem proxVanish_step_of_exp {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε V : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hLiou : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      exp (-V) ≤ ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖)
    (hSch : M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < exp (-V) / 4)
    (hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s <
      exp (-V) / 4)
    (hεV : ε < exp (-V) / 4) :
    A.ProxVanish La L h p R₁ T' := by
  refine proxVanish_step hvan hs hR₀ hρ hR₀ρ hR₁ρ hρR hR1 hM hε hbound herr ?_
  intro l hl0 hl1 m₀ m hm hne
  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  set q := (2 * ρ / (R - ρ)) ^ (R₀ * s)
  have hq0 : 0 ≤ q := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hq1 : q ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  have hE0 : 0 ≤ E := by positivity
  have hEq : E * q ≤ E := mul_le_of_le_one_right hE0 hq1
  have hL := hLiou l hl0 hl1 m₀ m hm hne
  calc (M + E) * q + E + ε = M * q + E * q + E + ε := by ring
    _ < exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 := by linarith
    _ = exp (-V) := by ring
    _ ≤ _ := hL

variable [NumberField K]

/-- **The Liouville lower bound for Chapter 3 proxies.** If `ξ ≠ 0`, all `ℓ_r ≠ 0` with
`|log |ℓ_r|| ≤ B`, `m₀ + Σ m ≤ T`, `V ≥ 1` and `h(V^{m₀} ξ) ≤ H`, then
`e^{−(T B + H + m₀ log V)} ≤ |∏ ℓ^m| |σ ξ|`. -/
theorem exp_neg_le_norm_proxy (p : Idx3 N → ℤ) {La L h l m₀ V T : ℕ} {m : Fin N → ℕ}
    {B H : ℝ} (hB0 : 0 ≤ B) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hm : m₀ + ∑ r, m r ≤ T) (hV1 : 1 ≤ V)
    (hH : logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤ H)
    (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-(T * B + H + m₀ * log V)) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hσξ : 0 < ‖σ ξ‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hξ)
  have hLiou := log_norm_ξ3_ge (A := A) σ p (La := La) (L := L) (h := h) (l := l) (m₀ := m₀) m hV1
  have hprod0 : ∏ r, ℓ r ^ m r ≠ 0 := prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r)
  have hP : 0 < ‖∏ r, ℓ r ^ m r‖ := norm_pos_iff.mpr hprod0
  -- `log |∏ ℓ^m| ≥ −T B`
  have hlogP : -(T * B) ≤ log ‖∏ r, ℓ r ^ m r‖ := by
    rw [norm_prod, log_prod (fun r _ ↦ by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hℓ0 r)))]
    simp only [norm_pow, log_pow]
    have h1 : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlog r]) (Nat.cast_nonneg _)
    have h2 : ((∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : ∑ r, m r ≤ T)
    rw [← sum_mul] at h1
    push_cast at h2
    nlinarith
  have e1 : exp (-(T * B)) ≤ ‖∏ r, ℓ r ^ m r‖ := by
    rw [← exp_log hP]; exact exp_le_exp.mpr hlogP
  have e2 : exp (-(H + m₀ * log V)) ≤ ‖σ ξ‖ := by
    rw [← exp_log hσξ]; exact exp_le_exp.mpr (by linarith)
  calc exp (-(T * B + H + m₀ * log V)) = exp (-(T * B)) * exp (-(H + m₀ * log V)) := by
        rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul e1 e2 (exp_pos _).le hP.le

end Matveev.Baker.AlgData
