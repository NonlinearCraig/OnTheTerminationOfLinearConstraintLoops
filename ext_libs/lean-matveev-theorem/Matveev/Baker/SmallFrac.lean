module

public import Matveev.Baker.Lemma6Step

/-!
# Baker's Chapter 3: smallness of the auxiliary function off the integers

Blueprint C9d. Once the proxies vanish at `1, …, R₀` for all orders `≤ T` (`ProxVanish`, the
output of Lemma 6), the values `f_{m₀, m}(r)` there are just proxy errors `≤ ε`, so the
derivatives of `f = f_{0,0}` of order `< s ≤ T` are `≤ (N+1)^s ε` (`norm_iteratedDeriv_fG_le`),
and the approximate Schwarz lemma (`norm_le_of_approx_zeros_nat`) bounds `f` **anywhere** on
`|w| ≤ ρ`, in particular at the fractional points `w = l/k`:

* `norm_fG_zero_le_of_proxVanish`: `|f(w)| ≤ (M + E)(2ρ/(R − ρ))^{R₀ s} + E`,
  `E = (N+1)^s ε s R₀ (8R)^{s R₀}/((R₀−1)!)^s`;
* `norm_fG_zero_le_explicit`: with `ρ = R₀ t`, `R = R₀ t^{m+1}`, `M = supB` (order `0`) and
  `ε = epsB` (points `≤ R₀`, orders `≤ T`):
  `|f(w)| ≤ M (4/t^m)^{R₀ s} + 2 (N+1)^s ε s R₀ (R₀ (8 e t^{m+1})^{R₀})^s`.
-/

@[expose] public section

open Real Metric Finset Height

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

/-- **Smallness anywhere on a disc** from vanishing proxies at `1, …, R₀`. -/
theorem norm_fG_zero_le_of_proxVanish {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ T s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R) (hM : 1 ≤ M)
    (hε : 0 ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₀ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      (M + ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) +
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3
  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r hrR m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ k < s,
      ‖iteratedDeriv k (f 0 0) r‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro r hr1 hrR k hk
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr1 hrR) k 0 0 (by simp; omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  exact norm_le_of_approx_zeros_nat ((A.toData σ ℓ).differentiable_fG _ _ _ _ 0 0)
    (s := s) hR₀ (mul_nonneg (by positivity) hε) hρ hR₀ρ hρR hR1 hM hsmall hbound hw

/-- **Smallness off the integers, explicit.** With the points `1, …, R₀` (proxies vanishing
for orders `≤ T`), `s ≤ T` derivatives, `ρ = R₀ t`, `R = R₀ t^{m+1}`, `M = supB` and
`ε = epsB`, every `|w| ≤ R₀ t` has
`|f(w)| ≤ M (4/t^m)^{R₀ s} + 2 (N+1)^s ε s R₀ (R₀ (8 e t^{m+1})^{R₀})^s`. -/
theorem norm_fG_zero_le_explicit [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ R₀ * t) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
        2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
          (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s) := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h T R₀ P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h 0 hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 ≤ ε := by
    have hS := one_le_stBound La L h T hB (R := ((R₀ : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    simp only [hε, epsB]
    have : (0 : ℝ) ≤ stBound La L h T Bc R₀ Wb := by linarith
    positivity
  have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
  have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
    rw [htm1]
    linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]
  -- the analytic bound
  have hmain := norm_fG_zero_le_of_proxVanish (A := A) (σ := σ) (ℓ := ℓ) (p := p) (s := s)
    hvan hsT hR₀ (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb) (ε := ε) hRt0
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (by
      rw [htm1]
      nlinarith [mul_le_mul_of_nonneg_left htm hRt0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0
    (fun z hz ↦ (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW (T := 0)
      (by simp) (by positivity) (mem_closedBall_zero_iff.mp hz))
    (by
      intro l hl m₀ m' hm'
      have hlr : (l : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hl
      have hsl : (l : ℝ) * L * δ' ≤ 1 := le_trans (by gcongr) hsmall
      refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
      have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
        (Wb := Wb) (show m₀ ≤ T by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
      have hSt0 : 0 ≤ stBound La L h T Bc ((R₀ : ℕ) : ℝ) Wb :=
        zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
      have hlL : (l : ℝ) * L * δ' ≤ (R₀ : ℝ) * L * δ' := by gcongr
      rw [hε]
      unfold epsB
      rw [mul_assoc ((box3 N La L).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
        (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
        (mul_nonneg (by positivity) hSt0)) (by positivity))
    hw
  -- comparing the two terms
  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * ((R₀ : ℝ) * t ^ (m + 1))) ^ (s * R₀) /
    ((R₀ - 1).factorial) ^ s with hE
  set q := 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) with hq
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hden.le
  have hq4 : q ≤ 4 / (t : ℝ) ^ m := by
    rw [hq, div_le_div_iff₀ hden (by positivity), htm1]
    have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
      have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
      positivity
    linarith
  have hq1 : q ≤ 1 := hq4.trans (by rw [div_le_one (by positivity)]; linarith)
  have hEX : E ≤
      ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s := by
    have hfd := pow_div_factorial_pred_le hR₀ (c := (t : ℝ) ^ (m + 1)) (by positivity)
    rw [hE, mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
    gcongr
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hqp : q ^ (R₀ * s) ≤ (4 / (t : ℝ) ^ m) ^ (R₀ * s) := pow_le_pow_left₀ hq0 hq4 _
  have hqp1 : q ^ (R₀ * s) ≤ 1 := pow_le_one₀ hq0 hq1
  calc _ ≤ (Mb + E) * q ^ (R₀ * s) + E := hmain
    _ = Mb * q ^ (R₀ * s) + E * q ^ (R₀ * s) + E := by ring
    _ ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) + E * 1 + E := by gcongr
    _ ≤ _ := by linarith

end Matveev.Baker.AlgData
