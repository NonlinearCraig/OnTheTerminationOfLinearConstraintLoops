module

public import Matveev.Baker.LiouvilleFrac
public import Matveev.Baker.SmallFrac

/-!
# Baker's Chapter 3 Lemma 7: the proxies vanish at `l/k`

Blueprint C9e, part B. For `k = 2^e` and the points `w = l/k`:

* `|f(l/k)| ≤ smallFracBound` from the vanishing proxies at `1, …, R₀` (C9d);
* `|f(l/k) − ξ'_ℂ(l)| ≤ fracErrBound` (C9c);
* if `ξ'_ℂ(l) ≠ 0`, then `1 ≤ C |ξ'_ℂ(l)| H^{D (kD)^{N+1}}` (Liouville in `K'`, C9e part A).

Hence `ξ'_ℂ(l) = 0` as soon as `C (smallFracBound + fracErrBound) H^{D (kD)^{N+1}} < 1`
(`ξFrac_eq_zero`).
-/

@[expose] public section

open Real Finset Height NumberField

namespace Matveev.Baker

/-- The C9d bound for `|f(w)|`, `|w| ≤ R₀ t`. -/
noncomputable def smallFracBound (N La L h T s t m R₀ P : ℕ) (Bc Bℓ δ' : ℝ) : ℝ :=
  supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
    2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
      (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s)

/-- The C9c bound for the proxy error at `l/k`. -/
noncomputable def fracErrBound (N La L h k l P : ℕ) (Bℓ δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
    Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ')))

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 7, one point.** If the proxies vanish at `1, …, R₀` for orders `≤ T`, and
`C (smallFracBound + fracErrBound) H^{D (kD)^{N+1}} < 1`, then the proxy at `l/k` vanishes. -/
theorem ξFrac_eq_zero (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k : ℕ} (hke : k = 2 ^ e) {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {l : ℕ} (hlk : (l : ℝ) / k ≤ R₀ * t) (hsmall' : (l : ℝ) / k * L * δ' ≤ 1)
    (hnum : fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) <
        1) :
    ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0 := by
  by_contra hξ
  have hL := one_le_liouville_frac hℓ hℓn hδa hδGa iα iαn gα gαn hke p hP hp hξ
  set ξc := ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k)
  have hw : ‖(l : ℂ) / k‖ ≤ R₀ * t := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlk
  have hf : ‖f‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' :=
    norm_fG_zero_le_explicit hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hΛ hδ hP hp hvan hsT hR₀ hs ht hm
      hsmall hw
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have herr : ‖f - ξc‖ ≤ fracErrBound N La L h k l P Bℓ δ' :=
    norm_fG_frac_sub_le (A := A) p hpc hℓB hℓnB hΛ hsmall'
  have hξc : ‖ξc‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
      fracErrBound N La L h k l P Bℓ δ' := by
    have := norm_sub_norm_le ξc f
    rw [norm_sub_rev] at this
    linarith
  have hH0 : 0 ≤ fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
    unfold fracHouse
    have := one_le_fracA e h l La L
    have hGa0 : 0 ≤ Ga := (Nat.cast_nonneg δa).trans hδGa
    positivity
  have hC0 : (0 : ℝ) ≤ fracScale N e h L l δa := Nat.cast_nonneg _
  have : (fracScale N e h L l δa : ℝ) * ‖ξc‖ * fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) ≤
      fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξc hC0) hH0
  linarith

end AlgData

end Matveev.Baker
