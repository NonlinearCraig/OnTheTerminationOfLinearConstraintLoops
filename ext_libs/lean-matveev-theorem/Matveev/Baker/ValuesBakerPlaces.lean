module

public import Matveev.Baker.ValuesBaker
public import Matveev.Baker.ValuesPlaces
public import Matveev.Baker.SizeBox
public import Matveev.Liouville

/-!
# Heights of Baker's Chapter 3 proxies, place by place

Blueprint C5, third part (Baker, *Transcendental Number Theory*, Ch. 3, Lemma 5, second part).
Chapter 3 indices are `i = (λ₋₁, (λ₀, (λ_r)_r, λₙ)) ∈ [0, L₋₁] × [0, L]^{N+2}` (`box3`), with
polynomial factor `Δ(X + λ₋₁; h)^{λ₀+1}` (`F3`) and frequency `((λ_r)_r, λₙ)` (`lam3`). Let `V` be
a common multiple of `l + λ₋₁ + 1, …, l + λ₋₁ + h` for all `λ₋₁ ≤ L₋₁` (for instance
`V(l; L₋₁ + h)`). Then the cleared proxy `ξ' = V^{m₀} ξ` (Baker's `Q` times `v(l; 2h)^{m₀}`)
satisfies, at every place, the bound of `ValuesPlaces.lean` with the constant

`QB = m₀! V^{m₀} 2^{(l + L₋₁ + h + 1)(L + 1)} (L + 1)^{m₀}`        (`bakerQB`)

in place of Chapter 2's `qBound` (`abv_ξ3_le`). Hence (`logHeight₁_ξ3_le_places`)

`h(ξ') ≤ D log max(#S P (m₀+1) QB (2L)^{|m|}, 1) + lL (h(αₙ) + Σ h(α_r)) + m₀ h(β₀) + Σ m_r h(β_r)`,

and Liouville gives `log |σ ξ| ≥ −h(ξ') − m₀ log V` when `ξ ≠ 0` (`log_norm_ξ3_ge`).
-/

@[expose] public section

open Height Real Polynomial NumberField Finset AdmissibleAbsValues

namespace Matveev.Baker

/-- Chapter 3 indices `(λ₋₁, (λ₀, (λ_r)_r, λₙ))`. -/
abbrev Idx3 (N : ℕ) := ℕ × Idx N

/-- Baker's polynomial factor `Δ(X + λ₋₁; h)^{λ₀+1}`. -/
noncomputable def F3 (K : Type*) [Field K] {N : ℕ} (h : ℕ) (i : Idx3 N) : Polynomial K :=
  bakerF h i.1 (i.2.1 + 1)

/-- The frequency `((λ_r)_r, λₙ)` of the Chapter 3 index `i`. -/
def lam3 {N : ℕ} (i : Idx3 N) : (Fin N → ℕ) × ℕ := i.2.2

/-- Baker's Chapter 3 box `[0, L₋₁] × [0, L]^{N+2}`. -/
def box3 (N La L : ℕ) : Finset (Idx3 N) := range (La + 1) ×ˢ box N L

lemma mem_box3 {N La L : ℕ} {i : Idx3 N} : i ∈ box3 N La L ↔ i.1 ≤ La ∧ i.2 ∈ box N L := by
  simp [box3]

lemma card_box3 (N La L : ℕ) : (box3 N La L).card = (La + 1) * (L + 1) ^ (N + 2) := by
  rw [box3, card_product, card_range, card_box]

/-- The integer constant replacing Chapter 2's `qBound`. -/
noncomputable def bakerQB (La L h l m₀ V : ℕ) : ℕ :=
  m₀.factorial * V ^ m₀ * 2 ^ ((l + La + h + 1) * (L + 1)) * (L + 1) ^ m₀

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N}
  {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

section CharZero

variable [CharZero K]

/-- The polynomial part, cleared:
`v(V^{m₀} Q_{λₙβ₀, F_i, m₀}(l)) ≤ κ(m₀+1) κ(QB) max(v β₀, 1)^{m₀}`. -/
lemma abv_QP3_le {La L h l m₀ V : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV]
  have hmax : 0 ≤ max (v A.β₀) 1 := zero_le_one.trans (le_max_right _ _)
  have h := hκ.sum_le (range (m₀ + 1))
    (fun μ ↦ (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ))
    (B := κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)
    (mul_nonneg (hκ.nonneg _) (pow_nonneg hmax _)) ?_
  · simpa using h
  intro μ hμ
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  -- the natural coefficient `n_μ λₙ^{m₀−μ}` is at most `QB`
  have hN : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤
      bakerQB La L h l m₀ V := by
    have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
        m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
      exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ' hV
    have h2 : 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) ≤ 2 ^ ((l + La + h + 1) * (L + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
    have h3 : (lam3 i).2 ^ (m₀ - μ) ≤ (L + 1) ^ m₀ :=
      (Nat.pow_le_pow_left (by simp only [lam3]; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    unfold bakerQB
    calc bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ)
        ≤ m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) * (L + 1) ^ m₀ :=
          Nat.mul_le_mul h1 h3
      _ ≤ _ := by gcongr
  have heq : (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : K) * ((lam3 i).2 * A.β₀) ^ (m₀ - μ) =
      ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (pow_nonneg (v.nonneg _) _)
    (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (Nat.sub_le _ _)

/-- Place-wise bound for one cleared term `V^{m₀} τ_i`. -/
lemma abv_τ3_le {La L h l m₀ V : ℕ} (m : Fin N → ℕ) {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l) ≤
      κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) * (κ 2 * κ L) ^ (∑ r, m r) *
        ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x := by
  obtain ⟨-, hi2⟩ := mem_box3.mp hi
  obtain ⟨-, hlamr, hlamn⟩ := mem_box.mp hi2
  have hQ := abv_QP3_le (A := A) hκ hi hV (m₀ := m₀)
  have hj : (∀ r, ((0 : ℕ), lam3 i).2.1 r ≤ L) ∧ ((0 : ℕ), lam3 i).2.2 ≤ L := ⟨hlamr, hlamn⟩
  have hγ : v (∏ r, A.γ (0, lam3 i) r ^ m r) ≤
      ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ hj r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) :=
    fun x e he ↦ by
      rw [v.map_pow]
      exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hlamr r))
      (hpow _ _ hlamn) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  have hsplit : (V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l =
      ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) *
        (∏ r, A.γ (0, lam3 i) r ^ m r) *
        ((∏ r, A.α r ^ (l * (lam3 i).1 r)) * A.αn ^ (l * (lam3 i).2)) := by
    rw [τG]; ring
  calc v ((V : K) ^ m₀ * A.τG (F3 K h) lam3 i m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (bakerQB La L h l m₀ V) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        rw [hsplit, v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
        ring

/-- **Place-wise bound for the cleared proxy** `V^{m₀} ξ`. -/
theorem abv_ξ3_le (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    v ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      κ (box3 N La L).card * (κ P * (κ (m₀ + 1) * κ (bakerQB La L h l m₀ V) *
        (κ 2 * κ L) ^ (∑ r, m r) * ∏ x, max (v (A.vars x)) 1 ^ expo L l m₀ m x)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  rw [ξG, mul_sum]
  refine hκ.sum_le _ _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (prod_nonneg fun x _ ↦ pow_nonneg (hmax _) _))) fun i hi ↦ ?_
  rw [mul_left_comm, v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp i hi)))
    (abv_τ3_le hκ m hi (hV i.1 (mem_box3.mp hi).1)) (v.nonneg _) (h0 _)

end CharZero

omit hκ

variable [NumberField K]

/-- **Height of the cleared proxy** `ξ' = V^{m₀} ξ`, place by place. -/
theorem logHeight₁_ξ3_le_places (p : Idx3 N → ℤ) {La L h l m₀ V P : ℕ} (m : Fin N → ℕ)
    (hV : ∀ a ≤ La, ∀ j < h, l + a + j + 1 ∣ V) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) :
    logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (m₀ + 1) *
        bakerQB La L h l m₀ V * (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ3_le (IsSumBound.natCast w.val) p m hV hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ3_le (IsSumBound.one (isNonarchimedean _ v.prop)) p m hV hp (A := A)

/-- **Liouville for the Chapter 3 proxies.** If `ξ ≠ 0` and `V ≥ 1`, then
`log |σ ξ| ≥ −h(V^{m₀} ξ) − m₀ log V`. -/
theorem log_norm_ξ3_ge (σ : K →+* ℂ) (p : Idx3 N → ℤ) {La L h l m₀ V : ℕ} (m : Fin N → ℕ)
    (hV1 : 1 ≤ V) :
    -(logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) + m₀ * log V) ≤
      log ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hL := neg_logHeight₁_le_log_norm σ ((V : K) ^ m₀ * ξ)
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast] at hL
  rcases eq_or_ne ‖σ ξ‖ 0 with h0 | h0
  · rw [h0, log_zero]
    have : 0 ≤ logHeight₁ ((V : K) ^ m₀ * ξ) := zero_le_logHeight₁ _
    have : 0 ≤ (m₀ : ℝ) * log V :=
      mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hV1))
    linarith
  rw [log_mul (pow_pos hV0 _).ne' h0, log_pow] at hL
  linarith

end AlgData

end Matveev.Baker
