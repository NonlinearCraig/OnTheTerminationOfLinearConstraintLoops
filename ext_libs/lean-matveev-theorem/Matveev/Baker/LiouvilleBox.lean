module

public import Matveev.Baker.SizeBox
public import Matveev.Baker.ValuesHeight
public import Matveev.Baker.ValuesPlaces

/-!
# Liouville lower bound for the values of the auxiliary function on Baker's box

Blueprint B3b in the form used by Lemma 4 (Baker, Ch. 2, Lemma 3, second assertion). With the
data bounded by `B ≥ 1` (`|log|ℓ_r|| ≤ B` and all the heights `≤ B`), coefficients `|p(j)| ≤ P`
on the box `[0, L]^{N+2}`, total order `m₀ + Σ m ≤ T`, and `X ≥ L + 1, T + 1, l + 1`: if
`f_{m₀, m}(l) ≠ 0` then

`log |f_{m₀, m}(l)| ≥ −(2TB + D((N + 3 + 2T + L) log(4B²X) + log P) + lL(N+1)B)`.

This combines `log_norm_f_natCast_ge` with the sharp place-wise height bound
`logHeight₁_ξ_le_places`.
-/

@[expose] public section

open Height Real NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 3, Liouville part, on the box.** -/
theorem log_norm_f_box_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {L T l : ℕ} {B X : ℝ} (hB : 1 ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    (P : ℕ) (hP : 1 ≤ P) (p : Idx N → ℤ) (hp : ∀ j ∈ box N L, (p j).natAbs ≤ P)
    (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hlX : (l : ℝ) + 1 ≤ X)
    {m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hf : (A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    -(2 * T * B + Module.finrank ℚ K * ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P) +
        l * L * (N + 1) * B) ≤
      log ‖(A.toData σ ℓ).f (box N L) (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE1 : 1 ≤ E := by nlinarith
  have hXE : X ≤ E := by nlinarith
  have hm₀T : (m₀ : ℝ) ≤ T := by exact_mod_cast (by omega : m₀ ≤ T)
  have h1 := log_norm_f_natCast_ge hℓ hℓn hrel (box N L) p m₀ m l hf
  have h2 := A.logHeight₁_ξ_le_places (box N L) p (l := l) (m₀ := m₀) m
    (fun j hj ↦ mem_box.mp hj) hp
  have hmT : ((m₀ : ℕ) : ℝ) + ∑ r, (m r : ℝ) ≤ T := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  -- the transcendental factor
  have h3 : -(T * B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ := by
    have : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlogℓ r]) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at this
    nlinarith
  -- the heights of the α's
  have h4 : ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) ≤
      l * L * (N + 1) * B := by
    have hs : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    push_cast
    have : (0 : ℝ) ≤ l * L := by positivity
    nlinarith
  -- the heights of the β's
  have h5 : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * B := by
    have hs : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ (∑ r, (m r : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hβ r) (Nat.cast_nonneg _)
    nlinarith
  -- the integer factor
  have h6 : log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
      (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1) ≤ ((N : ℝ) + 3 + 2 * T + L) * log E + log P := by
    have hPE : (1 : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hP)
      (one_le_pow₀ hE1)
    have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
    have h2LE : 2 * (L : ℝ) ≤ E := by nlinarith
    have h2LE' : 2 * (L : ℝ) ≤ E := h2LE
    have hx : ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) ≤ P * E ^ (N + 3 + 2 * T + L) := by
      simp only [card_box, qBound]
      push_cast
      have e1 : ((L : ℝ) + 1) ^ (N + 2) ≤ E ^ (N + 2) := pow_le_pow_left₀ (by positivity) hLE _
      have e2 : (m₀ : ℝ) + 1 ≤ E := by linarith
      have e3 : (2 : ℝ) ^ m₀ * (L : ℝ) ^ m₀ ≤ E ^ T := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      have e4 : ((l : ℝ) + 1) ^ L ≤ E ^ L := pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have e5 : (2 * (L : ℝ)) ^ (∑ r, m r) ≤ E ^ T :=
        (pow_le_pow_left₀ (by positivity) h2LE _).trans (pow_le_pow_right₀ hE1 (by omega))
      calc ((L : ℝ) + 1) ^ (N + 2) * P * (m₀ + 1) * (2 ^ m₀ * L ^ m₀ * (l + 1) ^ L) *
            (2 * L) ^ (∑ r, m r)
          ≤ E ^ (N + 2) * P * E * (E ^ T * E ^ L) * E ^ T := by gcongr
        _ = P * E ^ (N + 3 + 2 * T + L) := by ring
    have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
    calc log (max ((((box N L).card * P * (m₀ + 1) * qBound L l m₀ *
          (2 * L) ^ (∑ r, m r) : ℕ)) : ℝ) 1)
        ≤ log (P * E ^ (N + 3 + 2 * T + L)) :=
          log_le_log (lt_max_of_lt_right one_pos) (max_le hx hPE)
      _ = _ := by
          rw [log_mul hP0 (pow_pos (by linarith) _).ne', log_pow]
          push_cast
          ring
  have hD : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h6 hD
  linarith

end Matveev.Baker.AlgData
