module

public import Matveev.Baker.UpperBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Size of the auxiliary function on Baker's box, exponential form

Blueprint B3a in the form used by Lemma 4. Baker's auxiliary function is a sum over the box
`j ∈ [0, L]^{N+2}` (`box L`). If the data are bounded by `B ≥ 1` (`|β_r|, |β₀|, |ℓ_r| ≤ B`), the
coefficients by `P`, the total order by `T`, and `X` majorizes `L + 1`, `T + 1` and the radius
`R ≥ 1`, then on `|z| ≤ R`

`|f_{m₀, m}(z)| ≤ exp((N + 3 + 2T + L) · log(4B²X) + log P + 2(N+1)B²(L+1)R)`

(`norm_f_box_le_exp`). Only the last term grows like `L R`; everything else is
`O((T + L) log X)`.
-/

@[expose] public section

open Real

namespace Matveev.Baker

/-- Baker's box `[0, L]^{N+2}` of indices `(j₀, (j_r)_r, jₙ)`. -/
def box (N L : ℕ) : Finset (Idx N) :=
  Finset.range (L + 1) ×ˢ (Fintype.piFinset fun _ : Fin N ↦ Finset.range (L + 1)) ×ˢ
    Finset.range (L + 1)

lemma mem_box {N L : ℕ} {j : Idx N} :
    j ∈ box N L ↔ j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L := by
  simp [box]

lemma card_box (N L : ℕ) : (box N L).card = (L + 1) ^ (N + 2) := by
  simp [box, Finset.card_product, Fintype.card_piFinset]
  ring

namespace Data

variable {N : ℕ} (D : Data N) {L : ℕ} {B : ℝ}

section Bounds

variable (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B) (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B)
  {j : Idx N} (hj : j ∈ box N L)
include hB hj

omit hB in
include hβ₀ in
lemma norm_c_le : ‖D.c j‖ ≤ (L + 1) * B := by
  have h := (mem_box.mp hj).2.2
  rw [c, norm_mul, Complex.norm_natCast]
  gcongr
  · exact_mod_cast h.trans (Nat.le_succ L)

include hβ in
lemma norm_γ_le (r : Fin N) : ‖D.γ j r‖ ≤ 2 * (L + 1) * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have h1' : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have h2' : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc ‖D.γ j r‖ ≤ ‖((j.2.1 r : ℕ) : ℂ)‖ + ‖((j.2.2 : ℕ) : ℂ) * D.β r‖ := norm_add_le _ _
    _ ≤ (L + 1) + (L + 1) * B := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        exact hβ r
    _ ≤ 2 * (L + 1) * B := by nlinarith

include hβ hℓ in
lemma norm_P_le {T : ℕ} (m : Fin N → ℕ) (hm : ∑ r, m r ≤ T) :
    ‖D.P j m‖ ≤ (2 * (L + 1) * B ^ 2) ^ T := by
  have hbase : 1 ≤ 2 * ((L : ℝ) + 1) * B ^ 2 := by
    have : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  rw [P, norm_prod]
  calc ∏ r, ‖(D.γ j r * D.ℓ r) ^ m r‖ ≤ ∏ r, (2 * (L + 1) * B ^ 2) ^ m r := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
        rw [norm_pow, norm_mul]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B :=
              mul_le_mul (norm_γ_le D hB hβ hj r) (hℓ r) (norm_nonneg _)
                (mul_nonneg (by positivity) (by linarith))
          _ = 2 * (L + 1) * B ^ 2 := by ring
    _ = (2 * (L + 1) * B ^ 2) ^ ∑ r, m r := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := pow_le_pow_right₀ hbase hm

include hβ hβ₀ hℓ in
lemma norm_W_le : ‖D.W j‖ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hc := norm_c_le D hβ₀ hj
  have hsum : ‖∑ r, D.γ j r * D.ℓ r‖ ≤ N * (2 * (L + 1) * B ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖D.γ j r * D.ℓ r‖ ≤ ∑ _r : Fin N, 2 * (L + 1) * B ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul]
          have := norm_γ_le D hB hβ hj r
          calc ‖D.γ j r‖ * ‖D.ℓ r‖ ≤ (2 * (L + 1) * B) * B := by gcongr; exact hℓ r
            _ = 2 * (L + 1) * B ^ 2 := by ring
      _ = N * (2 * (L + 1) * B ^ 2) := by simp
  calc ‖D.W j‖ ≤ ‖D.c j‖ + ‖∑ r, D.γ j r * D.ℓ r‖ := norm_add_le _ _
    _ ≤ (L + 1) * B + N * (2 * (L + 1) * B ^ 2) := add_le_add hc hsum
    _ ≤ 2 * (N + 1) * (L + 1) * B ^ 2 := by
        have h1 : B ≤ 2 * B ^ 2 := by nlinarith
        have h2 : (L + 1) * B ≤ (L + 1) * (2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        nlinarith

include hβ₀ in
/-- The majorant `Q̄_j(R)` of `|Q_j|` on `|z| ≤ R` is at most `(T+1) (2(L+1)B)^T R^L`. -/
lemma Qbar_le {T m₀ : ℕ} (hm₀ : m₀ ≤ T) {R : ℝ} (hR : 1 ≤ R) :
    ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
      (T + 1) * (2 * (L + 1) * B) ^ T * R ^ L := by
  have hj1 := (mem_box.mp hj).1
  have hc := norm_c_le D hβ₀ hj
  have hLB : 1 ≤ ((L : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith) hB
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) ≤
        (2 * (L + 1) * B) ^ T * R ^ L := by
    intro μ hμ
    rw [Finset.mem_range] at hμ
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L + 1) * B) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
            exact_mod_cast (Nat.descFactorial_le_pow _ _).trans
              (Nat.pow_le_pow_left (hj1.trans (Nat.le_succ L)) _)
        _ ≤ ((L + 1) * B) ^ μ := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hB
    have hX : (1 : ℝ) ≤ 2 * ((L + 1) * B) := by linarith
    calc ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)
        ≤ 2 ^ m₀ * ((L + 1) * B) ^ μ * ((L + 1) * B) ^ (m₀ - μ) * R ^ L := by
          rw [Nat.cast_mul]
          gcongr
          omega
      _ = (2 * ((L + 1) * B)) ^ m₀ * R ^ L := by
          rw [mul_assoc (2 ^ m₀), ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      _ ≤ (2 * ((L + 1) * B)) ^ T * R ^ L := by
          gcongr
      _ = (2 * (L + 1) * B) ^ T * R ^ L := by ring
  calc _ ≤ ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * B) ^ T * R ^ L := Finset.sum_le_sum hterm
    _ = ((m₀ : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by simp
    _ ≤ ((T : ℝ) + 1) * ((2 * (L + 1) * B) ^ T * R ^ L) := by
        gcongr
    _ = _ := by ring

end Bounds

/-- **Size of `f` on Baker's box.** With data bounded by `B ≥ 1`, coefficients by `P > 0`, total
order `m₀ + Σ m ≤ T`, radius `1 ≤ R` and `X ≥ L + 1, T + 1, R`: for `|z| ≤ R`,
`|f_{m₀, m}(z)| ≤ exp((N + 3 + 2T + L) log(4B²X) + log P + 2(N+1)(L+1)B² R)`. -/
theorem norm_f_box_le_exp {B P X R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx N → ℂ) (hP : 0 < P)
    (hp : ∀ j ∈ box N L, ‖p j‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 1 ≤ R) (hLX : (L : ℝ) + 1 ≤ X) (hTX : (T : ℝ) + 1 ≤ X) (hRX : R ≤ X) {z : ℂ}
    (hz : ‖z‖ ≤ R) :
    ‖D.f (box N L) p m₀ m z‖ ≤
      exp ((N + 3 + 2 * T + L) * log (4 * B ^ 2 * X) + log P +
        2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hX1 : 1 ≤ X := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set E := 4 * B ^ 2 * X with hE
  have hE0 : 0 < E := by positivity
  have hLE : (L : ℝ) + 1 ≤ E := by nlinarith
  have hTE : (T : ℝ) + 1 ≤ E := by nlinarith
  have hRE : R ≤ E := by nlinarith
  have h2E : 2 * ((L : ℝ) + 1) * B ≤ E := by nlinarith
  have h2E' : 2 * ((L : ℝ) + 1) * B ^ 2 ≤ E := by nlinarith
  set Wb := 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 with hWb
  set Bd := P * ((T + 1) * (2 * (L + 1) * B) ^ T * R ^ L) * (2 * (L + 1) * B ^ 2) ^ T *
    exp (Wb * R) with hBd
  have hterm : ∀ j ∈ box N L, ‖p j‖ * (∑ μ ∈ Finset.range (m₀ + 1),
      ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * exp (R * ‖D.W j‖) ≤ Bd := by
    intro j hj
    have h1 := hp j hj
    have h2 := Qbar_le D hB hβ₀ hj (T := T) (m₀ := m₀) (by omega) hR
    have h3 := norm_P_le D hB hβ hℓ hj m (T := T) (by omega)
    have h4 := norm_W_le D hB hβ hβ₀ hℓ hj
    have hQ0 : 0 ≤ ∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ) :=
      Finset.sum_nonneg fun μ _ ↦ mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
    have hexp : exp (R * ‖D.W j‖) ≤ exp (Wb * R) := by
      rw [exp_le_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (by linarith)
    rw [hBd]
    gcongr
  calc ‖D.f (box N L) p m₀ m z‖ ≤ _ := D.norm_f_le (box N L) p m₀ m hz
    _ ≤ ∑ _j ∈ box N L, Bd := Finset.sum_le_sum hterm
    _ = ((L : ℝ) + 1) ^ (N + 2) * Bd := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ E ^ (N + 2) * (P * (E * E ^ T * E ^ L) * E ^ T * exp (Wb * R)) := by
        rw [hBd]
        gcongr
    _ = E ^ (N + 3 + 2 * T + L) * P * exp (Wb * R) := by ring
    _ = _ := by
        have hpow : E ^ (N + 3 + 2 * T + L) = exp (((N + 3 + 2 * T + L : ℕ) : ℝ) * log E) := by
          rw [exp_natCast_mul, exp_log hE0]
        rw [exp_add, exp_add, exp_log hP, hpow]
        push_cast
        ring_nf

end Data

end Matveev.Baker
