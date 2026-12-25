module

public import Matveev.Baker.Lemma7Main
public import Matveev.Baker.Relation
public import Matveev.Baker.Params
public import Matveev.Sized

/-!
# Baker's Chapter 3: the main step

Blueprint C11c. Fix `α_r, αₙ ∈ K` with logarithms `ℓ_r, ℓₙ` (`e^{ℓ} = σ α`), all `ℓ_r ≠ 0`.
There are constants `C₁ ≥ 0` and `L₀` (depending only on this data) such that for every
`B ≥ 2` and all `β₀, β_r ∈ K` sized by `(δ, B)` (`Sized`, a common denominator `δ ≤ B` and
houses `≤ B`), if the normalized form

`Λ' = σβ₀ + Σ_r σβ_r ℓ_r − ℓₙ`

satisfies `|Λ'| ≤ B^{−C₁}`, then the logarithms satisfy an integer relation
`Σ_r b_r ℓ_r + bₙ ℓₙ = 0` with `|b| ≤ L₀`, not all `0` (`main_step`).

Proof: the data constants (`B_ℓ`, `B_d`, `H_α`, the size `(δ_α, G_α)` of the `α`'s, `g = 2D + 1`)
fix `a` (`exists_a`) and the parameters of `params_ok`; then `h = ⌈aM log 2 + log E + log B⌉`
(so `log B_c, log B, H_β ≤ g h`, with `B_c = B E`, `H_β = 2D log B`) and
`δ' = exp(−h K*)`, where `K*` bounds the constants of `Hδ` and `Hδ9`. Since `h ≤ c log B`,
`|Λ'| ≤ B^{−C₁} ≤ δ'` for a suitable `C₁`. Then `lemma7` and `exists_int_relation`.
-/

@[expose] public section

open Real Finset Height NumberField

namespace Matveev.Baker

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
-- one long assembly of explicit facts
/-- **The main step of Theorem 3.1** (blueprint C11c). -/
theorem main_step {N : ℕ} (σ : K →+* ℂ) {α : Fin N → K} {αn : K} {ℓ : Fin N → ℂ} {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (α r)) (hℓn : Complex.exp ℓn = σ αn)
    (hℓ0 : ∀ r, ℓ r ≠ 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ L₀ : ℕ, ∀ B : ℝ, 2 ≤ B → ∀ (δ : ℕ) (β₀ : K) (β : Fin N → K),
      Sized δ B β₀ → (∀ r, Sized δ B (β r)) →
      ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ B ^ (-C₁) →
      ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L₀) ∧
        |bn| ≤ L₀ ∧ ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  classical
  set D := Module.finrank ℚ K with hD
  -- the data constants
  set E : ℝ := 1 + ∑ r, ‖ℓ r‖ with hE
  set Bℓ : ℝ := ‖ℓn‖ + 1 + ∑ r, ‖ℓ r‖ with hBℓ
  set Bd : ℝ := ∑ r, |log ‖ℓ r‖| with hBd
  set Hα : ℝ := logHeight₁ αn + ∑ r, logHeight₁ (α r) with hHα
  set g : ℝ := 2 * D + 1 with hg
  have hsum0 : 0 ≤ ∑ r, ‖ℓ r‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE1 : 1 ≤ E := le_add_of_nonneg_right hsum0
  have hℓE : ∀ r, ‖ℓ r‖ ≤ E := fun r ↦ by
    have := single_le_sum (f := fun r ↦ ‖ℓ r‖) (fun _ _ ↦ norm_nonneg _) (mem_univ r)
    linarith only [this, hE]
  have hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ := fun r ↦ by
    linarith only [hℓE r, norm_nonneg ℓn, hE, hBℓ]
  have hℓnB : ‖ℓn‖ ≤ Bℓ := by linarith only [hBℓ, hsum0]
  have hBd0 : 0 ≤ Bd := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd := fun r ↦
    single_le_sum (f := fun r ↦ |log ‖ℓ r‖|) (fun _ _ ↦ abs_nonneg _) (mem_univ r)
  have hg1 : 1 ≤ g := by rw [hg]; have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith only [this]
  -- the size of the `α`'s
  obtain ⟨δa, Ga, hδa, hδGa, hsz⟩ :=
    exists_sized_finset Finset.univ (Fin.cons αn α : Fin (N + 1) → K)
  have sα : ∀ r, Sized δa Ga (α r) := fun r ↦ by
    have := hsz r.succ (mem_univ _); rwa [Fin.cons_succ] at this
  have sαn : Sized δa Ga αn := by
    have := hsz 0 (mem_univ _); rwa [Fin.cons_zero] at this
  have hGa : 1 ≤ Ga := sαn.one_le
  set CK := siegelConst K with hCK
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa
  -- the parameters
  set m := 4 * D + 5 with hm
  set M := mexp N m with hM
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := exists_a (M * (2 * N + 3) + 2)
    (2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα)) (2 * (7 + (N + 1) * Bℓ))
    (C9 N D M g cP Ga)
  set Jmax := a * (m - 1) with hJ
  set L := 2 ^ (a * (M - 2 * m)) with hL
  set Yc := (L + 1) ^ (N + 1) * (L + 2) with hYc
  obtain ⟨ha, hm2, hJ1, hJle, HN1, hYcb, HN9, hsmall⟩ := params_ok (N := N) (D := D) (a := a)
    (m := m) (Jmax := Jmax) (Yc := Yc) (CK := CK) (Ga := Ga) (g := g) (Bℓ := Bℓ) (Bd := Bd)
    (Hα := Hα) hGa (by linarith only [hg1]) hcP rfl rfl rfl ha1 ha2 ha3 ha4
  -- the constants of `Hδ` and `Hδ9`
  obtain ⟨X1, hX1⟩ : ∃ x : ℝ, x = 2 ^ (a * Jmax) * 2 ^ (a * M) * Cδ6 N m a CK Ga g Bℓ :=
    ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ x : ℝ, x =
      Z9 N ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) (a * M : ℕ) (L : ℕ) Yc
          (2 ^ (a * M) : ℕ) g cP Ga +
        CE9 N (L : ℕ) (2 ^ (a * M - Jmax) : ℕ) ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * M) : ℕ)
          g cP Bℓ +
        CF9 N (L : ℕ) Yc (2 ^ (a * M) : ℕ) g cP Bℓ + 4 := ⟨_, rfl⟩
  set Kst : ℝ := |X1| + |X2| with hKst
  have hK0 : 0 ≤ Kst := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hX1K : X1 ≤ Kst := by linarith only [le_abs_self X1, abs_nonneg X2, hKst]
  have hX2K : X2 ≤ Kst := by linarith only [le_abs_self X2, abs_nonneg X1, hKst]
  set c0 : ℝ := ((a * M : ℕ) : ℝ) * log 2 + log E with hc0
  have hl2 : (1 : ℝ) / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith only [this]
  have hlogE : 0 ≤ log E := log_nonneg hE1
  have haM : (0 : ℝ) ≤ ((a * M : ℕ) : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith only [hl2])
  have hc00 : 0 ≤ c0 := by rw [hc0]; linarith only [haM, hlogE]
  refine ⟨Kst * (2 * (c0 + 1) + 1), mul_nonneg hK0 (by linarith only [hc00]), L, ?_⟩
  intro B hB δ β₀ β sβ₀ sβ hΛ
  have hB1 : 1 ≤ B := by linarith only [hB]
  have hB0 : 0 < B := by linarith only [hB]
  have hlogB : 1 / 2 ≤ log B := hl2.trans (log_le_log (by norm_num) hB)
  have hΛ1 : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ 1 :=
    hΛ.trans (Real.rpow_le_one_of_one_le_of_nonpos hB1
      (neg_nonpos.mpr (mul_nonneg hK0 (by linarith only [hc00]))))
  -- the parameter `h`
  set h : ℕ := ⌈c0 + log B⌉₊ with hhdef
  have hh_ge : c0 + log B ≤ h := Nat.le_ceil _
  have hh_lt : (h : ℝ) < c0 + log B + 1 := Nat.ceil_lt_add_one (by linarith only [hc00, hlogB])
  have hh1 : 1 ≤ h := Nat.ceil_pos.mpr (by linarith only [hc00, hlogB])
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  -- the approximation `δ'`
  set δ' : ℝ := exp (-((h : ℝ) * Kst)) with hδ'
  have hδ0 : 0 < δ' := exp_pos _
  have hΛδ : ‖(σ β₀ + ∑ r, σ (β r) * ℓ r) - ℓn‖ ≤ δ' := by
    refine hΛ.trans ?_
    rw [Real.rpow_def_of_pos hB0, hδ']
    refine exp_le_exp.mpr ?_
    have h1 : (h : ℝ) * Kst ≤ (c0 + log B + 1) * Kst :=
      mul_le_mul_of_nonneg_right hh_lt.le hK0
    have h2 : Kst * ((c0 + 1) * 1) ≤ Kst * ((c0 + 1) * (2 * log B)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hlogB]) (by linarith only [hc00])) hK0
    have h3 : (c0 + log B + 1) * Kst ≤ Kst * (2 * (c0 + 1) + 1) * log B := by
      linear_combination h2
    linarith only [h1, h3]
  have hlogδ : log δ' = -((h : ℝ) * Kst) := by rw [hδ', log_exp]
  -- the hypotheses of `lemma7`
  have hBc : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le hB1 hE1
  have hβc : ∀ r, ‖σ (β r)‖ ≤ B * E := fun r ↦
    ((sβ r).norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hβ₀c : ‖σ β₀‖ ≤ B * E := (sβ₀.norm_le σ).trans (le_mul_of_one_le_right hB0.le hE1)
  have hℓc : ∀ r, ‖ℓ r‖ ≤ B * E := fun r ↦
    (hℓE r).trans (le_mul_of_one_le_left (by linarith only [hE1]) hB1)
  have hlt : ‖σ β₀ + ∑ r, σ (β r) * ℓ r‖ ≤ Bℓ := by
    have := norm_sub_norm_le (σ β₀ + ∑ r, σ (β r) * ℓ r) ℓn
    linarith only [this, hΛ1, hBℓ, hsum0]
  have hkh : ((a * M : ℕ) : ℝ) * log 2 ≤ h := by
    linarith only [hh_ge, hc0, hlogE, hlogB]
  have hBcg : log (B * E) ≤ g * h := by
    rw [log_mul hB0.ne' (ne_of_gt (by linarith only [hE1]))]
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc0, haM]
  have hGbg : log B ≤ g * h := by
    have : (h : ℝ) ≤ g * h := le_mul_of_one_le_left hh0 hg1
    linarith only [this, hh_ge, hc00]
  have hHβg : 2 * (D : ℝ) * log B ≤ g * h := by
    have e : g * h = 2 * (D : ℝ) * h + h := by rw [hg]; ring
    have : 2 * (D : ℝ) * log B ≤ 2 * (D : ℝ) * h :=
      mul_le_mul_of_nonneg_left (by linarith only [hh_ge, hc00]) (by positivity)
    linarith only [e, this, hh0]
  have Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
    have e : (h : ℝ) * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ
        = h * X1 := by rw [hX1]; ring
    rw [e, hlogδ]
    have := mul_le_mul_of_nonneg_left hX1K hh0
    linarith only [this]
  have Hδ9 : log δ' + h * X2 ≤ 0 := by
    rw [hlogδ]
    have := mul_le_mul_of_nonneg_left hX2K hh0
    linarith only [this]
  rw [hX2] at Hδ9
  -- Lemma 7
  let A : AlgData K N := ⟨α, αn, β, β₀⟩
  obtain ⟨p, P, hp0, -, -, -, -, hvan⟩ := AlgData.lemma7 (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn)
    (Bc := B * E) (Bℓ := Bℓ) (Bd := Bd) (Hα := Hα) (Hβ := 2 * D * log B) (g := g) (δ' := δ')
    (δa := δa) (δb := δ) (Ga := Ga) (Gb := B) (a := a) (m := m) (h := h) (Jmax := Jmax)
    (Yc := Yc) hℓ hℓn hBc hβc hβ₀c hℓc hℓB hℓnB hlt hBd0 hℓ0 hlog le_rfl
    sβ₀.logHeight₁_le (fun r ↦ (sβ r).logHeight₁_le) hΛδ hδ0 hδa sβ₀.1 hGa hδGa hB1 sβ₀.2.1
    (fun r ↦ (sα r).2.2.1) sαn.2.2.1 (fun r ↦ (sβ r).2.2.1) sβ₀.2.2.1
    (fun r ↦ (sα r).2.2.2) sαn.2.2.2 (fun r ↦ (sβ r).2.2.2) sβ₀.2.2.2
    ha hm2 hh1 hJ1 hJle hkh hg1 hBcg hGbg hHβg HN1 Hδ hYcb HN9 Hδ9
  -- the integer relation
  have hr := lrange_ok (N := N) (L := L) hh1
  exact exists_int_relation (La := h - 1) (by omega) (Nat.two_pow_pos _) p hp0 hℓB hℓnB hsmall
    fun l hl ↦ hvan l (Nat.lt_of_lt_of_le hl hr).le

end Matveev.Baker
