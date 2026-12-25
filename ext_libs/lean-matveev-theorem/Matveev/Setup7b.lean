module

public import Matveev.Setup20
public import Matveev.Multipowers
public import Matveev.InitialAux
public import Matveev.Induction17
public import Matveev.ZeroTestS
public import Matveev.Cited.MatveevProp52
public import Matveev.Rebase

/-!
# The setup of the irreducible case ([M] §§10–15)

Blueprint M6c7b8. From the hypotheses of `matveev_irreducible_core`, `exists_setup` builds the
data `S : AuxSetup K ι` of §§9–20 and the inputs of the chain of §§17–18:
* `P = (n, χ, D, N, B, Ω)` with `MData.Valid` (`exists_valid`);
* (5.3) `1/A_j ≤ 1.5D ln(eD)` (`matveev_53`) and `NL/A_j ≥ 600` (`NL_ge`, with
  `A_j ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)` from (5.2) for the logarithms other than `j`);
* `𝓛₀ ⊆ 𝒲₀` with `X ≤ |𝓛₀| ≤ X + 1` (`exists_L0`, `Λ = 𝓜ₙ`, `η ≥ 9`);
* `p ≠ 0` with `‖p‖_𝒬 ≤ e^{nε₁G}` (`initial_aux`), hence (17.1) at `(0, 0)`
  (`vanish_zero_base`);
* as in [M] (end of §15), the base point `v₀` is then re-chosen in `𝓛₀` with `p(l₀, v₀) ≠ 0` for
  some `l₀`; the equations do not change (`coeff_rebase_sum`);
* `κ_σ = χ`: the multiplicity of the place of `σ` is `1` iff `σ` is real (`kapSigma_eq_chi`).
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiplicity of the place of `σ` is `χ`. -/
lemma kapSigma_eq_chi (S : AuxSetup K ι) : S.kapSigma = chi S.σ := by
  classical
  unfold kapSigma
  have h1 := NumberField.count_multisetInfinitePlace_eq_mult (NumberField.InfinitePlace.mk S.σ)
  change (((NumberField.multisetInfinitePlace K).count (NumberField.InfinitePlace.mk S.σ).val :
      ℕ) : ℝ) = (chi S.σ : ℝ)
  rw [h1]
  unfold NumberField.InfinitePlace.mult chi
  have hiff : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk S.σ) ↔
      ∀ x, (S.σ x).im = 0 := by
    rw [NumberField.InfinitePlace.isReal_mk_iff]
    constructor
    · intro h x
      exact Complex.conj_eq_iff_im.mp (RingHom.congr_fun h x)
    · intro h
      ext x
      exact Complex.conj_eq_iff_im.mpr (h x)
  by_cases hr : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk S.σ)
  · simp [hr, hiff.mp hr]
  · have : ¬ ∀ x, (S.σ x).im = 0 := fun h ↦ hr (hiff.mpr h)
    simp [hr, this]

end AuxSetup

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **The setup of the irreducible case** (see the module docstring). -/
theorem exists_setup {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → K) (hdisc : DiscBound K α) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hn : 2 ≤ Fintype.card ι)
    (hL : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) ≤
        Fintype.card ι * (B * A j₀)) :
    ∃ S : AuxSetup K ι, S.Hyp A ∧ S.σ = σ ∧ S.α = α ∧ S.ℓ = ℓ ∧ S.b = b ∧ S.j₀ = j₀ ∧
      S.P.n = Fintype.card ι ∧ S.P.κ = chi σ ∧ S.P.D = Module.finrank ℚ K ∧ S.P.B = B ∧
      S.P.Ω = ∏ j, A j ∧ S.p ≠ 0 ∧
      log (wLen (fun u ↦ (S.P.qw u)⁻¹) S.p) ≤ S.P.D * (S.P.n * S.P.e1 * S.P.G) ∧
      (S.L₀.card : ℝ) ≤ S.P.Xc + 1 ∧ S.kapSigma = S.P.κ ∧ S.Van 0 0 ∧
      ∃ u : Fin (S.P.L0 + 1) × {l // l ∈ S.L₀}, u.2.1 = S.v₀ ∧ S.p u ≠ 0 := by
  obtain ⟨P, hP, hPn, hPκ, hPD, hPN, hPB, hPΩ⟩ :=
    exists_valid σ α ℓ hℓ hind A hA j₀ B hB1 hn hL
  have hNne := (matveev_prop51_index σ α ℓ hℓ hind A hA).1
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hα : ∀ j, α j ≠ 0 := fun j h ↦ by
    have := hℓ j; rw [h, map_zero] at this; exact Complex.exp_ne_zero _ this
  -- (5.3)
  have hA53 : ∀ j, 1 / A j ≤ 1.5 * P.D * log (exp 1 * P.D) := by
    intro j
    have h := matveev_53 σ (α j) (ℓ j) (hℓ j) (hind.ne_zero j)
    have hmax : max (logHeight₁ (α j)) ‖ℓ j‖ ≤ A j := max_le (hA j).1 (hA j).2
    have hmpos : 0 < max (logHeight₁ (α j)) ‖ℓ j‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (le_max_right _ _)
    rw [hPD]
    exact (one_div_le_one_div_of_le hmpos hmax).trans h
  -- `A_j ≤ Ωξ₀(n − 1)D ln(e^{n+3}D)`, from (5.2) for the logarithms `≠ j`
  have hAup : ∀ j, A j ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D) := by
    intro j
    set J' := (univ : Finset ι).erase j with hJ'
    have hJ'card : J'.card = Fintype.card ι - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    have h52 := matveev_prop51 σ (ι := J') (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j)
      (hind.comp (fun j : J' ↦ (j : ι)) Subtype.val_injective) (fun j ↦ A j) (fun j ↦ hA j)
    rw [Fintype.card_coe, hJ'card, prod_coe_sort J' A] at h52
    have hprod : ∏ j, A j = A j * ∏ j ∈ J', A j := (mul_prod_erase univ A (mem_univ j)).symm
    have hc : (4 : ℝ) + ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) + 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc] at h52
    rw [hPΩ, hPκ, hPD, hPn, hprod]
    set X := xi0 (Fintype.card ι - 1) (chi σ) * (Module.finrank ℚ K : ℝ) *
      log (exp ((Fintype.card ι : ℝ) + 3) * (Module.finrank ℚ K : ℝ)) with hX
    have h52' : 1 < (∏ j ∈ J', A j) * X := by rw [hX]; linarith
    have key : A j * 1 < A j * ((∏ j ∈ J', A j) * X) := mul_lt_mul_of_pos_left h52' (hA0 j)
    calc A j = A j * 1 := (mul_one _).symm
      _ ≤ A j * ((∏ j ∈ J', A j) * X) := key.le
      _ = _ := by rw [hX]; ring
  have hA600 : ∀ j, 600 * A j ≤ P.N * P.L := fun j ↦ hP.NL_ge (hAup j)
  -- `𝓛₀`
  have hη : 2 / (Fintype.card ι : ℝ) ≤ P.eta := by
    have h9 := etaP_ge P.n P.κ hP.hn hP.hκ
    have hn2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have : 2 / (Fintype.card ι : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn2
    unfold MData.eta; linarith
  have hLpos : 0 < P.L := div_pos hP.mu_pos hP.c1_pos
  obtain ⟨L₀, v₀, hv₀, hL₀, hX1, hX2⟩ := exists_L0 (fracMult σ α ℓ)
    (intLattice_le_fracMult σ α ℓ hℓ) hNne ℓ A hA0 (fun j ↦ (hA j).2) P.κ hP.hκ
    (by rw [hPκ]; exact hreal) hLpos hη (by omega)
  have hXc : P.Xc = ((Fintype.card ι : ℝ) / 2 * P.eta)⁻¹ ^ P.κ *
      ((intLattice ι).relIndex (fracMult σ α ℓ) * P.L ^ Fintype.card ι / ∏ j, A j) := by
    unfold MData.Xc; rw [hPn, hPN, hPΩ]
  have h𝓛 : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ := fun l hl ↦ (hL₀ l hl).2
  have hbox : ∀ l ∈ L₀, ∀ j, |l j| ≤ P.L / (2 * A j) := fun l hl j ↦ (hL₀ l hl).1.1 j
  have hb : ∀ j, |(b j : ℝ)| * A j ≤ P.B * A j₀ := by rw [hPB]; exact hBw
  have ha₀ : 0 ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D) :=
    (hA0 j₀).le.trans (hAup j₀)
  -- `p`
  obtain ⟨p, hp0, hpeq, hpb⟩ := hP.initial_aux hdisc hPD hPn hNne hPN hα hA0
    (fun j ↦ (hA j).1) hA53 hA600 ha₀ hAup le_rfl hb h𝓛 ⟨v₀, hv₀⟩ hbox
    (by rw [hXc]; exact hX1) (by rw [hXc]; exact hX2)
  -- the new base point `v₁` with `p(·, v₁) ≠ 0` ([M] end of §15)
  obtain ⟨u₁, hu₁⟩ : ∃ u, p u ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  set v₁ := u₁.2.1 with hv₁
  have hv₁L : v₁ ∈ L₀ := u₁.2.2
  have h𝓛₁ : ∀ l ∈ L₀, l - v₁ ∈ fracMult σ α ℓ := fun l hl ↦ by
    have := sub_mem (h𝓛 l hl) (h𝓛 v₁ hv₁L)
    rwa [sub_sub_sub_cancel_right] at this
  have hv01 : v₀ - v₁ ∈ fracMult σ α ℓ := by
    have := neg_mem (h𝓛 v₁ hv₁L); rwa [neg_sub] at this
  have hpeq₁ : ∀ x ∈ P.Xset 0 0, ∀ m : ι → ℕ, ∑ j, m j ≤ P.M0 →
      ∑ u, coeff P.H hP.one_le_H P.L0 P.S b j₀ v₁ L₀ h𝓛₁ hNne x m u * p u = 0 :=
    fun x hx m hm ↦ coeff_rebase_sum P.H hP.one_le_H P.L0 P.S b j₀ L₀ h𝓛 h𝓛₁ hv01 hNne x m p
      (hpeq x hx m hm)
  set S : AuxSetup K ι := ⟨P, hP, σ, α, ℓ, hℓ, hNne, b, j₀, hbj₀, v₁, L₀, h𝓛₁, p⟩ with hS
  have hHyp : S.Hyp A :=
    { hD := hPD
      hn := hPn
      hNdef := hPN
      hα := hα
      ha := hA0
      hah := fun j ↦ (hA j).1
      haℓ := fun j ↦ (hA j).2
      ha53 := hA53
      ha600 := hA600
      hbB := hb
      hbox := hbox
      hW0 := fun l hl ↦ (hL₀ l hl).1.2
      hv₀ := hv₁L }
  -- `ln ‖p‖ ≤ D nε₁G`
  have hLp : log (wLen (fun u ↦ (P.qw u)⁻¹) p) ≤ P.D * (P.n * P.e1 * P.G) := by
    have hD0 : 0 < P.D := by linarith [hP.hD]
    have hR0 : 0 ≤ P.D * (P.n * P.e1 * P.G) := by
      have := hP.e1_pos; have := hP.G_pos; have := hP.n_ge; positivity
    rcases (wLen_nonneg (fun u ↦ (P.qw u)⁻¹) p).eq_or_lt with h | h
    · rw [← h, log_zero]; exact hR0
    · have h1 := log_le_log (rpow_pos_of_pos h _) hpb
      rw [log_rpow h, log_exp] at h1
      have : log (wLen (fun u ↦ (P.qw u)⁻¹) p) = P.D * (1 / P.D *
          log (wLen (fun u ↦ (P.qw u)⁻¹) p)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h1 hD0.le
  refine ⟨S, hHyp, rfl, rfl, rfl, rfl, rfl, hPn, hPκ, hPD, hPB, hPΩ, hp0, hLp,
    by rw [hXc]; exact hX2, ?_, AuxSetup.vanish_zero_base S hpeq₁, u₁, rfl, hu₁⟩
  rw [AuxSetup.kapSigma_eq_chi S, hPκ]

end Matveev
