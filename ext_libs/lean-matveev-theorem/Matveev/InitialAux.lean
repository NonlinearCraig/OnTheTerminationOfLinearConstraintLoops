module

public import Matveev.Lemma151

/-!
# The initial auxiliary function ([M] §15)

Blueprint M6c3, final step. Lemma 15.1 (`Valid.lemma151`) gives the bound (15.5) on the
coefficients (9.8) for `s = 0`, and Lemma 15.2 (`Valid.lemma152`) turns it into a nonzero
solution of (9.9). Together (`Valid.initial_aux`): there are `p(l₀, l) ∈ K`, not all zero, with

`Σ_{l₀ ≤ L₀, l ∈ 𝓛₀} a(x, m)(l₀, l) p(l₀, l) = 0` for all `x ∈ 𝒳₀` and `‖m‖ ≤ M₀`,

and `‖p‖_𝒬 ≤ e^{nε₁G}`. The multi-indices are `MsetI ι M = {m : ι → ℕ : Σ m ≤ M}`, counted by
transport to `Mset (card ι) M` (`card_MsetI_le`).
-/

@[expose] public section

open Real Finset Height

namespace Matveev

/-- The multi-indices `m : ι → ℕ` with `Σ_j m_j ≤ M`. -/
def MsetI (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (M + 1)).filter fun m ↦ ∑ j, m j ≤ M

lemma mem_MsetI {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} {m : ι → ℕ} :
    m ∈ MsetI ι M ↔ ∑ j, m j ≤ M := by
  simp only [MsetI, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (mem_univ j)).trans h)

/-- `|{m : ι → ℕ : Σ m ≤ M}| ≤ (M + n)ⁿ/n!`, `n = |ι|`. -/
lemma card_MsetI_le (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :
    ((MsetI ι M).card : ℝ) ≤ ((M : ℝ) + Fintype.card ι) ^ Fintype.card ι /
      (Fintype.card ι).factorial := by
  set e := Fintype.equivFin ι
  have h : (MsetI ι M).card ≤ (Mset (Fintype.card ι) M).card := by
    refine card_le_card_of_injOn (fun m ↦ m ∘ e.symm) (fun m hm ↦ ?_) (fun m _ m' _ h ↦ ?_)
    · rw [mem_coe, mem_Mset]
      have := mem_MsetI.mp (mem_coe.mp hm)
      rwa [show ∑ j, (m ∘ e.symm) j = ∑ j, m j from Equiv.sum_comp e.symm m]
    · funext j
      have := congrFun h (e j)
      simpa using this
  exact (by exact_mod_cast h : ((MsetI ι M).card : ℝ) ≤ (Mset (Fintype.card ι) M).card).trans
    (card_Mset_le _ _)

namespace MData

variable {P : MData}

/-- **The initial auxiliary function** ([M] §15, Lemmas 15.1–15.2, `s = 0`): a nonzero solution
`p` of the system (9.9) with `‖p‖_𝒬 ≤ e^{nε₁G}`. -/
theorem Valid.initial_aux (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {σ : K →+* ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → K} {ℓ : ι → ℂ}
    (hdisc : DiscBound K α)
    (hD : P.D = Module.finrank ℚ K) (hn : P.n = Fintype.card ι)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0)
    (hNdef : P.N = (intLattice ι).relIndex (fracMult σ α ℓ)) (hα : ∀ j, α j ≠ 0)
    {A : ι → ℝ} (hA : ∀ j, 0 < A j) (hAh : ∀ j, logHeight₁ (α j) ≤ A j)
    (hA53 : ∀ j, 1 / A j ≤ 1.5 * P.D * log (exp 1 * P.D)) (hA600 : ∀ j, 600 * A j ≤ P.N * P.L)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hAa : ∀ j, A j ≤ a₀)
    (ha₀B : a₀ ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D))
    {b : ι → ℤ} {j₀ : ι} (hb : ∀ j, |(b j : ℝ)| * A j ≤ P.B * A j₀)
    {v₀ : ι → ℝ} {𝓛 : Finset (ι → ℝ)} (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (hne : 𝓛.Nonempty) (hbox : ∀ l ∈ 𝓛, ∀ j, |l j| ≤ P.L / (2 * A j))
    (hcard : P.Xc ≤ 𝓛.card) (hcard' : (𝓛.card : ℝ) ≤ P.Xc + 1) :
    ∃ p : Fin (P.L0 + 1) × {l // l ∈ 𝓛} → K, p ≠ 0 ∧
      (∀ x ∈ P.Xset 0 0, ∀ m : ι → ℕ, ∑ j, m j ≤ P.M0 →
        ∑ u, coeff P.H hP.one_le_H P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u = 0) ∧
      wLen (fun u ↦ (P.qw u)⁻¹) p ^ (1 / P.D) ≤ exp (P.n * P.e1 * P.G) := by
  classical
  set Mi := {m // m ∈ MsetI ι P.M0}
  have hMi : (Fintype.card Mi : ℝ) ≤ ((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial := by
    rw [Fintype.card_coe]
    refine (card_MsetI_le ι P.M0).trans ?_
    rw [← hn]
    gcongr
    exact hP.M0_add_n_le
  have hT : P.Xc ≤ Fintype.card {l // l ∈ 𝓛} := by rw [Fintype.card_coe]; exact hcard
  have hT' : (Fintype.card {l // l ∈ 𝓛} : ℝ) ≤ P.Xc + 1 := by rw [Fintype.card_coe]; exact hcard'
  set a : {x // x ∈ P.Xset 0 0} × Mi → Fin (P.L0 + 1) × {l // l ∈ 𝓛} → K :=
    fun e ↦ coeff P.H hP.one_le_H P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN e.1 e.2.1 with ha
  have hbound : ∀ e, wLen (P.qw) (a e) ^ (1 / P.D) ≤
      0.02 * exp (P.L * P.n * |((e.1 : ℤ) : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G) :=
    fun e ↦ hP.lemma151 hD hn hN hNdef hα hA hAh hA53 hA600 hb h𝓛 hne hbox hcard' e.1 e.1.2
      e.2.1 (mem_MsetI.mp e.2.2)
  obtain ⟨p, hp0, hpeq, hpb⟩ := hP.lemma152 α hdisc hD ha₀ (fun j ↦ (hAh j).trans (hAa j)) ha₀B
    hT hT' hMi a hbound
  refine ⟨p, hp0, fun x hx m hm ↦ ?_, hpb⟩
  exact hpeq (⟨x, hx⟩, ⟨m, mem_MsetI.mpr hm⟩)

end MData

end Matveev
