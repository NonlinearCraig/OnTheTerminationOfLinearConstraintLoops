module

public import Matveev.Baker.ValuesBakerPlaces
public import Matveev.Baker.IntegralTerms
public import Matveev.Baker.Lemma2

/-!
# Baker's Chapter 3 auxiliary function via Siegel's lemma

Blueprint C5c (Baker, *Transcendental Number Theory*, Ch. 3, Lemma 4, the construction). We find
integers `p(i)`, `i ∈ [0, L₋₁] × [0, L]^{N+2}`, not all zero, with all the proxies vanishing:
`ξ_{m₀, m}(l) = 0` for `1 ≤ l ≤ R` and `m₀ + Σ m ≤ T` (`exists_p_proxies_vanish`).

Row `(l, m₀, m)` is multiplied by `δ^{m₀ + Σ m + (N+1) l L} · V_l^{m₀}`, where
`V_l = V(l; L₋₁ + h)` (`binomCommonMultiple`) clears the binomial denominators. Each
coefficient then factors as `Qd3 · Γd · Ad` (`scale3_mul_τG`). Here `Γd` and `Ad` are Chapter 2's
(`IntegralTerms.lean`), and `Qd3 = Σ_μ n_μ λₙ^{m₀−μ} δ^μ (δβ₀)^{m₀−μ}` has natural `n_μ`. This
gives integrality and the house bound
`(m₀+1) QB G^{m₀} · (2(L+1)G)^{Σ m} · G^{(N+1) l L}`, made uniform over the rows (`houseBound3`).
Siegel's lemma (`exists_ne_zero_int_vec_sum_eq_zero`) then applies as in Chapter 2's Lemma 2.
-/

@[expose] public section

open NumberField Real Polynomial Finset

namespace Matveev.Baker

/-- The common multiple `V_l = V(l; L₋₁ + h)` of all `l + λ₋₁ + j + 1` (`λ₋₁ ≤ L₋₁`, `j < h`). -/
def V3 (l La h : ℕ) : ℕ := binomCommonMultiple l (La + h)

lemma dvd_V3 {l La h a j : ℕ} (ha : a ≤ La) (hj : j < h) : l + a + j + 1 ∣ V3 l La h := by
  have := add_dvd_binomCommonMultiple l (La + h) (a + j + 1) (by omega) (by omega)
  simpa [V3, add_assoc] using this

lemma V3_pos (l La h : ℕ) : 0 < V3 l La h := binomCommonMultiple_pos _ _

lemma V3_mono {l l' La h : ℕ} (hl : l ≤ l') : V3 l La h ≤ V3 l' La h :=
  Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))

/-- `n_μ λₙ^{m₀−μ} ≤ QB`. -/
lemma bakerCoeff_mul_le_bakerQB {N La L h l m₀ V μ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hμ : μ ≤ m₀) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) ≤ bakerQB La L h l m₀ V := by
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hlam0, -, hlamn⟩ := mem_box.mp hi2
  have h1 : bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ ≤
      m₀.factorial * V ^ m₀ * 2 ^ ((l + i.1 + h + 1) * (i.2.1 + 1)) := by
    exact_mod_cast bakerCoeff_le h i.1 (i.2.1 + 1) m₀ l V μ hμ hV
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

/-- `QB` is monotone in `l` and `m₀` (with `V = V_l`). -/
lemma bakerQB_le_bakerQB {La L h l m₀ R T : ℕ} (hl : l ≤ R) (hm₀ : m₀ ≤ T) :
    bakerQB La L h l m₀ (V3 l La h) ≤ bakerQB La L h R T (V3 R La h) := by
  have hV := V3_mono (La := La) (h := h) hl
  have hV1 := V3_pos R La h
  unfold bakerQB
  gcongr

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

/-- The cleared polynomial part `Qd3 = Σ_μ n_μ λₙ^{m₀−μ} δ^μ (δβ₀)^{m₀−μ}`. -/
noncomputable def Qd3 (δ V h l m₀ : ℕ) (i : Idx3 N) : K :=
  ∑ μ ∈ range (m₀ + 1),
    ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

section CharZero

variable [CharZero K]

lemma pow_mul_QP3 (δ V h l m₀ : ℕ) (i : Idx3 N) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    (δ : K) ^ m₀ * ((V : K) ^ m₀ * (QP ((lam3 i).2 * A.β₀) (F3 K h i) m₀).eval (l : K)) =
      A.Qd3 δ V h l m₀ i := by
  rw [F3, pow_mul_eval_QP_bakerF _ h i.1 (i.2.1 + 1) m₀ l V hV, mul_sum, Qd3]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

/-- **The rescaled Chapter 3 term.** -/
theorem scale3_mul_τG (δa δb V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    ((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l =
      A.Qd3 δb V h l m₀ i * A.Γd δb m (0, lam3 i) * A.Ad δa L l (0, lam3 i) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  rw [← A.pow_mul_QP3 δb V h l m₀ i hV, ← A.pow_mul_prod_γ δb m (0, lam3 i),
    ← A.pow_mul_prod_α (δ := δa) l hj, τG]
  push_cast
  rw [pow_add]
  ring

section Integral

variable {δa δb : ℕ} (hα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r))
  (hαn : IsIntegral ℤ ((δa : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
include hα hαn hβ hβ₀

theorem isIntegral_scale3_mul_τG (V h : ℕ) {La L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    IsIntegral ℤ (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
      A.τG (F3 K h) lam3 i m₀ m l) := by
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

end CharZero

section House

variable [NumberField K] {δa δb : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga)
  (hα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (hαn : house ((δa : K) * A.αn) ≤ Ga)
  (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
  (hβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (hβ₀ : house ((δb : K) * A.β₀) ≤ Gb)

include hGb hδGb hβ₀ in
lemma house_Qd3_le {La L V h l m₀ : ℕ} {i : Idx3 N} (hi : i ∈ box3 N La L)
    (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (A.Qd3 δb V h l m₀ i) ≤ (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) := by
  have hGb0 : 0 ≤ Gb := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ range (m₀ + 1),
      house (((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) * δb ^ μ : ℕ) : K) *
        ((δb : K) * A.β₀) ^ (m₀ - μ)) ≤ bakerQB La L h l m₀ V * Gb ^ m₀ := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hN := bakerCoeff_mul_le_bakerQB hi hμ' hV
    have hN' : ((bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ * (lam3 i).2 ^ (m₀ - μ) : ℕ) : ℝ) ≤
        bakerQB La L h l m₀ V := by exact_mod_cast hN
    have hh := house_nonneg ((δb : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    rw [house_natCast_mul, house_pow]
    push_cast at hN' ⊢
    have e : Gb ^ μ * Gb ^ (m₀ - μ) = Gb ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (bakerCoeff h i.1 (i.2.1 + 1) m₀ l V μ : ℝ) * ((lam3 i).2 : ℝ) ^ (m₀ - μ) *
          (δb : ℝ) ^ μ * house ((δb : K) * A.β₀) ^ (m₀ - μ)
        ≤ (bakerQB La L h l m₀ V : ℝ) * Gb ^ μ * Gb ^ (m₀ - μ) := by gcongr
      _ = bakerQB La L h l m₀ V * Gb ^ m₀ := by rw [mul_assoc, e]
  calc ∑ μ ∈ range (m₀ + 1), _ ≤ ∑ _μ ∈ range (m₀ + 1), bakerQB La L h l m₀ V * Gb ^ m₀ :=
        sum_le_sum hterm
    _ = _ := by simp

include hGa hδGa hα hαn hGb hδGb hβ hβ₀ in
/-- House of a rescaled Chapter 3 coefficient. -/
theorem house_scale3_mul_τG_le {La L V h l m₀ : ℕ} (m : Fin N → ℕ) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hV : ∀ j < h, l + i.1 + j + 1 ∣ V) :
    house (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) ≤
      (m₀ + 1) * (bakerQB La L h l m₀ V * Gb ^ m₀) * (2 * (L + 1) * Gb) ^ (∑ r, m r) *
        Ga ^ ((N + 1) * (l * L)) := by
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hGa0 : 0 ≤ Ga := by linarith
  have hGb0 : 0 ≤ Gb := by linarith
  rw [A.scale3_mul_τG δa δb V h l m₀ m hi hV]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hGa hδGa hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd3_le hGb hδGb hβ₀ hi hV) (A.house_Γd_le hGb hδGb hβ hj m)
    (house_nonneg _) (by positivity)

end House

end AlgData

/-- A uniform house bound for the Chapter 3 system with rows `l ≤ R`, `m₀ + Σ m ≤ T`. -/
noncomputable def houseBound3 (N : ℕ) (Ga Gb : ℝ) (La L h R T : ℕ) : ℝ :=
  (T + 1) * (bakerQB La L h R T (V3 R La h) * Gb ^ T) * (2 * (L + 1) * Gb) ^ T *
    Ga ^ ((N + 1) * (R * L))

lemma one_le_houseBound3 {N : ℕ} {Ga Gb : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb) (La L h R T : ℕ) :
    1 ≤ houseBound3 N Ga Gb La L h R T := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
  have hT : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have hQB : (1 : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  unfold houseBound3
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hT (one_le_mul_of_one_le_of_one_le hQB (one_le_pow₀ hGb)))
      (one_le_pow₀ h2)) (one_le_pow₀ hGa)

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N}

/-- **Baker's Chapter 3 Lemma 4, the construction, explicit form.** If
`2 D R (T+1)^{N+1} ≤ (L₋₁+1)(L+1)^{N+2}`, there are integers `p(i)`, not all zero on the box, with
`|p(i)| ≤ (L₋₁+1)(L+1)^{N+2} max(1, C_K · houseBound3)`, such that all the proxies vanish:
`ξ_{m₀, m}(l) = 0` for `1 ≤ l ≤ R`, `m₀ + Σ m ≤ T`. -/
theorem exists_p_proxies_vanish {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    (La L h R T : ℕ)
    (hcount : 2 * (R * (T + 1) ^ (N + 1) * Module.finrank ℚ K) ≤ (La + 1) * (L + 1) ^ (N + 2)) :
    ∃ p : Idx3 N → ℤ, (∃ i ∈ box3 N La L, p i ≠ 0) ∧
      (∀ i, (|p i| : ℝ) ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ∧
      ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
  classical
  have hVi : ∀ (l : ℕ) (i : Idx3 N), i ∈ box3 N La L → ∀ j < h, l + i.1 + j + 1 ∣ V3 l La h :=
    fun l i hi j hj ↦ dvd_V3 (mem_box3.mp hi).1 hj
  -- the linear system
  let a : rows N R T → box3 N La L → 𝓞 K := fun row i ↦
    ⟨((δb ^ (row.1.2.1 + ∑ r, row.1.2.2 r) * δa ^ ((N + 1) * (row.1.1 * L)) *
        V3 row.1.1 La h ^ row.1.2.1 : ℕ) : K) * A.τG (F3 K h) lam3 i.1 row.1.2.1 row.1.2.2 row.1.1,
      A.isIntegral_scale3_mul_τG iα iαn iβ iβ₀ _ h _ _ _ i.2 (hVi _ _ i.2)⟩
  have hA : ∀ row i, house (a row i : K) ≤ houseBound3 N Ga Gb La L h R T := by
    rintro ⟨⟨l, m₀, m⟩, hrow⟩ ⟨i, hi⟩
    obtain ⟨hl, hm⟩ := Finset.mem_product.mp hrow
    rw [Finset.mem_Icc] at hl
    have hm' := mem_orders.mp hm
    simp only at hm'
    have hGb0 : 0 ≤ Gb := by linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h2 : 1 ≤ 2 * ((L : ℝ) + 1) * Gb := by nlinarith
    refine (A.house_scale3_mul_τG_le hGa hδGa gα gαn hGb hδGb gβ gβ₀ m hi (hVi l i hi)).trans ?_
    unfold houseBound3
    have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ T + 1)
    have e2 : (bakerQB La L h l m₀ (V3 l La h) : ℝ) ≤ bakerQB La L h R T (V3 R La h) := by
      exact_mod_cast bakerQB_le_bakerQB hl.2 (by omega)
    have e3 : Gb ^ m₀ ≤ Gb ^ T := pow_le_pow_right₀ hGb (by omega)
    have e4 : (2 * ((L : ℝ) + 1) * Gb) ^ (∑ r, m r) ≤ (2 * ((L : ℝ) + 1) * Gb) ^ T :=
      pow_le_pow_right₀ h2 (by omega)
    have e5 : Ga ^ ((N + 1) * (l * L)) ≤ Ga ^ ((N + 1) * (R * L)) :=
      pow_le_pow_right₀ hGa (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl.2))
    gcongr
  -- counting
  set D := Module.finrank ℚ K
  have hcardα : Fintype.card (rows N R T) ≤ R * (T + 1) ^ (N + 1) := by
    rw [Fintype.card_coe]; exact card_rows_le N R T
  have hcardβ : Fintype.card (box3 N La L) = (La + 1) * (L + 1) ^ (N + 2) := by
    rw [Fintype.card_coe, card_box3]
  have hMD : 2 * (Fintype.card (rows N R T) * D) ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right D hcardα)).trans hcount
  have hNu : 1 ≤ Fintype.card (box3 N La L) := by
    rw [hcardβ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : Fintype.card (rows N R T) * D < Fintype.card (box3 N La L) := by
    generalize Fintype.card (rows N R T) * D = MD at hMD
    omega
  obtain ⟨x, hx0, hxsol, hxbd⟩ := exists_ne_zero_int_vec_sum_eq_zero K a hA hlt
  let p : Idx3 N → ℤ := fun i ↦ if hi : i ∈ box3 N La L then x ⟨i, hi⟩ else 0
  have hpx : ∀ i : box3 N La L, p i = x i := fun i ↦ by simp [p, i.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact hx0 (funext fun i ↦ by rw [← hpx i]; exact hcon i i.2)
  · intro i
    have hbase : 1 ≤ (Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hNu) (le_max_left _ _)
    have hexp : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
        ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ)) ≤ 1 := by
      have h1 : ((2 * (Fintype.card (rows N R T) * D) : ℕ) : ℝ) ≤
          Fintype.card (box3 N La L) := by exact_mod_cast hMD
      have h2 : ((Fintype.card (rows N R T) * D : ℕ) : ℝ) < Fintype.card (box3 N La L) := by
        exact_mod_cast hlt
      rw [div_le_one (by linarith)]
      push_cast at h1 ⊢
      linarith
    have hbd : ((Fintype.card (box3 N La L) : ℝ) *
        max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T)) ^
        (((Fintype.card (rows N R T) * D : ℕ) : ℝ) /
          ((Fintype.card (box3 N La L) : ℝ) - (Fintype.card (rows N R T) * D : ℕ))) ≤
        (Fintype.card (box3 N La L) : ℝ) *
          max 1 (siegelConst K * houseBound3 N Ga Gb La L h R T) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hbase hexp
    rw [hcardβ] at hbd
    push_cast at hbd
    by_cases hi : i ∈ box3 N La L
    · rw [hpx ⟨i, hi⟩]
      exact (hxbd ⟨i, hi⟩).trans (by rw [hcardβ] at *; push_cast at *; exact hbd)
    · simp only [p, hi, dite_false, Int.cast_zero, abs_zero]
      exact zero_le_one.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg La : (0 : ℝ) ≤ La)])
          (one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))) (le_max_left _ _))
  · intro l m₀ m hl1 hlR hm
    have hrow : (l, m₀, m) ∈ rows N R T :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlR⟩, mem_orders.mpr hm⟩
    have hsol := hxsol ⟨(l, m₀, m), hrow⟩
    have hscale :
        (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) ≠ 0 := by
      have : δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ hδb.ne') (pow_ne_zero _ hδa.ne'))
          (pow_ne_zero _ (V3_pos l La h).ne')
      exact_mod_cast this
    have : (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ)) : K) *
        A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0 := by
      rw [← hsol, ξG, mul_sum, ← sum_coe_sort (box3 N La L)]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [a, hpx i]
      change _ = (((δb ^ (m₀ + ∑ r, m r) * δa ^ ((N + 1) * (l * L)) * V3 l La h ^ m₀ : ℕ) : K) *
        A.τG (F3 K h) lam3 i m₀ m l) * (x i : K)
      ring
    exact (mul_eq_zero.mp this).resolve_left hscale

end AlgData

end Matveev.Baker
