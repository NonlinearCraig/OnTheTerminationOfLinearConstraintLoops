module

public import Matveev.Baker.QFormula
public import Matveev.Baker.SizeBox
public import Matveev.Baker.Values
public import Mathlib.NumberTheory.NumberField.House

/-!
# Integral rescaling of the terms of the auxiliary function

Blueprint B2, arithmetic input (Baker, Ch. 2, proof of Lemma 2). Siegel's lemma needs coefficients
that are algebraic integers, but the terms
`τ_j = Q_j(l) · ∏_r γ_{j,r}^{m_r} · ∏_r α_r^{l j_r} · αₙ^{l jₙ}` of `ξ` only lie in `K`.
Let `δ ≥ 1` be a common denominator: `δα_r, δαₙ, δβ_r, δβ₀` are algebraic
integers. Multiplying the whole equation `(l, m₀, m)` by `δ^{m₀ + Σ m + (N+1) l L}`
(`scale`) makes every term with `j ∈ [0, L]^{N+2}` an explicit polynomial, with natural number
coefficients, in `δα_r, δαₙ, δβ_r, δβ₀` (`scale_mul_τ`). Hence (`isIntegral_scale_mul_τ`,
`house_scale_mul_τ_le`) it is an algebraic integer, and if the houses of `δα_r, δαₙ, δβ_r, δβ₀`
and `δ` itself are at most `G ≥ 1`, then

`house(δ^{…} τ_j) ≤ (m₀ + 1) (2(L+1)G)^{m₀} (l+1)^L · (2(L+1)G)^{Σ m} · G^{(N+1) l L}`.
-/

@[expose] public section

open NumberField Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

/-- The common factor `δ^{m₀ + Σ m + (N+1) l L}` of the equation `(l, m₀, m)`. -/
def scale (δ L l m₀ : ℕ) (m : Fin N → ℕ) : ℕ := δ ^ (m₀ + ∑ r, m r + (N + 1) * (l * L))

/-- The rescaled polynomial factor: `δ^{m₀} Q_j(l)`. -/
noncomputable def Qd (δ l m₀ : ℕ) (j : Idx N) : K :=
  ∑ μ ∈ Finset.range (m₀ + 1),
    ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

/-- The rescaled `γ`-factor: `δ^{Σ m} ∏_r γ_{j,r}^{m_r}`. -/
noncomputable def Γd (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) : K :=
  ∏ r, (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r)) ^ m r

/-- The rescaled exponential factor: `δ^{(N+1) l L} ∏_r α_r^{l j_r} · αₙ^{l jₙ}`. -/
noncomputable def Ad (δ L l : ℕ) (j : Idx N) : K :=
  (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
    (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))

lemma pow_mul_pow_eq (δ : ℕ) (x : K) {L j : ℕ} (hj : j ≤ L) (l : ℕ) :
    (δ : K) ^ (l * L) * x ^ (l * j) = ((δ ^ (l * (L - j)) : ℕ) : K) * ((δ : K) * x) ^ (l * j) := by
  rw [mul_pow, ← mul_assoc, Nat.cast_pow, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

lemma pow_mul_eval_Q (δ l m₀ : ℕ) (j : Idx N) :
    (δ : K) ^ m₀ * (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) = A.Qd δ l m₀ j := by
  rw [eval_Q, Finset.mul_sum, Qd]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

lemma pow_mul_prod_γ (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) :
    (δ : K) ^ (∑ r, m r) * ∏ r, A.γ j r ^ m r = A.Γd δ m j := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Γd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← mul_pow, γ]
  push_cast
  ring

lemma pow_mul_prod_α {δ L : ℕ} (l : ℕ) {j : Idx N} (hj : j ∈ box N L) :
    (δ : K) ^ ((N + 1) * (l * L)) * ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) =
      A.Ad δ L l j := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hsplit : (δ : K) ^ ((N + 1) * (l * L)) =
      (∏ _r : Fin N, (δ : K) ^ (l * L)) * (δ : K) ^ (l * L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit, Ad, ← pow_mul_pow_eq δ A.αn h2 l]
  rw [show ∀ a b c d : K, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ pow_mul_pow_eq δ (A.α r) (h1 r) l

/-- **The rescaled term.** For `j` in the box, `δ^{m₀ + Σ m + (N+1) l L} τ_j = Qd · Γd · Ad`. -/
theorem scale_mul_τ (δ : ℕ) {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) :
    (scale δ L l m₀ m : K) * A.τ j m₀ m l = A.Qd δ l m₀ j * A.Γd δ m j * A.Ad δ L l j := by
  rw [← A.pow_mul_eval_Q, ← A.pow_mul_prod_γ, ← A.pow_mul_prod_α l hj, scale, τ, Nat.cast_pow,
    pow_add, pow_add]
  ring

section Integral

variable {δ : ℕ} (hα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (hαn : IsIntegral ℤ ((δ : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
include hα hαn hβ hβ₀

/-- The rescaled terms are algebraic integers. -/
theorem isIntegral_scale_mul_τ {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) : IsIntegral ℤ ((scale δ L l m₀ m : K) * A.τ j m₀ m l) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

section House

variable [NumberField K]

omit [NumberField K] in
lemma natCast_eq_intCast (n : ℕ) : (n : K) = ((n : ℤ) : K) := (Int.cast_natCast n).symm

lemma house_natCast (n : ℕ) : house (n : K) = n := by
  rw [natCast_eq_intCast, house_intCast]
  simp

lemma house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x := house_nat_mul x n

omit A in
/-- `house(∏_{i ∈ s} f i) ≤ ∏_{i ∈ s} house(f i)` for an indexed product. -/
lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa [house, map_prod] using Finset.norm_prod_le s (fun i ↦ canonicalEmbedding K (f i))

variable {δ : ℕ} {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
  (hα : ∀ r, house ((δ : K) * A.α r) ≤ G) (hαn : house ((δ : K) * A.αn) ≤ G)
  (hβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (hβ₀ : house ((δ : K) * A.β₀) ≤ G)
  {L : ℕ} {j : Idx N} (hj : j ∈ box N L)
include hG hj

include hδG hβ₀ in
lemma house_Qd_le (l m₀ : ℕ) :
    house (A.Qd δ l m₀ j) ≤ (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) := by
  obtain ⟨h0, -, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      house (((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ)
        : K) * ((δ : K) * A.β₀) ^ (m₀ - μ)) ≤ (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [house_natCast_mul, house_pow]
    push_cast
    have hL1 : ((j.1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h0.trans (Nat.le_succ L)
    have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((j.1 : ℕ) : ℝ) ^ μ := by
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ ≤ _ := by gcongr
    have hl : ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ L := by
      calc ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ (j.1 - μ) := by gcongr; linarith
        _ ≤ ((l : ℝ) + 1) ^ L := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
            (by omega)
    have hh := house_nonneg ((δ : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    have e1 : ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) = ((L : ℝ) + 1) ^ m₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hμ']
    have e2 : G ^ μ * G ^ (m₀ - μ) = G ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (m₀.choose μ : ℝ) * (j.1.descFactorial μ : ℝ) * (j.2.2 : ℝ) ^ (m₀ - μ) *
          (l : ℝ) ^ (j.1 - μ) * (δ : ℝ) ^ μ * house ((δ : K) * A.β₀) ^ (m₀ - μ)
        ≤ 2 ^ m₀ * ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) * ((l : ℝ) + 1) ^ L * G ^ μ *
            G ^ (m₀ - μ) := by
          gcongr
      _ = 2 ^ m₀ * (((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ)) * ((l : ℝ) + 1) ^ L *
            (G ^ μ * G ^ (m₀ - μ)) := by ring
      _ = (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
          rw [e1, e2, mul_pow, mul_pow]
          ring
  calc ∑ μ ∈ Finset.range (m₀ + 1), house _ ≤
        ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L :=
        Finset.sum_le_sum hterm
    _ = _ := by simp

include hδG hβ in
lemma house_Γd_le (m : Fin N → ℕ) :
    house (A.Γd δ m j) ≤ (2 * (L + 1) * G) ^ (∑ r, m r) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  rw [Γd, ← Finset.prod_pow_eq_pow_sum]
  refine (house_prod_le' _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _)
    fun r _ ↦ ?_)
  rw [house_pow]
  refine pow_le_pow_left₀ (house_nonneg _) ?_ _
  have hL1 : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc house (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r))
      ≤ house ((δ * j.2.1 r : ℕ) : K) + house ((j.2.2 : K) * ((δ : K) * A.β r)) :=
        house_add_le _ _
    _ = (δ : ℝ) * j.2.1 r + j.2.2 * house ((δ : K) * A.β r) := by
        rw [house_natCast, house_natCast_mul]; push_cast; ring
    _ ≤ G * (L + 1) + (L + 1) * G := by
        have hb := hβ r
        have hh := house_nonneg ((δ : K) * A.β r)
        gcongr
    _ = 2 * (L + 1) * G := by ring

include hδG hα hαn in
lemma house_Ad_le (l : ℕ) : house (A.Ad δ L l j) ≤ G ^ ((N + 1) * (l * L)) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  have hfac : ∀ (x : K) (e : ℕ), e ≤ L → house ((δ : K) * x) ≤ G →
      house (((δ ^ (l * (L - e)) : ℕ) : K) * ((δ : K) * x) ^ (l * e)) ≤ G ^ (l * L) := by
    intro x e he hx
    rw [house_natCast_mul, house_pow]
    push_cast
    have hh := house_nonneg ((δ : K) * x)
    have hh' := pow_nonneg hh (l * e)
    calc (δ : ℝ) ^ (l * (L - e)) * house ((δ : K) * x) ^ (l * e)
        ≤ G ^ (l * (L - e)) * G ^ (l * e) := by
          gcongr
      _ = G ^ (l * L) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel he]
  rw [Ad]
  refine (house_mul_le _ _).trans ?_
  calc house (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
        house (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
      ≤ (∏ _r : Fin N, G ^ (l * L)) * G ^ (l * L) := by
        refine mul_le_mul ((house_prod_le' _ _).trans (Finset.prod_le_prod₀
          (fun _ _ ↦ house_nonneg _) fun r _ ↦ hfac _ _ (h1 r) (hα r))) (hfac _ _ h2 hαn)
          (house_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hG0 _)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1
        ring

include hδG hα hαn hβ hβ₀ in
/-- **House of the rescaled terms.** -/
theorem house_scale_mul_τ_le (l m₀ : ℕ) (m : Fin N → ℕ) :
    house ((scale δ L l m₀ m : K) * A.τ j m₀ m l) ≤
      (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) * (2 * (L + 1) * G) ^ (∑ r, m r) *
        G ^ ((N + 1) * (l * L)) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hG hδG hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd_le hG hδG hβ₀ hj l m₀) (A.house_Γd_le hG hδG hβ hj m)
    (house_nonneg _) (by positivity)

end House

end Matveev.Baker.AlgData
