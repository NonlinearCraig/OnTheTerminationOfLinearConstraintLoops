module

public import Matveev.ZeroDer
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The lower bound for the dimension

`docs/blueprint/zero-estimate.md`, Step 6. Let `p_x`, `x ∈ α`, be finitely many primes, none contained in another, each with
`σ` transversal elements and directions as in `coeff_mem`, and let `J` be contained in all the ideals `sym b p_x M`. If `U ⊆ box T` is a
space of polynomials that meets every `p_x` in `0`, then

`|α| · binom(M + σ, σ) · dim U ≤ dim (image of box (T + c) in R/J)`,

where `c` does not depend on `T` and `U` (`hd_lower`).
-/

@[expose] public section

open MvPolynomial Finset Module

namespace Matveev.Zero

/-- The exponents of degree `≤ M`. -/
def expo (κ : Type*) [Fintype κ] [DecidableEq κ] (M : ℕ) : Finset (κ →₀ ℕ) :=
  (range (M + 1)).biUnion fun d ↦ finsuppAntidiag univ d

lemma mem_expo {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℕ} {m : κ →₀ ℕ} :
    m ∈ expo κ M ↔ m.degree ≤ M := by
  rw [expo, mem_biUnion]
  constructor
  · rintro ⟨d, hd, hm⟩
    rw [mem_finsuppAntidiag] at hm
    rw [Finsupp.degree_eq_sum, hm.1]
    exact Nat.lt_succ_iff.mp (mem_range.mp hd)
  · intro h
    refine ⟨m.degree, mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
    rw [mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, subset_univ _⟩

lemma card_expo (κ : Type*) [Fintype κ] [DecidableEq κ] (M : ℕ) :
    (expo κ M).card = (M + Fintype.card κ).choose (Fintype.card κ) := by
  have hdis : ∀ d ∈ range (M + 1), ∀ d' ∈ range (M + 1), d ≠ d' →
      Disjoint (finsuppAntidiag (univ : Finset κ) d) (finsuppAntidiag univ d') := by
    intro d _ d' _ hne
    rw [Finset.disjoint_left]
    intro m hm hm'
    rw [mem_finsuppAntidiag] at hm hm'
    exact hne (hm.1.symm.trans hm'.1)
  have hsum : ∀ M, ∑ d ∈ range (M + 1), (Fintype.card κ).multichoose d =
      (Fintype.card κ + 1).multichoose M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]
  rw [expo, card_biUnion hdis]
  simp only [card_finsuppAntidiag_nat_eq_multichoose, card_univ]
  rw [hsum, Nat.multichoose_eq]
  have e : Fintype.card κ + 1 + M - 1 = M + Fintype.card κ := by omega
  rw [e, Nat.choose_symm_add]

variable {ι : Type*} [Fintype ι]

/-- Coefficients in a space that meets `p` in `0`. -/
lemma coeff_eq_zero_of_mem_sym {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → R ι) {b : ι → ℤ}
    {p : Ideal (R ι)} (hp : p.IsPrime) (hy : ∀ j, y j ∈ p) (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b)
    (hne : ∀ i j, i ≠ j → der (w i) (y j) ∈ p) (heq : ∀ i, der (w i) (y i) ∉ p) {M : ℕ}
    (a : (κ →₀ ℕ) → R ι) (ha : ∀ m, a m ∈ p → a m = 0)
    (h : ∑ m ∈ expo κ M, a m * eval y (monomial m 1) ∈ sym b p M) : ∀ m ∈ expo κ M, a m = 0 := by
  have key : ∀ d ≤ M + 1, ∀ m, m.degree < d → a m = 0 := by
    intro d
    induction d with
    | zero => intro _ m hm; omega
    | succ d ih =>
      intro hd m hm
      have ih' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmd
      · exact ih' m hlt
      -- the part of degree `d`
      set A : MvPolynomial κ (R ι) := ∑ m ∈ (expo κ M).filter (fun m ↦ m.degree = d), monomial m (a m) with hA
      have hAh : A.IsHomogeneous d := by
        refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
        exact isHomogeneous_monomial _ (mem_filter.mp hm).2
      have hev : ∀ m (c : R ι), eval y (monomial m c) = c * eval y (monomial m 1) := fun m c ↦ by
        rw [eval_monomial, eval_monomial, one_mul]
      have hAe : eval y A = ∑ m ∈ (expo κ M).filter (fun m ↦ m.degree = d), a m * eval y (monomial m 1) := by
        rw [hA, map_sum]
        exact sum_congr rfl fun m _ ↦ hev m (a m)
      have hrest : ∑ m ∈ (expo κ M).filter (fun m ↦ ¬ m.degree = d), a m * eval y (monomial m 1) ∈ sym b p d := by
        refine sum_mem fun m hm ↦ ?_
        have hm2 := (mem_filter.mp hm).2
        rcases Nat.lt_or_ge m.degree d with hlt | hge
        · rw [ih' m hlt, zero_mul]; exact zero_mem _
        · refine pow_le_sym b p d (Ideal.mul_mem_left _ _ ?_)
          have h1 : eval y (monomial m 1) ∈ p ^ m.degree :=
            eval_mem_pow y hy (isHomogeneous_monomial _ rfl)
          exact Ideal.pow_le_pow_right (by omega) h1
      have hAmem : eval y A ∈ sym b p d := by
        have h1 := sym_anti b p (by omega : d ≤ M) h
        rw [← sum_filter_add_sum_filter_not (expo κ M) (fun m ↦ m.degree = d), ← hAe] at h1
        have h2 := sub_mem h1 hrest
        rwa [add_sub_cancel_right] at h2
      have h1 := coeff_mem y hp hy w hw hne heq d A hAh hAmem m
      have h2 : A.coeff m = a m := by
        rw [hA, coeff_sum, sum_eq_single m]
        · rw [coeff_monomial, ite_eq_left rfl]
        · intro m' _ hne'
          rw [coeff_monomial, ite_eq_right hne'.symm]
        · intro hnot
          exact absurd (mem_filter.mpr ⟨mem_expo.mpr (by omega), hmd⟩) hnot
      rw [h2] at h1
      exact ha m h1
  intro m hm
  exact key (M + 1) le_rfl m (Nat.lt_succ_of_le (mem_expo.mp hm))

/-- **Step 6.** -/
theorem hd_lower {α : Type*} [Fintype α] {κ : Type*} [Fintype κ] (b : ι → ℤ) (p : α → Ideal (R ι))
    (hp : ∀ x, (p x).IsPrime) (hinc : ∀ x x', x ≠ x' → ¬ p x' ≤ p x) (y : α → κ → R ι)
    (hy : ∀ x j, y x j ∈ p x) (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b)
    (hne : ∀ x i j, i ≠ j → der (w i) (y x j) ∈ p x) (heq : ∀ x i, der (w i) (y x i) ∉ p x) (M : ℕ)
    (J : Ideal (R ι)) (hJ : ∀ x, J ≤ sym b (p x) M) :
    ∃ c : Option ι → ℕ, ∀ (T : Option ι → ℕ) (U : Submodule ℂ (R ι)), U ≤ box T →
      (∀ x, ∀ f ∈ U, f ∈ p x → f = 0) →
      Fintype.card α * (M + Fintype.card κ).choose (Fintype.card κ) * finrank ℂ U ≤ hd J (box (T + c)) := by
  classical
  -- separators
  have hsep : ∀ x, ∃ u : R ι, u ∉ p x ∧ ∀ x', x' ≠ x → u ∈ sym b (p x') M := by
    intro x
    have h1 : ∀ x', ∃ v : R ι, v ∉ p x ∧ (x' ≠ x → v ∈ p x') := by
      intro x'
      by_cases h : x' = x
      · exact ⟨1, fun hm ↦ (hp x).ne_top ((Ideal.eq_top_iff_one _).mpr hm), fun hn ↦ absurd h hn⟩
      · obtain ⟨v, hv, hvn⟩ := Set.not_subset.mp (hinc x x' (Ne.symm h))
        exact ⟨v, hvn, fun _ ↦ hv⟩
    choose v hv hv' using h1
    refine ⟨∏ x', v x' ^ (M + 1), fun hm ↦ ?_, fun x' hx' ↦ ?_⟩
    · obtain ⟨x', -, hx'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp x)).mp hm
      exact hv x' ((hp x).mem_of_pow_mem _ hx')
    · rw [← mul_prod_erase univ _ (mem_univ x')]
      exact Ideal.mul_mem_right _ _ (pow_le_sym b (p x') M (Ideal.pow_mem_pow (hv' x' hx') _))
  choose u hu hu' using hsep
  -- the polynomials `u_x y_x^m`
  set q : α × expo κ M → R ι := fun i ↦ u i.1 * eval (y i.1) (monomial i.2.1 1) with hq
  obtain ⟨c, hc⟩ := exists_mem_box_of_finset (univ : Finset (α × expo κ M)) q
  refine ⟨c, fun T U hU hUp ↦ ?_⟩
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hU
  set Ψ₀ : (α × expo κ M → U) →ₗ[ℂ] R ι :=
    { toFun := fun a ↦ ∑ i, (a i : R ι) * q i
      map_add' := fun a a' ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, smul_sum, RingHom.id_apply] } with hΨ₀
  have hΨbox : ∀ a, Ψ₀ a ∈ box (T + c) := fun a ↦
    Submodule.sum_mem _ fun i _ ↦ mul_mem_box (hU (a i).2) (hc i (mem_univ i))
  set Ψ : (α × expo κ M → U) →ₗ[ℂ] ((box (T + c)).map (red J) : Submodule ℂ (R ι ⧸ J)) :=
    ((red J).comp Ψ₀).codRestrict _ (fun a ↦ ⟨Ψ₀ a, hΨbox a, rfl⟩) with hΨ
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : Ψ₀ a ∈ J := by
      rw [← red_eq_zero]
      exact congrArg Subtype.val ha
    -- one `x` at a time
    have hx : ∀ x, ∀ m : expo κ M, a (x, m) = 0 := by
      intro x
      set a' : (κ →₀ ℕ) → R ι := fun m ↦ if h : m ∈ expo κ M then (a (x, ⟨m, h⟩) : R ι) else 0 with ha'
      have h2 := hJ x h1
      have h3 : Ψ₀ a = ∑ x', u x' * ∑ m : expo κ M, (a (x', m) : R ι) * eval (y x') (monomial m.1 1) := by
        show ∑ i, (a i : R ι) * q i = _
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x' _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun m _ ↦ by rw [hq]; ring
      rw [h3, ← add_sum_erase univ _ (mem_univ x)] at h2
      have h4 : ∑ x' ∈ univ.erase x, u x' * ∑ m : expo κ M, (a (x', m) : R ι) * eval (y x') (monomial m.1 1) ∈
          sym b (p x) M :=
        sum_mem fun x' hx' ↦ Ideal.mul_mem_right _ _ (hu' x' x (ne_of_mem_erase hx').symm)
      have h5 := sub_mem h2 h4
      rw [add_sub_cancel_right] at h5
      have h6 := sym_saturated (hp x) (hu x) M _ h5
      have h7 : ∑ m : expo κ M, (a (x, m) : R ι) * eval (y x) (monomial m.1 1) =
          ∑ m ∈ expo κ M, a' m * eval (y x) (monomial m 1) := by
        rw [← sum_coe_sort (expo κ M)]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [ha']
        simp only
        rw [dite_eq_left m.2]
      rw [h7] at h6
      have h8 := coeff_eq_zero_of_mem_sym (y x) (hp x) (hy x) w hw (hne x) (heq x) a' (fun m hm ↦ by
        by_cases h : m ∈ expo κ M
        · rw [ha'] at hm ⊢
          simp only [dite_eq_left h] at hm ⊢
          exact hUp x _ (a (x, ⟨m, h⟩)).2 hm
        · rw [ha']
          simp only [dite_eq_right h]) h6
      intro m
      have h9 := h8 m.1 m.2
      rw [ha'] at h9
      simp only [dite_eq_left m.2] at h9
      exact Subtype.ext h9
    funext i
    exact hx i.1 i.2
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at h1
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, smul_eq_mul, card_expo] at h1
  exact h1

end Matveev.Zero
