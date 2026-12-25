module

public import Matveev.ZeroPoints
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Functions on a subgroup of `𝔾ₐ × 𝔾ₘⁿ`

`docs/blueprint/zero-estimate.md`, Step 3. Distinct characters of a group `A ⊆ G ι` are linearly independent, also
with polynomials in the additive coordinate as coefficients. So whether `f ∈ R ι` vanishes on `A` depends only on the characters
`Y^l` that are trivial on `A`, and on whether `Y₀ = 0` on `A` (`classPoly_eq_zero`, `ev_eq_zero_of_mem_I`).

The independence is that of the simultaneous generalized eigenspaces of the translations (in Mathlib).
-/

@[expose] public section

open MvPolynomial Finset

namespace Matveev.Zero

variable {ι : Type*}

/-- The additive coordinate. -/
def add (g : G ι) : ℂ := Multiplicative.toAdd g.1

@[simp] lemma add_mul' (g h : G ι) : add (g * h) = add g + add h := rfl
@[simp] lemma add_one' : add (1 : G ι) = 0 := rfl
lemma add_pow' (g : G ι) (n : ℕ) : add (g ^ n) = n * add g := by
  simp [add]

variable [Fintype ι]

/-- The character `Y^l`. -/
noncomputable def chi' (l : ι → ℤ) : G ι →* ℂˣ where
  toFun g := ∏ j, g.2 j ^ l j
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Pi.mul_apply, mul_zpow, prod_mul_distrib]

lemma chi'_apply (l : ι → ℤ) (g : G ι) : chi' l g = ∏ j, g.2 j ^ l j := rfl

lemma chi'_add (l l' : ι → ℤ) (g : G ι) : chi' (l + l') g = chi' l g * chi' l' g := by
  simp only [chi'_apply, Pi.add_apply, zpow_add, prod_mul_distrib]

lemma chi'_sub (l l' : ι → ℤ) (g : G ι) : chi' (l - l') g = chi' l g / chi' l' g := by
  simp only [chi'_apply, Pi.sub_apply, zpow_sub, prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv]

lemma chi'_smul (k : ℤ) (l : ι → ℤ) (g : G ι) : chi' (k • l) g = chi' l g ^ k := by
  simp only [chi'_apply, Pi.smul_apply, smul_eq_mul, ← prod_zpow]
  exact prod_congr rfl fun j _ ↦ by rw [mul_comm, zpow_mul]

/-- The multiplicative part of an exponent. -/
def ex (m : Option ι →₀ ℕ) : ι → ℤ := fun j ↦ m (some j)

/-- Evaluation, through characters. -/
lemma ev_eq_sum (g : G ι) (f : R ι) :
    ev g f = ∑ m ∈ f.support, f.coeff m * add g ^ m none * (chi' (ex m) g : ℂ) := by
  classical
  rw [ev, MvPolynomial.eval_eq']
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.prod_option, mul_assoc]
  congr 1
  simp [chi'_apply, ex, add]

/-- `χ` restricted to a subgroup, as a function to `ℂ`. -/
noncomputable def res (A : Subgroup (G ι)) (l : ι → ℤ) : A → ℂ := fun x ↦ (chi' l (x : G ι) : ℂ)

lemma res_eq_iff {A : Subgroup (G ι)} {l l' : ι → ℤ} :
    res A l = res A l' ↔ ∀ x ∈ A, chi' (l - l') x = 1 := by
  rw [funext_iff]
  constructor
  · intro h x hx
    have := Units.ext (h ⟨x, hx⟩)
    rw [chi'_sub, this, div_self']
  · rintro h ⟨x, hx⟩
    have := h x hx
    rw [chi'_sub, div_eq_one] at this
    simp only [res, this]

/-- The coefficient, a polynomial in `Y₀`, of the character with restriction `φ`. -/
noncomputable def classPoly (A : Subgroup (G ι)) (f : R ι) (φ : A → ℂ) : Polynomial ℂ := by
  classical
  exact ∑ m ∈ f.support with res A (ex m) = φ, Polynomial.C (f.coeff m) * Polynomial.X ^ m none

/-- Translation on functions. -/
noncomputable def shift (A : Subgroup (G ι)) (x : A) : Module.End ℂ (A → ℂ) where
  toFun F := fun y ↦ F (x * y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
lemma shift_comm (A : Subgroup (G ι)) (x y : A) : Commute (shift A x) (shift A y) := by
  refine LinearMap.ext fun F ↦ funext fun z ↦ ?_
  exact congrArg F (by
    show y * (x * z) = x * (y * z)
    rw [mul_left_comm])

/-- The function `p(Y₀)·χ`. -/
noncomputable def polyFun (A : Subgroup (G ι)) (p : Polynomial ℂ) (l : ι → ℤ) : A → ℂ :=
  fun x ↦ p.eval (add (x : G ι)) * res A l x

lemma polyFun_mem (A : Subgroup (G ι)) (l : ι → ℤ) (x : A) (n : ℕ) :
    ∀ p : Polynomial ℂ, p.degree < n →
      ((shift A x - res A l x • (1 : Module.End ℂ (A → ℂ))) ^ n) (polyFun A p l) = 0 := by
  induction n with
  | zero =>
    intro p hp
    have : p = 0 := by
      rw [← Polynomial.degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by simpa using hp)
    subst this
    rw [pow_zero, one_apply_eq_self]
    funext y
    simp [polyFun]
  | succ n ih =>
    intro p hp
    set q : Polynomial ℂ := Polynomial.C (res A l x) * (Polynomial.taylor (add (x : G ι)) p - p) with hq
    have hstep : (shift A x - res A l x • (1 : Module.End ℂ (A → ℂ))) (polyFun A p l) = polyFun A q l := by
      funext y
      show polyFun A p l (x * y) - res A l x * polyFun A p l y = polyFun A q l y
      have hr : res A l (x * y) = res A l x * res A l y := by
        simp [res]
      have ha : add ((x * y : A) : G ι) = add (y : G ι) + add (x : G ι) := by
        rw [Subgroup.coe_mul, add_mul', add_comm]
      simp only [polyFun, hq, hr, ha, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.taylor_eval]
      ring
    rw [pow_succ, mul_apply_eq_comp, hstep]
    refine ih q ?_
    have hdeg : (Polynomial.taylor (add (x : G ι)) p - p).degree < n := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have h1 := Polynomial.degree_sub_lt_right (Polynomial.degree_taylor p (add (x : G ι))) hp0
          (Polynomial.leadingCoeff_taylor _ _)
        have h2 : p.degree ≤ n := by
          rw [Polynomial.degree_eq_natDegree hp0] at hp ⊢
          have h3 : p.natDegree < n + 1 := by exact_mod_cast hp
          exact_mod_cast Nat.lt_succ_iff.mp h3
        exact h1.trans_le h2
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add_left Polynomial.degree_C_le _) ?_
    rwa [zero_add]

/-- Independent submodules: a vanishing sum has vanishing terms. -/
lemma eq_zero_of_sum {M κ : Type*} [AddCommGroup M] [Module ℂ M] {W : κ → Submodule ℂ M}
    (hW : iSupIndep W) (s : Finset κ) (F : κ → M) (hF : ∀ i ∈ s, F i ∈ W i) (h : ∑ i ∈ s, F i = 0) :
    ∀ i ∈ s, F i = 0 := by
  classical
  intro i hi
  have h1 : F i = -∑ j ∈ s.erase i, F j := by
    rw [eq_neg_iff_add_eq_zero, add_sum_erase s F hi, h]
  have h2 : F i ∈ ⨆ j, ⨆ (_ : j ≠ i), W j := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj)
      (hF j (mem_of_mem_erase hj)))
  exact (Submodule.disjoint_def.mp (hW i)) _ (hF i hi) h2

/-- Evaluation, by classes. -/
lemma ev_eq_classes (A : Subgroup (G ι)) (f : R ι) (φs : Finset (A → ℂ))
    (hφ : ∀ m ∈ f.support, res A (ex m) ∈ φs) {g : G ι} (w : (A → ℂ) → ℂ)
    (hw : ∀ m ∈ f.support, (chi' (ex m) g : ℂ) = w (res A (ex m))) :
    ev g f = ∑ φ ∈ φs, (classPoly A f φ).eval (add g) * w φ := by
  classical
  rw [ev_eq_sum, ← sum_fiberwise_of_maps_to hφ]
  refine sum_congr rfl fun φ _ ↦ ?_
  rw [classPoly, Polynomial.eval_finsetSum, sum_mul]
  refine sum_congr (by ext; simp) fun m hm ↦ ?_
  have hm1 : m ∈ f.support := (mem_filter.mp hm).1
  have hm2 : res A (ex m) = φ := (mem_filter.mp hm).2
  rw [hw m hm1, hm2]
  simp

/-- **Independence of characters**, first form. -/
theorem classPoly_eval {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι))) (φ : A → ℂ) :
    ∀ x ∈ A, (classPoly A f φ).eval (add x) = 0 := by
  classical
  by_cases hφ : ∃ m ∈ f.support, res A (ex m) = φ
  swap
  · intro x _
    have : classPoly A f φ = 0 := by
      rw [classPoly]
      refine sum_eq_zero fun m hm ↦ ?_
      have := mem_filter.mp hm
      exact absurd ⟨m, this.1, this.2⟩ hφ
    rw [this, Polynomial.eval_zero]
  obtain ⟨m₀, hm₀, hmφ⟩ := hφ
  set φs : Finset (A → ℂ) := f.support.image fun m ↦ res A (ex m) with hφs
  set W : (A → ℂ) → Submodule ℂ (A → ℂ) := fun χ ↦ ⨅ x, (shift A x).maxGenEigenspace (χ x) with hW
  have hind : iSupIndep W := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (shift A)
    fun x y μ ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (shift_comm A y x) μ
  set F : (A → ℂ) → (A → ℂ) := fun χ x ↦ (classPoly A f χ).eval (add (x : G ι)) * χ x with hF
  have hFW : ∀ χ ∈ φs, F χ ∈ W χ := by
    intro χ hχ
    obtain ⟨m, -, rfl⟩ := mem_image.mp hχ
    rw [hW]
    simp only
    rw [Module.End.mem_iInf_maxGenEigenspace_iff]
    intro x
    refine ⟨(classPoly A f (res A (ex m))).natDegree + 1, ?_⟩
    exact polyFun_mem A (ex m) x _ _ (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_self _))
  have hsum : ∑ χ ∈ φs, F χ = 0 := by
    funext x
    rw [Finset.sum_apply, Pi.zero_apply, ← hf (x : G ι) x.2]
    rw [ev_eq_classes A f φs (fun m hm ↦ mem_image_of_mem _ hm) (g := (x : G ι)) (fun χ ↦ χ x)
      fun m _ ↦ rfl]
  intro x hx
  have h1 := congrFun (eq_zero_of_sum hind φs F hFW hsum φ
    (mem_image.mpr ⟨m₀, hm₀, hmφ⟩)) ⟨x, hx⟩
  have h2 : φ ⟨x, hx⟩ ≠ 0 := by
    rw [← hmφ]
    exact (chi' (ex m₀) x).ne_zero
  exact (mul_eq_zero.mp h1).resolve_right h2

/-- **Independence of characters**, if the additive coordinate is not zero on `A`. -/
theorem classPoly_eq_zero {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι)))
    (hA : ∃ x ∈ A, add x ≠ 0) (φ : A → ℂ) : classPoly A f φ = 0 := by
  obtain ⟨x, hx, hx0⟩ := hA
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦ (n : ℂ) * add x) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have h := classPoly_eval hf φ (x ^ n) (A.pow_mem hx n)
    rw [add_pow'] at h
    exact h
  · refine Set.infinite_range_of_injective fun n m hnm ↦ ?_
    exact_mod_cast mul_right_cancel₀ hx0 hnm

/-- Whether `f` vanishes depends only on the trivial characters and on `Y₀ = 0`. -/
theorem ev_eq_zero_of_mem_I {A : Subgroup (G ι)} {f : R ι} (hf : f ∈ I (A : Set (G ι))) {g : G ι}
    (hχ : ∀ l, (∀ x ∈ A, chi' l x = 1) → chi' l g = 1) (hadd : (∀ x ∈ A, add x = 0) → add g = 0) :
    ev g f = 0 := by
  classical
  set φs : Finset (A → ℂ) := f.support.image fun m ↦ res A (ex m) with hφs
  -- the value of a class at `g`
  set w : (A → ℂ) → ℂ := fun φ ↦
    if h : ∃ l : ι → ℤ, res A l = φ then (chi' h.choose g : ℂ) else 0 with hw
  have hwl : ∀ l : ι → ℤ, (chi' l g : ℂ) = w (res A l) := by
    intro l
    have h : ∃ l' : ι → ℤ, res A l' = res A l := ⟨l, rfl⟩
    rw [hw]
    simp only
    rw [dite_eq_left h]
    have h1 := hχ _ (res_eq_iff.mp h.choose_spec)
    rw [chi'_sub, div_eq_one] at h1
    rw [h1]
  rw [ev_eq_classes A f φs (fun m hm ↦ mem_image_of_mem _ hm) w fun m _ ↦ hwl (ex m)]
  refine sum_eq_zero fun φ _ ↦ ?_
  by_cases hA : ∃ x ∈ A, add x ≠ 0
  · rw [classPoly_eq_zero hf hA, Polynomial.eval_zero, zero_mul]
  · push Not at hA
    have h1 := classPoly_eval hf φ 1 A.one_mem
    rw [add_one'] at h1
    rw [hadd hA, h1, zero_mul]

end Matveev.Zero
