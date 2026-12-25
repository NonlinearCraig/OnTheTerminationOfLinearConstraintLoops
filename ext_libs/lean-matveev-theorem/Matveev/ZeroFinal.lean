module

public import Matveev.ZeroMain
public import Matveev.ZeroShort
public import Matveev.ZeroStatement

/-!
# The zero estimate, [M] Proposition 19.2

`docs/blueprint/zero-estimate.md`, Step 7: the statement of `matveev_prop192` (`Matveev/Cited/MatveevProp192.lean`) from inequality (2)
(`main`, `ZeroMain.lean`) and short vectors (`exists_short`, `ZeroShort.lean`). The hypothesis that the `ϑ_j` are algebraic is not used.
-/

@[expose] public section

open MvPolynomial Finset Module
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

section Dual

/-- Dual vectors of independent integer vectors. -/
theorem exists_dual {s : ℕ} (m : Fin s → ι → ℤ) (b : ι → ℤ)
    (h : LinearIndependent ℤ (Fin.cons b m : Fin (s + 1) → ι → ℤ)) :
    ∃ v : Fin s → ι → ℂ, (∀ k, dot b (v k) = 0) ∧ ∀ i k, dot (m i) (v k) = if i = k then 1 else 0 := by
  classical
  set f : Fin (s + 1) → (ι → ℚ) := fun i j ↦ ((Fin.cons b m : Fin (s + 1) → ι → ℤ) i j : ℚ) with hf
  have hli : LinearIndependent ℚ f := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro c hc i
    refine h c ?_ i
    funext j
    have h2 := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hf] at h2 ⊢
    simp only [zsmul_eq_mul, smul_eq_mul] at h2 ⊢
    exact_mod_cast h2
  set B := Basis.extend hli.linearIndepOn_id.linearIndependent with hB
  -- the coordinate functionals
  have hφ : ∀ i : Fin (s + 1), ∃ φ : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ k, φ (f k) = if k = i then 1 else 0 := by
    intro i
    set g : Fin (s + 1) → ℚ := fun k ↦ if k = i then 1 else 0 with hg
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Finsupp.linearCombination ℚ g).comp hli.repr)
    refine ⟨φ, fun k ↦ ?_⟩
    have hk : f k ∈ Submodule.span ℚ (Set.range f) := Submodule.subset_span ⟨k, rfl⟩
    have h1 := LinearMap.congr_fun hφ ⟨f k, hk⟩
    have h2 : hli.repr ⟨f k, hk⟩ = Finsupp.single k 1 := hli.repr_eq_single k _ rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h3 : φ (f k) = Finsupp.linearCombination ℚ g (hli.repr ⟨f k, hk⟩) := h1
    rw [h3, h2, Finsupp.linearCombination_single, one_smul]
  choose φ hφ using hφ
  set v : Fin s → ι → ℂ := fun k j ↦ ((φ k.succ (Pi.single j 1) : ℚ) : ℂ) with hv
  have hdot : ∀ (x : ι → ℤ) k, dot x (v k) = ((φ k.succ (fun j ↦ (x j : ℚ)) : ℚ) : ℂ) := by
    intro x k
    have h1 : (fun j ↦ (x j : ℚ)) = ∑ j, (x j : ℚ) • Pi.single (M := fun _ ↦ ℚ) j 1 := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum, dot, Rat.cast_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
  refine ⟨v, fun k ↦ ?_, fun i k ↦ ?_⟩
  · rw [hdot]
    have h1 := hφ k.succ 0
    rw [ite_eq_right (Fin.succ_ne_zero k).symm] at h1
    have h2 : f 0 = fun j ↦ (b j : ℚ) := rfl
    rw [← h2, h1, Rat.cast_zero]
  · rw [hdot]
    have h1 := hφ k.succ i.succ
    have h2 : f i.succ = fun j ↦ (m i j : ℚ) := rfl
    rw [← h2, h1]
    by_cases hik : i = k
    · rw [ite_eq_left (by rw [hik]), ite_eq_left hik, Rat.cast_one]
    · rw [ite_eq_right (fun h ↦ hik (Fin.succ_injective _ h)), ite_eq_right hik, Rat.cast_zero]

/-- Independent vectors have a nonzero minor. -/
theorem exists_minor {ν : ℕ} (l : Fin ν → ι → ℤ) (hl : LinearIndependent ℤ l) :
    ∃ J : Fin ν ↪ ι, Matrix.det (Matrix.of fun i k ↦ l i (J k)) ≠ 0 := by
  classical
  by_contra! hcon
  -- otherwise the Gram determinant is zero
  set B : Matrix ι (Fin ν) ℝ := Matrix.of fun j i ↦ (l i j : ℝ) with hB
  have h1 : (B.transpose * B).det ≤ 0 := by
    have h2 := ZeroShort.det_le B (Δ := 0) fun J ↦ by
      have h3 : B.submatrix J id = ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).transpose := rfl
      have h4 : ((Matrix.of fun i k ↦ l i (J k)).map (fun z : ℤ ↦ (z : ℝ))).det =
          ((Matrix.det (Matrix.of fun i k ↦ l i (J k)) : ℤ) : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) _).symm
      rw [h3, Matrix.det_transpose, h4, hcon J]
      simp
    simpa using h2
  have h2 : (B.transpose * B).det = 0 := by
    refine le_antisymm h1 ?_
    have h3 := ZeroShort.factorial_mul_det B
    have h4 : 0 ≤ ∑ f : Fin ν → ι, (B.submatrix f id).det ^ 2 := sum_nonneg fun f _ ↦ sq_nonneg _
    rw [← h3] at h4
    have h5 : (0 : ℝ) < ν.factorial := by exact_mod_cast ν.factorial_pos
    exact nonneg_of_mul_nonneg_right h4 h5
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h2
  refine hy0 (ZeroShort.mulVec_injective l hl (fun _ ↦ 1) (fun _ ↦ one_pos) y ?_)
  have h3 : ∑ j, (B.mulVec y) j ^ 2 = 0 := by
    have h4 : ∑ j, (B.mulVec y) j ^ 2 = y ⬝ᵥ ((B.transpose * B).mulVec y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      exact sum_congr rfl fun i _ ↦ sq _
    rw [h4, hy, dotProduct_zero]
  have h5 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h3
  funext j
  have h6 := pow_eq_zero_iff two_ne_zero |>.mp (h5 j (mem_univ j))
  have h7 : (Matrix.of fun j i ↦ (1 : ℝ) * (l i j : ℝ)) = B := by
    ext j i
    simp [hB]
  rw [h7]
  exact h6

end Dual

section Vanishing

variable [DecidableEq ι]

/-- The exponents `k`, with `μ₀` subtracted from the exponent of `Y₀`. -/
noncomputable def expSub (k : Option ι → ℕ) (μ₀ : ℕ) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm k - Finsupp.single none μ₀

omit [DecidableEq ι] in
lemma expSub_some (k : Option ι → ℕ) (μ₀ : ℕ) (j : ι) : expSub k μ₀ (some j) = k (some j) := by
  simp [expSub]

omit [DecidableEq ι] in
lemma expSub_zero (k : Option ι → ℕ) (i : Option ι) : expSub k 0 i = k i := by
  simp [expSub]

/-- The polynomial with derivatives, in the coordinates of [M]. -/
noncomputable def derQ (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ) : R ι :=
  ∑ k ∈ expBox L, monomial (expSub k μ₀)
    (c k * ((k none).descFactorial μ₀ : ℂ) *
      ∏ j ∈ univ.erase j₀, (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) ^ μ j)

omit [DecidableEq ι] in
lemma ex_sub (k : Option ι → ℕ) (μ₀ : ℕ) :
    ex (expSub k μ₀) = fun j ↦ (k (some j) : ℤ) := by
  funext j
  simp [ex, expSub_some]

omit [DecidableEq ι] in
lemma none_sub (k : Option ι → ℕ) (μ₀ : ℕ) :
    expSub k μ₀ none = k none - μ₀ := by
  simp [expSub]

/-- The derivative of `derQ`. -/
lemma der_derQ {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ)
    (μ : ι → ℕ) {w : ℂ × (ι → ℂ)} (hw : w ∈ dirs b) :
    der w (derQ b j₀ L c μ₀ μ) = w.1 • derQ b j₀ L c (μ₀ + 1) μ +
      ∑ j ∈ univ.erase j₀, (w.2 j / b j₀) • derQ b j₀ L c μ₀ (μ + Pi.single j 1) := by
  have hbC : (b j₀ : ℂ) ≠ 0 := by exact_mod_cast hb
  simp only [derQ, map_sum, smul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [der_monomial, ex_sub, none_sub]
  congr 1
  · rw [smul_monomial]
    have he : expSub k μ₀ - Finsupp.single none 1 = expSub k (μ₀ + 1) := by
      rw [expSub, expSub, tsub_tsub, ← Finsupp.single_add]
    rw [he]
    congr 1
    rw [Nat.descFactorial_succ, smul_eq_mul]
    push_cast
    ring
  · simp only [smul_monomial, ← map_sum]
    congr 1
    have hprod : ∀ j ∈ univ.erase j₀, ∏ i ∈ univ.erase j₀,
        (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ (μ + Pi.single j 1 : ι → ℕ) i =
        (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) *
          ∏ i ∈ univ.erase j₀, (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i := by
      intro j hj
      rw [← mul_prod_erase _ _ hj, ← mul_prod_erase (univ.erase j₀)
        (fun i ↦ (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i) hj]
      have h1 : ∀ i ∈ (univ.erase j₀).erase j,
          (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ (μ + Pi.single j 1 : ι → ℕ) i =
          (((b j₀ * k (some i) - b i * k (some j₀) : ℤ)) : ℂ) ^ μ i := by
        intro i hi
        rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hi), add_zero]
      rw [prod_congr rfl h1, Pi.add_apply, Pi.single_eq_same, pow_succ]
      ring
    have hdot : dot (fun j ↦ (k (some j) : ℤ)) w.2 =
        ∑ j ∈ univ.erase j₀, (w.2 j / b j₀) * (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) := by
      have hw' : ∑ j, (b j : ℂ) * w.2 j = 0 := hw
      rw [← add_sum_erase _ _ (mem_univ j₀)] at hw'
      rw [dot, ← add_sum_erase _ _ (mem_univ j₀)]
      have h1 : ∀ j ∈ univ.erase j₀, (w.2 j / b j₀) * (((b j₀ * k (some j) - b j * k (some j₀) : ℤ)) : ℂ) =
          (((k (some j) : ℕ) : ℤ) : ℂ) * w.2 j - ((k (some j₀) : ℂ) / b j₀) * ((b j : ℂ) * w.2 j) := by
        intro j _
        push_cast
        field_simp
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum]
      have h2 : ∑ j ∈ univ.erase j₀, (b j : ℂ) * w.2 j = -((b j₀ : ℂ) * w.2 j₀) := by linear_combination hw'
      rw [h2]
      push_cast
      field_simp
      ring
    rw [hdot, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hprod j hj, smul_eq_mul]
    ring

/-- The span of the derivatives of order `≤ M`. -/
noncomputable def derSpan (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    Submodule ℂ (R ι) :=
  Submodule.span ℂ {p | ∃ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 ∧ μ₀ + ∑ j, μ j ≤ M ∧ p = derQ b j₀ L c μ₀ μ}

lemma op_derSpan {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    op b (derSpan b j₀ L c M) ≤ derSpan b j₀ L c (M + 1) := by
  refine op_le (Submodule.span_mono ?_) fun w hw f hf ↦ ?_
  · rintro _ ⟨μ₀, μ, h1, h2, rfl⟩
    exact ⟨μ₀, μ, h1, by omega, rfl⟩
  · have hle : derSpan b j₀ L c M ≤ (derSpan b j₀ L c (M + 1)).comap (der w).toLinearMap := by
      rw [derSpan, Submodule.span_le]
      rintro _ ⟨μ₀, μ, h1, h2, rfl⟩
      show der w (derQ b j₀ L c μ₀ μ) ∈ derSpan b j₀ L c (M + 1)
      rw [der_derQ hb L c μ₀ μ hw]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, h1, by omega, rfl⟩))
        (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩))
      · rw [Pi.add_apply, h1, Pi.single_eq_of_ne (ne_of_mem_erase hj).symm, add_zero]
      · simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
        omega
    exact hle hf

lemma op_iter_derSpan {b : ι → ℤ} {j₀ : ι} (hb : b j₀ ≠ 0) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (M : ℕ) :
    ∀ N, ∀ U ≤ derSpan b j₀ L c N, (op b)^[M] U ≤ derSpan b j₀ L c (N + M) := by
  induction M with
  | zero => exact fun N U hU ↦ hU
  | succ M ih =>
    intro N U hU
    have h1 := ih (N + 1) (op b U) ((op_mono hU).trans (op_derSpan hb L c N))
    rw [Function.iterate_succ_apply]
    have e : N + 1 + M = N + (M + 1) := by ring
    rwa [e] at h1

/-- The point `(1, ϑ)`. -/
noncomputable def ptOf (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) : G ι :=
  (Multiplicative.ofAdd 1, fun j ↦ Units.mk0 (ϑ j) (h j))

omit [Fintype ι] [DecidableEq ι] in
lemma add_ptOf_pow (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) (x : ℕ) : add (ptOf ϑ h ^ x) = x := by
  rw [add_pow']
  show (x : ℂ) * 1 = x
  rw [mul_one]

/-- `derQ` at `γ^x` is `zeroVal`. -/
lemma ev_derQ (b : ι → ℤ) (j₀ : ι) (L : Option ι → ℕ) (c : (Option ι → ℕ) → ℂ) (μ₀ : ℕ) (μ : ι → ℕ)
    (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) (x : ℕ) :
    ev (ptOf ϑ h ^ x) (derQ b j₀ L c μ₀ μ) = zeroVal b j₀ ϑ L c μ₀ μ x := by
  rw [derQ, map_sum, zeroVal]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fintype.prod_option, none_sub]
  have h1 : pt (ptOf ϑ h ^ x) none = x := add_ptOf_pow ϑ h x
  have h2 : ∀ j, pt (ptOf ϑ h ^ x) (some j) ^
      (expSub k μ₀) (some j) = ϑ j ^ (x * k (some j)) := by
    intro j
    have h3 : pt (ptOf ϑ h ^ x) (some j) = ϑ j ^ x := by
      rw [pt_some]
      show ((Units.mk0 (ϑ j) (h j) ^ x : ℂˣ) : ℂ) = _
      rw [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [h3, pow_mul, expSub_some]
  rw [h1, prod_congr rfl fun j _ ↦ h2 j]
  ring

end Vanishing

section Arithmetic

/-- The character at `γ^x`. -/
lemma chi'_ptOf (ϑ θ : ι → ℂ) (hθ : ∀ j, Complex.exp (θ j) = ϑ j) (h : ∀ j, ϑ j ≠ 0) (l : ι → ℤ) (x : ℕ) :
    (chi' l (ptOf ϑ h ^ x) : ℂ) = Complex.exp (x * dot l θ) := by
  have h1 : (chi' l (ptOf ϑ h) : ℂ) = Complex.exp (dot l θ) := by
    rw [chi'_apply, Units.coe_prod, dot, Complex.exp_sum]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val, Complex.exp_intCast_mul, hθ]
    rfl
  rw [map_pow, Units.val_pow_eq_pow_val, h1, ← Complex.exp_natCast_mul]

lemma dot_ne_zero {θ : ι → ℂ} (hθ : LinearIndependent ℤ θ) {k : ι → ℤ} (h : dot k θ = 0) : k = 0 := by
  funext j
  refine Fintype.linearIndependent_iff.mp hθ k ?_ j
  simp only [zsmul_eq_mul]
  exact h

/-- Distinct cosets, unless there is a collision. -/
lemma not_le_of_no_collision {ν : ℕ} {l : Fin ν → ι → ℤ} {e : Prop} (ϑ : ι → ℂ) (h : ∀ j, ϑ j ≠ 0) {N : ℕ}
    (hcol : ¬ ∃ x, 1 ≤ x ∧ x ≤ N ∧ ¬ e ∧ ∀ i, chi' (l i) (ptOf ϑ h ^ x) = 1) {x x' : ℕ} (hx : x ≤ N)
    (hx' : x' ≤ N) (hne : x ≠ x') : ¬ I (ptOf ϑ h ^ x' • (sub (Set.range l) e : Set (G ι))) ≤
      I (ptOf ϑ h ^ x • (sub (Set.range l) e : Set (G ι))) := by
  intro hle
  set γ := ptOf ϑ h with hγ
  set H := sub (Set.range l) e with hH
  have hpt : γ ^ x ∈ γ ^ x • (H : Set (G ι)) := by
    have := Set.smul_mem_smul_set (a := γ ^ x) H.one_mem
    rwa [smul_eq_mul, mul_one] at this
  have key : ∀ f ∈ I (H : Set (G ι)), ev ((γ ^ x')⁻¹ * γ ^ x) f = 0 := by
    intro f hf
    have h1 : tr (γ ^ x')⁻¹ f ∈ I (γ ^ x' • (H : Set (G ι))) := by
      rw [mem_I_smul, tr_tr, mul_inv_cancel, tr_one]
      exact hf
    have h2 := hle h1 _ hpt
    rwa [ev_tr] at h2
  have hlH : ∀ i, ∀ g ∈ H, chi' (l i) g = 1 := fun i ↦
    chi'_sub_iff.mpr fun w hw ↦ mem_perp.mp hw _ ⟨i, rfl⟩
  have hχ : ∀ i, chi' (l i) (γ ^ x) = chi' (l i) (γ ^ x') := by
    intro i
    have h1 : binom (l i) ∈ I (H : Set (G ι)) := fun g hg ↦
      ev_binom_eq_zero.mpr (hlH i g hg)
    have h2 := ev_binom_eq_zero.mp (key _ h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2
    exact h2.symm
  have hadd : ¬ e := by
    intro he
    have h1 : X none ∈ I (H : Set (G ι)) := fun g hg ↦ by
      rw [ev_X_none]
      exact add_eq_zero he g hg
    have h2 := key _ h1
    rw [ev_X_none] at h2
    have h3 : add ((γ ^ x')⁻¹ * γ ^ x) = -(x' : ℂ) + x := by
      rw [add_mul', ← add_ptOf_pow ϑ h x, ← add_ptOf_pow ϑ h x']
      rfl
    have h4 : -(x' : ℂ) + x = 0 := h3.symm.trans h2
    refine hne ?_
    have h5 : (x : ℂ) = x' := by linear_combination h4
    exact_mod_cast h5
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hcol ⟨x' - x, by omega, by omega, hadd, fun i ↦ ?_⟩
    have h1 : γ ^ x' = γ ^ (x' - x) * γ ^ x := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have h2 := hχ i
    rw [h1, map_mul] at h2
    exact (right_eq_mul.mp h2)
  · refine hcol ⟨x - x', by omega, by omega, hadd, fun i ↦ ?_⟩
    have h1 : γ ^ x = γ ^ (x - x') * γ ^ x' := by rw [← pow_add, Nat.sub_add_cancel hgt.le]
    have h2 := hχ i
    rw [h1, map_mul] at h2
    exact (mul_eq_right.mp h2)

/-- A vector that is not orthogonal to `perp l` is independent of the `l_i`. -/
lemma linearIndependent_cons {ν : ℕ} {l : Fin ν → ι → ℤ} (hl : LinearIndependent ℤ l) {b : ι → ℤ}
    (hb : ¬ ∀ w ∈ perp (Set.range l), dot b w = 0) :
    LinearIndependent ℤ (Fin.cons b l : Fin (ν + 1) → ι → ℤ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have h0 : c 0 = 0 := by
    by_contra hne
    refine hb fun w hw ↦ ?_
    have h1 : c 0 • b ∈ Submodule.span ℤ (Set.range l) := by
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h2 := dot_eq_zero_of_mem_span h1 hw
    rw [smul_dot] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hne)
  rw [h0, zero_smul, zero_add] at hc
  exact fun i ↦ Fin.cases h0 (fun i ↦ Fintype.linearIndependent_iff.mp hl _ hc i) i

/-- The constant. -/
lemma const_le (n ν : ℕ) : (2 * √(n : ℝ) / √Real.pi) ^ ν * Real.Gamma ((ν : ℝ) / 2 + 1) * √(n.choose ν : ℝ) *
    ν.factorial ≤ C192 n ν := by
  have hpi := Real.pi_pos
  have hG : 0 < Real.Gamma ((ν : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h1 : (2 * √(n : ℝ) / √Real.pi) ^ ν ≤ 2 ^ ν * (2 * n / Real.pi) ^ ((ν : ℝ) / 2) := by
    rw [mul_div_assoc, mul_pow, ← Real.sqrt_div' _ hpi.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 : √((n : ℝ) / Real.pi) ^ ν = ((n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [h2]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    gcongr
    linarith
  rw [C192]
  calc (2 * √(n : ℝ) / √Real.pi) ^ ν * Real.Gamma ((ν : ℝ) / 2 + 1) * √(n.choose ν : ℝ) * ν.factorial
      ≤ (2 ^ ν * (2 * n / Real.pi) ^ ((ν : ℝ) / 2)) * Real.Gamma ((ν : ℝ) / 2 + 1) * √(n.choose ν : ℝ) *
        ν.factorial := by gcongr
    _ = _ := by ring

end Arithmetic

set_option maxHeartbeats 1600000 in -- a long case analysis
open Classical in
/-- **[M] Proposition 19.2.** -/
theorem prop192 [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    (b : ι → ℤ) (j₀ : ι) (hb : b j₀ ≠ 0) (ϑ θ : ι → ℂ) (hθ : ∀ j, Complex.exp (θ j) = ϑ j)
    (hθind : LinearIndependent ℤ θ)
    (L : Option ι → ℕ) (Xp Mp : ℕ) (Xs Ms : ℕ → ℕ)
    (hXs : ∀ i < Fintype.card ι, Xs (i + 1) ≤ Xs i)
    (hXsum : ∑ i ∈ range (Fintype.card ι + 1), Xs i ≤ Xp)
    (hMs : ∀ i < Fintype.card ι, Ms (i + 1) ≤ Ms i)
    (hMsum : ∑ i ∈ range (Fintype.card ι + 1), Ms i ≤ Mp)
    (h191 : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, L i <
        (Xs ν + 1) * (Ms ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0)))
    (c : (Option ι → ℕ) → ℂ) (hc : ∃ k ∈ expBox L, c k ≠ 0)
    (h192 : ∀ x ≤ Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 → μ₀ + ∑ j, μ j ≤ Mp →
      zeroVal b j₀ ϑ L c μ₀ μ x = 0)
    (h194 : ‖∑ j, (b j : ℂ) * θ j‖ < 2 * Real.pi / (Xp + 1))
    (h195 : ∀ j, L (some j) < Ms 0 + 1)
    (h196 : Ms (Fintype.card ι) + Fintype.card ι < Fintype.card ι * (Fintype.card ι + 1) * L none)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) :
    ∃ ν, 1 ≤ ν ∧ ν < Fintype.card ι ∧ ∃ Z : Fin ν → ι → ℤ, LinearIndependent ℤ Z ∧
      (∃ q : Fin ν → ℚ, ∀ j, (b j : ℚ) = ∑ i, q i * Z i j) ∧
      ∃ S : Finset ι, S.card = ν ∧
        (((Xs (ν - 1) + 1 : ℕ) : ℝ) * ((Ms (ν - 1) + ν - 1).choose (ν - 1) : ℕ) *
            ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * ∏ j ∈ S, (A j * L (some j)) ∨
        ((Xs ν + 1 : ℕ) : ℝ) * ((Ms ν + ν).choose ν : ℕ) * ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * (ν + 1) * L none * ∏ j ∈ S, (A j * L (some j))) := by
  set n := Fintype.card ι with hndef
  have hϑ : ∀ j, ϑ j ≠ 0 := fun j ↦ by rw [← hθ]; exact Complex.exp_ne_zero _
  have hb0 : b ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
  -- monotonicity
  have hXmono : ∀ i j, i ≤ j → j ≤ n → Xs j ≤ Xs i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hXs j (by omega)).trans (ih (by omega))
  have hMmono : ∀ i j, i ≤ j → j ≤ n → Ms j ≤ Ms i := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (hMs j (by omega)).trans (ih (by omega))
  -- the polynomial
  set P : R ι := derQ b j₀ L c 0 0 with hP
  have hPcoeff : ∀ k ∈ expBox L, P.coeff (Finsupp.equivFunOnFinite.symm k) = c k := by
    intro k hk
    have hexp : ∀ k' : Option ι → ℕ, expSub k' 0 = Finsupp.equivFunOnFinite.symm k' := fun k' ↦ by
      rw [expSub, Finsupp.single_zero, tsub_zero]
    rw [hP, derQ, coeff_sum, sum_eq_single k]
    · rw [coeff_monomial, hexp, ite_eq_left rfl]
      simp
    · intro k' _ hne
      rw [coeff_monomial, hexp, ite_eq_right]
      exact fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h.symm)
    · exact fun h ↦ absurd hk h
  have hP0 : P ≠ 0 := by
    obtain ⟨k, hk, hck⟩ := hc
    intro h0
    have h1 := hPcoeff k hk
    rw [h0] at h1
    exact hck h1.symm
  have hPL : P ∈ box L := by
    refine Submodule.sum_mem _ fun k hk ↦ mem_box.mpr fun m hm i ↦ ?_
    rw [mem_singleton.mp (support_monomial_subset hm)]
    rw [expBox, Fintype.mem_piFinset] at hk
    have h1 := mem_range.mp (hk i)
    rw [expSub_zero]
    omega
  have hvan : ∀ x ≤ ∑ i ∈ range (n + 1), Xs i,
      ∀ f ∈ (op b)^[∑ i ∈ range (n + 1), Ms i] (Submodule.span ℂ {P}), ev (ptOf ϑ hϑ ^ x) f = 0 := by
    intro x hx f hf
    have h1 : Submodule.span ℂ {P} ≤ derSpan b j₀ L c 0 := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, 0, rfl, by simp, rfl⟩
    have h2 := op_iter_derSpan hb L c (∑ i ∈ range (n + 1), Ms i) 0 _ h1 hf
    rw [zero_add] at h2
    have h3 : derSpan b j₀ L c (∑ i ∈ range (n + 1), Ms i) ≤
        (I {ptOf ϑ hϑ ^ x}).restrictScalars ℂ := by
      rw [derSpan, Submodule.span_le]
      rintro _ ⟨μ₀, μ, hμ, hμs, rfl⟩
      show derQ b j₀ L c μ₀ μ ∈ I {ptOf ϑ hϑ ^ x}
      rw [mem_I_singleton, ev_derQ]
      exact h192 x (hx.trans hXsum) μ₀ μ hμ (hμs.trans hMsum)
    exact mem_I_singleton.mp (h3 h2)
  obtain ⟨r, ν, l, e, hr1, hrc, hl, hprim, hmain⟩ := main (ptOf ϑ hϑ) P hP0 L hPL b Xs Ms hvan
  have hcod : codim ν e = ν + if e then 1 else 0 := rfl
  -- the rank
  have hνn : ν ≤ n := by
    have := hl.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    simpa using this
  have hcod1 : 1 ≤ codim ν e := hr1.trans hrc
  have hcodn : codim ν e ≤ n + 1 := by rw [hcod]; split_ifs <;> omega
  obtain ⟨J₁, hJ₁⟩ := exists_minor l hl
  have hdet1 : 1 ≤ (Matrix.det (Matrix.of fun i k ↦ l i (J₁ k))).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hJ₁)
  -- the product over the coordinates `J`, with `Y₀` if `e`
  set SJ : (Fin ν ↪ ι) → Finset (Option ι) := fun J ↦
    (univ.map (J.trans Function.Embedding.some)) ∪ (if e then {none} else ∅) with hSJ
  have hdisj : ∀ J : Fin ν ↪ ι, Disjoint (univ.map (J.trans Function.Embedding.some) : Finset (Option ι))
      (if e then {none} else ∅) := by
    intro J
    rw [Finset.disjoint_left]
    intro o ho ho'
    obtain ⟨k, -, rfl⟩ := mem_map.mp ho
    by_cases hee : e
    · rw [ite_eq_left hee] at ho'
      simp at ho'
    · rw [ite_eq_right hee] at ho'
      simp at ho'
  have hSJcard : ∀ J, (SJ J).card = codim ν e := by
    intro J
    rw [hSJ]
    simp only
    rw [card_union_of_disjoint (hdisj J), card_map, card_univ, Fintype.card_fin, hcod]
    split_ifs <;> simp
  have hSJprod : ∀ J, ∏ i ∈ SJ J, L i = (if e then L none else 1) * ∏ k, L (some (J k)) := by
    intro J
    rw [hSJ]
    simp only
    rw [prod_union (hdisj J), prod_map, mul_comm]
    congr 1
    split_ifs <;> simp
  -- `b` in the saturated lattice
  set bin : Prop := ∀ w ∈ perp (Set.range l), dot b w = 0 with hbin
  by_cases hcol : ∃ x, 1 ≤ x ∧ x ≤ Xs (r - 1) ∧ ¬ e ∧ ∀ i, chi' (l i) (ptOf ϑ hϑ ^ x) = 1
  · -- a collision
    exfalso
    obtain ⟨x, hx1, hxX, he, hχ⟩ := hcol
    have hcodν : codim ν e = ν := by rw [hcod, ite_eq_right he, add_zero]
    have hm : ∀ i, ∃ m : ℤ, (x : ℂ) * dot (l i) θ = m * (2 * Real.pi * Complex.I) := by
      intro i
      refine Complex.exp_eq_one_iff.mp ?_
      rw [← chi'_ptOf ϑ θ hθ hϑ, hχ i, Units.val_one]
    choose m hm using hm
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hm0 : ∀ i, m i ≠ 0 := by
      intro i h0
      have h1 := hm i
      rw [h0, Int.cast_zero, zero_mul] at h1
      have h2 := dot_ne_zero hθind ((mul_eq_zero.mp h1).resolve_left hx0)
      exact hl.ne_zero i h2
    -- `ν = 1`
    have hν1 : ν = 1 := by
      by_contra hne
      have hν2 : 2 ≤ ν := by omega
      set i₀ : Fin ν := ⟨0, by omega⟩ with hi₀
      set i₁ : Fin ν := ⟨1, by omega⟩ with hi₁
      have hne01 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
      have h1 : dot (m i₁ • l i₀ + (-m i₀) • l i₁) θ = 0 := by
        rw [add_dot, smul_dot, smul_dot]
        have h2 := hm i₀
        have h3 := hm i₁
        refine (mul_eq_zero.mp ?_ : (x : ℂ) = 0 ∨ _).resolve_left hx0
        push_cast
        linear_combination (m i₁ : ℂ) * h2 - (m i₀ : ℂ) * h3
      have h2 := dot_ne_zero hθind h1
      have h3 := (LinearIndependent.pair_iff.mp
        (hl.comp ![i₀, i₁] (by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all) |> fun h ↦ by
            have e1 : l ∘ ![i₀, i₁] = ![l i₀, l i₁] := by
              funext a; fin_cases a <;> rfl
            rwa [e1] at h)) _ _ h2
      exact hm0 i₁ h3.1
    subst hν1
    have hr : r = 1 := by rw [hcodν] at hrc; omega
    rw [hr] at hxX hmain
    by_cases hbb : bin
    · -- `b` is a multiple of `l`
      have h1 := hprim b hbb
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h1
      rw [Fin.sum_univ_one] at hq
      have hq0 : q 0 ≠ 0 := fun h ↦ hb0 (by rw [← hq, h, zero_smul])
      have h2 : (x : ℂ) * dot b θ = (q 0 * m 0 : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [← hq, smul_dot]
        push_cast
        linear_combination (q 0 : ℂ) * hm 0
      have h3 : (2 * Real.pi : ℝ) ≤ x * ‖dot b θ‖ := by
        have h4 := congrArg norm h2
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast] at h4
        have h5 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
          simp [abs_of_pos Real.pi_pos]
        rw [h5] at h4
        rw [h4]
        have h6 : (1 : ℝ) ≤ |((q 0 * m 0 : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (mul_ne_zero hq0 (hm0 0))
        nlinarith [Real.pi_pos]
      have hxXp : x ≤ Xp := by
        refine hxX.trans (le_trans ?_ hXsum)
        exact single_le_sum (f := Xs) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
      have h7 : ‖dot b θ‖ < 2 * Real.pi / (Xp + 1) := h194
      rw [lt_div_iff₀ (by positivity)] at h7
      have h8 : (x : ℝ) ≤ Xp := by exact_mod_cast hxXp
      have h9 := norm_nonneg (dot b θ)
      nlinarith
    · -- `b` is transversal
      have hli : LinearIndependent ℤ (Fin.cons b l : Fin 2 → ι → ℤ) := by
        exact linearIndependent_cons hl hbb
      obtain ⟨v, hv1, hv2⟩ := exists_dual l b hli
      have h1 := hmain {0} (by simp) (by
        intro x hx x' hx' hne
        rw [mem_singleton] at hx hx'
        exact absurd (hx.trans hx'.symm) hne) 1 l (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) v hv1 hv2 J₁
      rw [card_singleton, one_mul, hcodν, Nat.choose_one_right, Nat.factorial_one, one_mul, ite_eq_right he,
        one_mul, Fin.prod_univ_one] at h1
      have h2 := h195 (J₁ 0)
      simp only [Nat.sub_self] at h1
      nlinarith
  -- no collision
  have hE : ∀ (s : ℕ) (m : Fin s → ι → ℤ), (∀ i, m i ∈ Submodule.span ℤ (Set.range l)) →
      LinearIndependent ℤ (Fin.cons b m : Fin (s + 1) → ι → ℤ) → ∀ J : Fin ν ↪ ι,
      (Xs (r - 1) + 1) * (Ms (r - 1) + codim s e).choose (codim s e) *
        (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ (codim ν e).factorial * ∏ i ∈ SJ J, L i := by
    intro s m hm hli J
    obtain ⟨v, hv1, hv2⟩ := exists_dual m b hli
    have h1 := hmain (range (Xs (r - 1) + 1)) (fun x hx ↦ Nat.lt_succ_iff.mp (mem_range.mp hx))
      (fun x hx x' hx' hne ↦ not_le_of_no_collision ϑ hϑ hcol (Nat.lt_succ_iff.mp (mem_range.mp hx))
        (Nat.lt_succ_iff.mp (mem_range.mp hx')) hne) s m hm v hv1 hv2 J
    rw [card_range, ← hSJprod] at h1
    exact h1
  by_cases hbb : bin
  swap
  · -- `b` is transversal
    exfalso
    have hli : LinearIndependent ℤ (Fin.cons b l : Fin (ν + 1) → ι → ℤ) := by
      exact linearIndependent_cons hl hbb
    have hνlt : ν + 1 ≤ n := by
      have := hli.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      simpa using this
    have hcodn' : codim ν e ≤ n := by rw [hcod]; split_ifs <;> omega
    have h1 := hE ν l (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) hli J₁
    have h2 := h191 (codim ν e - 1) (by omega) (SJ J₁) (by rw [hSJcard]; omega)
    have e1 : codim ν e - 1 + 1 = codim ν e := by omega
    rw [ite_eq_right (by omega), Nat.sub_zero, Nat.sub_zero, add_assoc, e1] at h2
    have h3 : (Xs (codim ν e - 1) + 1) * (Ms (codim ν e - 1) + codim ν e).choose (codim ν e) ≤
        (Xs (r - 1) + 1) * (Ms (r - 1) + codim ν e).choose (codim ν e) *
          (Matrix.det (Matrix.of fun i k ↦ l i (J₁ k))).natAbs := by
      have h4 := hXmono (r - 1) (codim ν e - 1) (by omega) (by omega)
      have h5 := hMmono (r - 1) (codim ν e - 1) (by omega) (by omega)
      calc (Xs (codim ν e - 1) + 1) * (Ms (codim ν e - 1) + codim ν e).choose (codim ν e)
          ≤ (Xs (r - 1) + 1) * (Ms (r - 1) + codim ν e).choose (codim ν e) :=
            Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega))
        _ ≤ _ := Nat.le_mul_of_pos_right _ hdet1
    omega
  -- `b` lies in the lattice
  have hbspan := hprim b hbb
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hbspan
  obtain ⟨i₀, hi₀⟩ : ∃ i, q i ≠ 0 := by
    by_contra! hcon
    refine hb0 ?_
    rw [← hq]
    exact sum_eq_zero fun i _ ↦ by rw [hcon i, zero_smul]
  have hν1 : 1 ≤ ν := by
    have := i₀.2
    omega
  obtain ⟨s, rfl⟩ : ∃ s, ν = s + 1 := ⟨ν - 1, by omega⟩
  have hli : LinearIndependent ℤ (Fin.cons b (fun i ↦ l (i₀.succAbove i)) : Fin (s + 1) → ι → ℤ) := by
    rw [Fintype.linearIndependent_iff]
    intro c' hc'
    rw [Fin.sum_univ_succ] at hc'
    simp only [Fin.cons_zero, Fin.cons_succ] at hc'
    rw [← hq, Fin.sum_univ_succAbove _ i₀, smul_add, smul_sum, add_assoc, ← sum_add_distrib] at hc'
    have h1 : ∑ i, (i₀.insertNth (α := fun _ ↦ ℤ) (c' 0 * q i₀)
        (fun i ↦ c' 0 * q (i₀.succAbove i) + c' i.succ) i) • l i = 0 := by
      rw [Fin.sum_univ_succAbove _ i₀, Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove, add_smul, mul_smul]
      exact hc'
    have h2 := Fintype.linearIndependent_iff.mp hl _ h1
    have h3 := h2 i₀
    rw [Fin.insertNth_apply_same] at h3
    have h4 : c' 0 = 0 := (mul_eq_zero.mp h3).resolve_right hi₀
    intro i
    refine Fin.cases h4 (fun i ↦ ?_) i
    have h5 := h2 (i₀.succAbove i)
    rw [Fin.insertNth_apply_succAbove, h4, zero_mul, zero_add] at h5
    exact h5
  have hE' := hE s (fun i ↦ l (i₀.succAbove i)) (fun i ↦ Submodule.subset_span ⟨_, rfl⟩) hli
  have hcods : codim s e = codim (s + 1) e - 1 := by
    show (s + if e then 1 else 0) = (s + 1 + if e then 1 else 0) - 1
    omega
  rw [hcods] at hE'
  set r' := codim (s + 1) e with hr'
  have hXr := hXmono (r - 1) (r' - 1) (by omega) (by omega)
  have hMr := hMmono (r - 1) (r' - 1) (by omega) (by omega)
  -- the inequality with the indices of `r'`
  have hE'' : ∀ J : Fin (s + 1) ↪ ι, (Xs (r' - 1) + 1) * (Ms (r' - 1) + (r' - 1)).choose (r' - 1) *
      (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤ r'.factorial * ∏ i ∈ SJ J, L i := by
    intro J
    refine le_trans ?_ (hE' J)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega)))
  by_cases hfull : r' = n + 1
  · -- the trivial subgroup
    exfalso
    have h1 := hE'' J₁
    have h2 := h191 n le_rfl (SJ J₁) (by rw [hSJcard]; exact hfull)
    rw [ite_eq_left rfl] at h2
    have e1 : Ms n + n + 1 - 1 = Ms n + n := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2] at h2
    rw [hfull, e2] at h1
    have h3 : (Xs n + 1) * (Ms n + n).choose n ≤ (Xs n + 1) * (Ms n + n).choose n *
        (Matrix.det (Matrix.of fun i k ↦ l i (J₁ k))).natAbs := Nat.le_mul_of_pos_right _ hdet1
    omega
  by_cases hνn' : s + 1 = n
  · -- finite index in the torus
    exfalso
    have he : ¬ e := by
      intro he
      refine hfull ?_
      rw [hcod, ite_eq_left he, hνn']
    have hr'n : r' = n := by rw [hcod, ite_eq_right he, add_zero, hνn']
    have h1 := hE'' J₁
    rw [hr'n] at h1
    -- the full product
    have hcardS : (insert none (SJ J₁)).card = n + 1 := by
      rw [card_insert_of_notMem, hSJcard, hr'n]
      rw [hSJ]
      simp [he]
    have h2 := h191 n le_rfl (insert none (SJ J₁)) hcardS
    rw [ite_eq_left rfl, prod_insert (by rw [hSJ]; simp [he])] at h2
    have e1 : Ms n + n + 1 - 1 = Ms n + n := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2] at h2
    set Pr := ∏ i ∈ SJ J₁, L i with hPr
    set Cn := (Ms n + (n - 1)).choose (n - 1) with hCn
    have hchoose : (Ms n + n).choose n * n = (Ms n + n) * Cn := by
      have h3 := Nat.add_one_mul_choose_eq (Ms n + (n - 1)) (n - 1)
      have e3 : Ms n + (n - 1) + 1 = Ms n + n := by omega
      have e4 : n - 1 + 1 = n := by omega
      rw [e3, e4] at h3
      exact h3.symm
    have hXn := hXmono (n - 1) n (by omega) le_rfl
    have hMn := hMmono (n - 1) n (by omega) le_rfl
    have h4 : (Xs n + 1) * Cn ≤ n.factorial * Pr := by
      refine le_trans ?_ h1
      calc (Xs n + 1) * Cn ≤ (Xs (n - 1) + 1) * (Ms (n - 1) + (n - 1)).choose (n - 1) :=
            Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega))
        _ ≤ _ := Nat.le_mul_of_pos_right _ hdet1
    have h5 : (n + 1).factorial * (L none * Pr) * n < (Xs n + 1) * ((Ms n + n) * Cn) := by
      have h6 := Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < n)
      rw [mul_assoc (Xs n + 1), hchoose] at h6
      exact h6
    have h6 : (Xs n + 1) * ((Ms n + n) * Cn) ≤ (Xs n + 1) * ((n * (n + 1) * L none) * Cn) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h196.le)
    have h7 : (Xs n + 1) * ((n * (n + 1) * L none) * Cn) ≤ n * (n + 1) * L none * (n.factorial * Pr) := by
      calc (Xs n + 1) * ((n * (n + 1) * L none) * Cn) = n * (n + 1) * L none * ((Xs n + 1) * Cn) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h4
    have h8 : (n + 1).factorial * (L none * Pr) * n = n * (n + 1) * L none * (n.factorial * Pr) := by
      rw [Nat.factorial_succ]
      ring
    omega
  -- the main case
  have hνlt : s + 1 < n := by omega
  have hne : Nonempty (Fin (s + 1) ↪ ι) := ⟨J₁⟩
  -- the largest weighted minor
  set F : (Fin (s + 1) ↪ ι) → ℝ := fun J ↦
    |((Matrix.det (Matrix.of fun i k ↦ l i (J k)) : ℤ) : ℝ)| * ∏ k, A (J k) with hF
  obtain ⟨J₀, hJ₀⟩ := Finite.exists_max F
  obtain ⟨Z, hZ, hZspan, hZprod⟩ := ZeroShort.exists_short (by omega) A hA l hl hJ₀
  refine ⟨s + 1, by omega, hνlt, Z, hZ, ?_, univ.map J₀, by rw [card_map, card_univ, Fintype.card_fin], ?_⟩
  · -- `b` is a rational combination of the `Z_i`
    have hdep : ¬ LinearIndependent ℤ (Fin.cons b Z : Fin (s + 1 + 1) → ι → ℤ) := by
      intro h
      set N := Submodule.span ℤ (Set.range l) with hN
      have hmem : ∀ i, (Fin.cons b Z : Fin (s + 1 + 1) → ι → ℤ) i ∈ N := fun i ↦
        Fin.cases hbspan (fun i ↦ hZspan i) i
      have h1 : LinearIndependent ℤ fun i ↦ (⟨_, hmem i⟩ : N) :=
        LinearIndependent.of_comp N.subtype h
      have h2 := h1.fintype_card_le_finrank
      rw [finrank_span_eq_card hl, Fintype.card_fin, Fintype.card_fin] at h2
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨c', hc', i, hi⟩ := hdep
    rw [Fin.sum_univ_succ] at hc'
    simp only [Fin.cons_zero, Fin.cons_succ] at hc'
    have hc0 : c' 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hc'
      have h1 := Fintype.linearIndependent_iff.mp hZ _ hc'
      exact hi (Fin.cases h0 (fun i ↦ h1 i) i)
    refine ⟨fun i ↦ -(c' i.succ : ℚ) / c' 0, fun j ↦ ?_⟩
    have h1 := congrFun hc' j
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply] at h1
    have hcQ : (c' 0 : ℚ) ≠ 0 := by exact_mod_cast hc0
    have h2 : (c' 0 : ℚ) * b j + ∑ i, (c' (Fin.succ i) : ℚ) * Z i j = 0 := by exact_mod_cast h1
    have h3 : ∑ i : Fin (s + 1), -(c' i.succ : ℚ) / c' 0 * Z i j =
        -(∑ i, (c' (Fin.succ i) : ℚ) * Z i j) / c' 0 := by
      rw [neg_div, sum_div, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [h3, eq_div_iff hcQ]
    linear_combination h2
  · have h1 := hE'' J₀
    have hcast : (((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k))).natAbs : ℕ) : ℝ) =
        |((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k)) : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hprodS : ∏ j ∈ univ.map J₀, (A j * L (some j)) = (∏ k, A (J₀ k)) * ∏ k, (L (some (J₀ k)) : ℝ) := by
      rw [prod_map, prod_mul_distrib]
    have hAJ : 0 < ∏ k, A (J₀ k) := prod_pos fun k _ ↦ hA _
    have hconst := const_le n (s + 1)
    set K := (2 * √(n : ℝ) / √Real.pi) ^ (s + 1) * Real.Gamma (((s + 1 : ℕ) : ℝ) / 2 + 1) *
      √((n.choose (s + 1) : ℕ) : ℝ) with hK
    have hK0 : 0 ≤ K := by
      have : 0 < Real.Gamma (((s + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    set Pz := ∏ i, ∑ j, A j * |(Z i j : ℝ)| with hPz
    have hLp : (0 : ℝ) ≤ ∏ k, (L (some (J₀ k)) : ℝ) := prod_nonneg fun k _ ↦ Nat.cast_nonneg _
    by_cases he : e
    · right
      have hr'e : r' = s + 1 + 1 := by rw [hcod, ite_eq_left he]
      rw [hr'e, Nat.add_sub_cancel, hSJprod, ite_eq_left he] at h1
      have h2 : ((Xs (s + 1) + 1 : ℕ) : ℝ) * ((Ms (s + 1) + (s + 1)).choose (s + 1) : ℕ) *
          |((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k)) : ℤ) : ℝ)| ≤
          ((s + 1 + 1).factorial : ℝ) * (L none * ∏ k, (L (some (J₀ k)) : ℝ)) := by
        rw [← hcast]
        exact_mod_cast h1
      rw [hprodS]
      set W := ((Xs (s + 1) + 1 : ℕ) : ℝ) * ((Ms (s + 1) + (s + 1)).choose (s + 1) : ℕ) with hW
      have hW0 : 0 ≤ W := by positivity
      calc W * Pz ≤ W * (K * F J₀) := mul_le_mul_of_nonneg_left hZprod hW0
        _ = K * (∏ k, A (J₀ k)) * (W * |((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k)) : ℤ) : ℝ)|) := by
            rw [hF]; ring
        _ ≤ K * (∏ k, A (J₀ k)) * (((s + 1 + 1).factorial : ℝ) * (L none * ∏ k, (L (some (J₀ k)) : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hAJ.le)
        _ = (K * (s + 1).factorial) * (((s + 1 : ℕ) : ℝ) + 1) * L none *
              ((∏ k, A (J₀ k)) * ∏ k, (L (some (J₀ k)) : ℝ)) := by
            rw [Nat.factorial_succ (s + 1)]
            push_cast
            ring
        _ ≤ C192 n (s + 1) * (((s + 1 : ℕ) : ℝ) + 1) * L none *
              ((∏ k, A (J₀ k)) * ∏ k, (L (some (J₀ k)) : ℝ)) := by
            gcongr
    · left
      have hr'e : r' = s + 1 := by rw [hcod, ite_eq_right he, add_zero]
      rw [hr'e, hSJprod, ite_eq_right he, one_mul] at h1
      have e1 : Ms (s + 1 - 1) + (s + 1) - 1 = Ms (s + 1 - 1) + (s + 1 - 1) := by omega
      rw [e1]
      have h2 : ((Xs (s + 1 - 1) + 1 : ℕ) : ℝ) * ((Ms (s + 1 - 1) + (s + 1 - 1)).choose (s + 1 - 1) : ℕ) *
          |((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k)) : ℤ) : ℝ)| ≤
          ((s + 1).factorial : ℝ) * ∏ k, (L (some (J₀ k)) : ℝ) := by
        rw [← hcast]
        exact_mod_cast h1
      rw [hprodS]
      set W := ((Xs (s + 1 - 1) + 1 : ℕ) : ℝ) * ((Ms (s + 1 - 1) + (s + 1 - 1)).choose (s + 1 - 1) : ℕ) with hW
      have hW0 : 0 ≤ W := by positivity
      calc W * Pz ≤ W * (K * F J₀) := mul_le_mul_of_nonneg_left hZprod hW0
        _ = K * (∏ k, A (J₀ k)) * (W * |((Matrix.det (Matrix.of fun i k ↦ l i (J₀ k)) : ℤ) : ℝ)|) := by
            rw [hF]; ring
        _ ≤ K * (∏ k, A (J₀ k)) * (((s + 1).factorial : ℝ) * ∏ k, (L (some (J₀ k)) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hAJ.le)
        _ = (K * (s + 1).factorial) * ((∏ k, A (J₀ k)) * ∏ k, (L (some (J₀ k)) : ℝ)) := by ring
        _ ≤ C192 n (s + 1) * ((∏ k, A (J₀ k)) * ∏ k, (L (some (J₀ k)) : ℝ)) := by
            gcongr

end Matveev.Zero
