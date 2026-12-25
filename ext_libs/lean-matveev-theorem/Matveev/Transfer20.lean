module

public import Matveev.SmallOmega
public import Matveev.Cited.MatveevProp192
set_option linter.unusedSectionVars false

/-!
# From `Φ_S` to the hypothesis (19.2) of Prop. 19.2 ([M] §20)

Blueprint M6c7e1. (17.1) at `(S, n)` says that `Φ_S(x, m)` vanishes for `x ∈ 𝒳_{S,n}` and
`‖m‖ ≤ M_{S,n}`. Prop. 19.2 (`matveev_prop192`) wants the values `zeroVal` of the derivatives of a
polynomial `P(Y₀, Y)` at `(x, ϑ^x)`, `x = 0, …, X'`, with powers `(b_{j₀}k_j − b_jk_{j₀})^{μ_j}`
in place of binomials. The steps:
* the derivatives of `P` in `Y₀` as coefficient sums (`eval_iterate_derivative_eq_sum`), and the
  node shift `x = x' − t₀` (`iterate_derivative_comp_sub`);
* Lemma 3.1 (`lemma31_vanish_prod`) for the binomials;
* the exponents `K(l) = k(l) − c` in the box `[0, L'_j]`.
-/

@[expose] public section

open Polynomial Finset

namespace Matveev

section Poly

variable {R : Type*} [CommRing R]

/-- `(∂^μ P)(x) = Σ_{k₀ ≤ d} P_{k₀} k₀(k₀ − 1)⋯(k₀ − μ + 1) x^{k₀ − μ}` for `deg P ≤ d`. -/
lemma eval_iterate_derivative_eq_sum (P : R[X]) {d : ℕ} (hP : P.natDegree ≤ d) (μ : ℕ) (x : R) :
    (derivative^[μ] P).eval x =
      ∑ k₀ ∈ range (d + 1), P.coeff k₀ * (k₀.descFactorial μ : R) * x ^ (k₀ - μ) := by
  conv_lhs => rw [as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)]
  rw [iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun k₀ _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_smul,
    eval_mul, eval_C, eval_smul, eval_pow, eval_X, smul_eq_mul]
  ring

/-- The derivatives commute with the shift `Y₀ ↦ Y₀ − t`. -/
lemma iterate_derivative_comp_sub (Q : R[X]) (t : R) (μ : ℕ) :
    derivative^[μ] (Q.comp (X - C t)) = (derivative^[μ] Q).comp (X - C t) := by
  induction μ generalizing Q with
  | zero => rfl
  | succ μ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp,
      derivative_X_sub_C, one_mul, ih]

end Poly

section Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients of `P = Σ_t Q_t(Y₀) Y^{E(t)}` (`E` injective). -/
noncomputable def famCoeff {T : Type*} (E : T → ι → ℕ) (Q : T → ℂ[X]) (k : Option ι → ℕ) : ℂ := by
  classical
  exact if h : ∃ t, E t = fun j ↦ k (some j) then (Q h.choose).coeff (k none) else 0

/-- The exponent vector `(k₀, E(t))`. -/
def joinExp {T : Type*} (E : T → ι → ℕ) (t : T) (k₀ : ℕ) : Option ι → ℕ :=
  fun o ↦ o.elim k₀ (E t)

lemma famCoeff_join {T : Type*} (E : T → ι → ℕ) (hE : Function.Injective E) (Q : T → ℂ[X])
    (t : T) (k₀ : ℕ) : famCoeff E Q (joinExp E t k₀) = (Q t).coeff k₀ := by
  classical
  have h : ∃ t', E t' = fun j ↦ joinExp E t k₀ (some j) := ⟨t, rfl⟩
  unfold famCoeff
  rw [dite_eq_left h]
  have : h.choose = t := hE h.choose_spec
  rw [this]; rfl

/-- **`zeroVal` for `P = Σ_t Q_t(Y₀) Y^{E(t)}`.** -/
theorem zeroVal_family {T : Type*} [Fintype T] (b : ι → ℤ) (j₀ : ι) (ϑ : ι → ℂ)
    (L : Option ι → ℕ) (E : T → ι → ℕ) (hE : Function.Injective E) (Q : T → ℂ[X])
    (hQ : ∀ t, (Q t).natDegree ≤ L none) (hEL : ∀ t j, E t j ≤ L (some j))
    (μ₀ : ℕ) (μ : ι → ℕ) (x : ℕ) :
    zeroVal b j₀ ϑ L (famCoeff E Q) μ₀ μ x = ∑ t, (derivative^[μ₀] (Q t)).eval (x : ℂ) *
      (∏ j ∈ univ.erase j₀, (((b j₀ * E t j - b j * E t j₀ : ℤ)) : ℂ) ^ μ j) *
      ∏ j, ϑ j ^ (x * E t j) := by
  classical
  set g : T × ℕ → (Option ι → ℕ) := fun p ↦ joinExp E p.1 p.2 with hg
  have hginj : Function.Injective g := by
    intro p q hpq
    have h1 : p.2 = q.2 := congrFun hpq none
    have h2 : E p.1 = E q.1 := funext fun j ↦ congrFun hpq (some j)
    exact Prod.ext (hE h2) h1
  set S' := (univ ×ˢ range (L none + 1)).image g with hS'
  have hsub : S' ⊆ expBox L := by
    intro k hk
    obtain ⟨⟨t, k₀⟩, hp, rfl⟩ := mem_image.mp hk
    rw [mem_product] at hp
    simp only [expBox, Fintype.mem_piFinset, mem_range]
    intro o
    cases o with
    | none => exact mem_range.mp hp.2
    | some j => exact Nat.lt_succ_of_le (hEL t j)
  unfold zeroVal
  rw [← sum_subset hsub]
  · rw [sum_image fun p _ q _ h ↦ hginj h, sum_product]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [eval_iterate_derivative_eq_sum (Q t) (hQ t), sum_mul, sum_mul]
    refine sum_congr rfl fun k₀ _ ↦ ?_
    simp only [hg, famCoeff_join E hE Q t k₀]
    rfl
  · intro k hk hkS
    have hc : famCoeff E Q k = 0 := by
      unfold famCoeff
      split_ifs with h
      · exfalso
        apply hkS
        obtain ⟨t, ht⟩ := h
        refine mem_image.mpr ⟨(t, k none), ?_, ?_⟩
        · rw [mem_product]
          refine ⟨mem_univ _, ?_⟩
          simp only [expBox, Fintype.mem_piFinset] at hk
          exact hk none
        · funext o
          cases o with
          | none => rfl
          | some j => exact congrFun ht j
      · rfl
    rw [hc]; ring

/-- `P ≠ 0` if some `Q_t ≠ 0`. -/
lemma famCoeff_ne_zero {T : Type*} (L : Option ι → ℕ) (E : T → ι → ℕ)
    (hE : Function.Injective E) (Q : T → ℂ[X]) (hQ : ∀ t, (Q t).natDegree ≤ L none)
    (hEL : ∀ t j, E t j ≤ L (some j)) (h : ∃ t, Q t ≠ 0) :
    ∃ k ∈ expBox L, famCoeff E Q k ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Q t).coeff k₀ ≠ 0 := by
    by_contra hc; push Not at hc; exact ht (by ext k; simpa using hc k)
  have hk₀L : k₀ ≤ L none := (le_natDegree_of_ne_zero hk₀).trans (hQ t)
  refine ⟨joinExp E t k₀, ?_, by rw [famCoeff_join E hE Q t k₀]; exact hk₀⟩
  simp only [expBox, Fintype.mem_piFinset, mem_range]
  intro o
  cases o with
  | none => exact Nat.lt_succ_of_le hk₀L
  | some j => exact Nat.lt_succ_of_le (hEL t j)

end Family

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

/-- The `l ∈ 𝓛₀` with `2^{−S}l ∈ L_S`. -/
def Lcls : Type _ := {l : {l // l ∈ A.L₀} // A.inLs A.P.S l}

noncomputable instance : Fintype A.Lcls := by
  classical exact Subtype.fintype _

/-- `k(l) = N(2^{−S}l − w_S) ∈ ℤⁿ`. -/
noncomputable def kS (l : A.Lcls) : ι → ℤ :=
  kInt (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) l.2 A.hN

/-- `r = [N 2^{−S}v₀]`. -/
noncomputable def rS (j : ι) : ℤ :=
  round (((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j)

/-- `θ_j = ℓ_j/N`. -/
noncomputable def theta (j : ι) : ℂ := A.ℓ j / ((intLattice ι).relIndex A.lat : ℂ)

/-- `k(l) = Nλ + r`. -/
lemma kS_eq (l : A.Lcls) (j : ι) :
    (A.kS l j : ℝ) = (intLattice ι).relIndex A.lat * A.lam A.P.S l.1 j + A.rS j := by
  have h := kInt_spec (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀)
    l.2 A.hN j
  have hN0 : ((intLattice ι).relIndex A.lat : ℝ) ≠ 0 := by exact_mod_cast A.hN
  unfold kS rS
  rw [← h]
  unfold shift lam
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- `λ·ℓ = Σ_j (k_j − r_j)θ_j`. -/
lemma dot_lam_eq (l : A.Lcls) :
    A.dot (A.lam A.P.S l.1) = ∑ j, ((A.kS l j - A.rS j : ℤ) : ℂ) * A.theta j := by
  have hN0 : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
  unfold dot theta
  refine sum_congr rfl fun j _ ↦ ?_
  have h := A.kS_eq l j
  have : (A.lam A.P.S l.1 j : ℂ) =
      ((A.kS l j - A.rS j : ℤ) : ℂ) / ((intLattice ι).relIndex A.lat : ℂ) := by
    rw [eq_div_iff hN0]
    have : ((A.kS l j - A.rS j : ℤ) : ℝ) = (intLattice ι).relIndex A.lat * A.lam A.P.S l.1 j := by
      push_cast; linarith
    exact_mod_cast (by rw [this]; ring : ((A.lam A.P.S l.1 j : ℝ) *
      ((intLattice ι).relIndex A.lat : ℝ) : ℝ) = ((A.kS l j - A.rS j : ℤ) : ℝ))
  rw [this]
  ring

/-- `l ↦ k(l)` is injective. -/
lemma kS_injective : Function.Injective A.kS := by
  intro l l' h
  have hN0 : ((intLattice ι).relIndex A.lat : ℝ) ≠ 0 := by exact_mod_cast A.hN
  have hlam : A.lam A.P.S l.1 = A.lam A.P.S l'.1 := by
    funext j
    have h1 := A.kS_eq l j
    have h2 := A.kS_eq l' j
    rw [congrFun h j] at h1
    have := h1.symm.trans h2
    have h3 : ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l.1 j =
        ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l'.1 j := by linarith
    exact mul_left_cancel₀ hN0 h3
  have h2S : ((2 : ℝ) ^ A.P.S)⁻¹ ≠ 0 := by positivity
  have e : ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1 = ((2 : ℝ) ^ A.P.S)⁻¹ • l'.1.1 := by
    have := hlam; unfold lam at this; exact sub_left_injective this
  exact Subtype.ext (Subtype.ext (smul_right_injective _ h2S e))

/-- **Lemma 3.1 applied to (17.1)**: if `Φ_s(x, m') = 0` for all `‖m'‖ ≤ M`, then for polynomials
`r_j` (`j ≠ j₀`) with `m₀ + Σ deg r_j ≤ M`, `Σ_u coefT_u ∏_j r_j(χ̃_j(λ_u)) = 0`. -/
theorem power_vanish (s : ℕ) (x : ℤ) (M : ℕ)
    (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0) (m : ι → ℕ)
    (r : A.Jdx → ℂ[X]) (d : A.Jdx → ℕ) (hr : ∀ j, (r j).natDegree ≤ d j)
    (hd : m A.j₀ + ∑ j, d j ≤ M) :
    ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (r j).eval (A.yv s u j) = 0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval (N * (A.yv s u j - A.wv s j)) =
        0 := by
    intro mt hmt'
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; omega
    have h0 := congrArg A.σ (hΦ m' hm')
    rw [map_zero, sigma_phiS] at h0
    rw [← h0]
    unfold strue
    refine sum_congr rfl fun u _ ↦ ?_
    have hq : A.qpol m' u = A.qpol m u := by unfold qpol; rw [hj]
    have hc : A.coefT s m' (x : ℂ) u = A.coefT s m x u := by
      unfold coefT; rw [hq, hj]
    rw [term_eq]
    have := A.Kc_mul_eq s m' (x : ℂ) u 1
    rw [hq, mul_one, mul_one, hc] at this
    rw [← mul_assoc, hq, this]
    refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  exact lemma31_vanish_prod hN (A.wv s) (A.coefT s m x) (A.yv s) (M - m A.j₀) hbin r d hr
    (by omega)

/-- The offset `lo_j = ⌈N(−2^{−S}L/(2a_j) − w_j)⌉`. -/
noncomputable def loS (a : ι → ℝ) (j : ι) : ℤ :=
  ⌈((intLattice ι).relIndex A.lat : ℝ) * (-(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) -
    shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j)⌉

/-- The exponents `K(l) = k(l) − lo`. -/
noncomputable def KS (a : ι → ℝ) (l : A.Lcls) (j : ι) : ℤ := A.kS l j - A.loS a j

/-- The box `L'₀ = L₀`, `L'_j = ⌊2^{−S}NL/a_j⌋`. -/
noncomputable def Lp (a : ι → ℝ) : Option ι → ℕ := fun o ↦ o.elim A.P.L0 fun j ↦
  ⌊((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j))⌋₊

/-- The exponents as natural numbers. -/
noncomputable def ES (a : ι → ℝ) (l : A.Lcls) (j : ι) : ℕ := (A.KS a l j).toNat

/-- `ϑ_j = e^{θ_j}`. -/
noncomputable def vth (j : ι) : ℂ := Complex.exp (A.theta j)

/-- The node shift `t₀ = 2ⁿX_S`. -/
noncomputable def t0 : ℕ := 2 ^ A.P.n * A.P.X A.P.S

/-- `Q_l(Y₀) = Σ_{l₀} σ(p(l₀, l))Δ(Y₀, l₀, H)`. -/
noncomputable def Qp (l : A.Lcls) : ℂ[X] :=
  ∑ l₀ : Fin (A.P.L0 + 1), C (A.σ (A.p (l₀, l.1))) * genBinom ℂ A.P.H l₀

/-- The shifted polynomials `ϑ^{−t₀K} Q_l(Y₀ − t₀)` of `P`. -/
noncomputable def Qsh (a : ι → ℝ) (l : A.Lcls) : ℂ[X] :=
  C (Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j))) *
    (A.Qp l).comp (X - C (A.t0 : ℂ))

variable {A} {a : ι → ℝ}

lemma Hyp.KS_bounds (hA : A.Hyp a) (l : A.Lcls) (j : ι) :
    0 ≤ A.KS a l j ∧ (A.KS a l j : ℝ) ≤
      ((intLattice ι).relIndex A.lat : ℝ) * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) := by
  set N : ℝ := ((intLattice ι).relIndex A.lat : ℝ)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero A.hN)
  set w := shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀) j
  have hk := kInt_spec (l := ((2 : ℝ) ^ A.P.S)⁻¹ • l.1.1) (v₀ := ((2 : ℝ) ^ A.P.S)⁻¹ • A.v₀)
    l.2 A.hN j
  have hb := hA.hbox l.1.1 l.1.2 j
  have hlj := abs_le.mp hb
  have h2 : 0 < ((2 : ℝ) ^ A.P.S)⁻¹ := by positivity
  set lr := N * (-(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) - w) with hlr
  have hkr : lr ≤ (A.kS l j : ℝ) := by
    unfold kS; rw [← hk]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hlr]
    have : -(((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j))) ≤ ((2 : ℝ) ^ A.P.S)⁻¹ * l.1.1 j := by
      have := mul_le_mul_of_nonneg_left hlj.1 h2.le; linarith
    nlinarith
  have hlo1 : (A.loS a j : ℝ) < lr + 1 := Int.ceil_lt_add_one lr
  have hlo2 : lr ≤ A.loS a j := Int.le_ceil lr
  constructor
  · have : A.loS a j ≤ A.kS l j := Int.ceil_le.mpr hkr
    unfold KS; omega
  · unfold KS
    push_cast
    have hku : (A.kS l j : ℝ) ≤ N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) - w) := by
      unfold kS; rw [← hk]
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ((2 : ℝ) ^ A.P.S)⁻¹ * l.1.1 j ≤ ((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) :=
        mul_le_mul_of_nonneg_left hlj.2 h2.le
      nlinarith
    have e : N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / a j)) =
        N * (((2 : ℝ) ^ A.P.S)⁻¹ * (A.P.L / (2 * a j)) - w) - lr := by
      rw [hlr]; have := hA.ha j; field_simp; ring
    rw [e]; linarith

lemma Hyp.ES_le (hA : A.Hyp a) (l : A.Lcls) (j : ι) : A.ES a l j ≤ A.Lp a (some j) := by
  obtain ⟨h0, h1⟩ := hA.KS_bounds l j
  unfold ES Lp
  simp only [Option.elim]
  apply Nat.le_floor
  have e : ((A.KS a l j).toNat : ℝ) = (A.KS a l j : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [e]; exact h1

lemma Hyp.ES_cast (hA : A.Hyp a) (l : A.Lcls) (j : ι) : ((A.ES a l j : ℕ) : ℤ) = A.KS a l j :=
  Int.toNat_of_nonneg (hA.KS_bounds l j).1

lemma Hyp.ES_injective (hA : A.Hyp a) : Function.Injective (A.ES a) := by
  intro l l' h
  apply A.kS_injective
  funext j
  have h1 := hA.ES_cast l j
  have h2 := hA.ES_cast l' j
  rw [congrFun h j] at h1
  have : A.KS a l j = A.KS a l' j := h1.symm.trans h2
  unfold KS at this; omega

lemma natDegree_Qp_le (l : A.Lcls) : (A.Qp l).natDegree ≤ A.P.L0 := by
  unfold Qp
  refine natDegree_sum_le_of_forall_le _ _ fun l₀ _ ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_genBinom_le ℂ _ _).trans (Nat.lt_succ_iff.mp l₀.2)

lemma natDegree_Qsh_le (l : A.Lcls) : (A.Qsh a l).natDegree ≤ A.P.L0 := by
  unfold Qsh
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  exact natDegree_Qp_le l

/-- `(∂^μ Q)(x) = μ!·(hasse_μ Q)(x)`. -/
lemma eval_iterate_derivative_eq_hasse (Q : ℂ[X]) (μ : ℕ) (x : ℂ) :
    (derivative^[μ] Q).eval x = μ.factorial * (hasseDeriv μ Q).eval x := by
  have e := congrFun (factorial_smul_hasseDeriv (R := ℂ) (k := μ)) Q
  rw [← e]
  simp [nsmul_eq_mul]

/-- **`zeroVal` of the shifted family** (`x = x' − t₀`). -/
lemma Hyp.zeroVal_eq (hA : A.Hyp a) (μ₀ : ℕ) (μ : ι → ℕ) (x' : ℕ) :
    zeroVal A.b A.j₀ A.vth (A.Lp a) (famCoeff (A.ES a) (A.Qsh a)) μ₀ μ x' =
      μ₀.factorial * ∑ l : A.Lcls,
        Complex.exp (((x' : ℂ) - A.t0) * ∑ j, (A.KS a l j : ℂ) * A.theta j) *
        (hasseDeriv μ₀ (A.Qp l)).eval ((x' : ℂ) - A.t0) *
        ∏ j ∈ univ.erase A.j₀, (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j := by
  rw [zeroVal_family A.b A.j₀ A.vth (A.Lp a) (A.ES a) hA.ES_injective (A.Qsh a)
    (fun l ↦ natDegree_Qsh_le l) (fun l j ↦ hA.ES_le l j), mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hder : (derivative^[μ₀] (A.Qsh a l)).eval (x' : ℂ) =
      Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j)) *
        (μ₀.factorial * (hasseDeriv μ₀ (A.Qp l)).eval ((x' : ℂ) - A.t0)) := by
    unfold Qsh
    rw [iterate_derivative_C_mul, iterate_derivative_comp_sub, eval_mul, eval_C, eval_comp]
    simp only [eval_sub, eval_X, eval_C]
    rw [eval_iterate_derivative_eq_hasse]
  have hprod : ∏ j ∈ univ.erase A.j₀,
      (((A.b A.j₀ * (A.ES a l j : ℤ) - A.b j * (A.ES a l A.j₀ : ℤ) : ℤ)) : ℂ) ^ μ j =
      ∏ j ∈ univ.erase A.j₀, (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [hA.ES_cast l j, hA.ES_cast l A.j₀]
  have hvth : ∏ j, A.vth j ^ (x' * A.ES a l j) =
      Complex.exp ((x' : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) := by
    unfold vth
    simp_rw [← Complex.exp_natCast_mul]
    rw [← Complex.exp_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have : ((x' * A.ES a l j : ℕ) : ℂ) = (x' : ℂ) * (A.KS a l j : ℂ) := by
      have h' : ((A.ES a l j : ℕ) : ℂ) = ((A.KS a l j : ℤ) : ℂ) := by
        exact_mod_cast hA.ES_cast l j
      push_cast; rw [h']
    rw [this]; ring
  rw [hder, hprod, hvth]
  have hexp : Complex.exp (-((A.t0 : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j)) *
      Complex.exp ((x' : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) =
      Complex.exp (((x' : ℂ) - A.t0) * ∑ j, (A.KS a l j : ℂ) * A.theta j) := by
    rw [← Complex.exp_add]; ring_nf
  rw [← hexp]
  ring

/-- `(hasse_μ Q_l)(x) = Σ_{l₀} σ(p(l₀, l))(hasse_μ Δ(·, l₀, H))(x)`. -/
lemma eval_hasse_Qp (l : A.Lcls) (μ : ℕ) (x : ℂ) :
    (hasseDeriv μ (A.Qp l)).eval x = ∑ l₀ : Fin (A.P.L0 + 1),
      A.σ (A.p (l₀, l.1)) * (hasseDeriv μ (genBinom ℂ A.P.H l₀)).eval x := by
  unfold Qp
  rw [map_sum, eval_finsetSum]
  refine sum_congr rfl fun l₀ _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul]

/-- **The sum of Lemma 3.1 at level `S`**, over the class `L_S`. -/
lemma coefT_sum_S (x : ℤ) (m : ι → ℕ) (r : A.Jdx → ℂ[X]) :
    ∑ u, A.coefT A.P.S m x u * ∏ j : A.Jdx, (r j).eval (A.yv A.P.S u j) =
      (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) * ∑ l : A.Lcls,
        Complex.exp ((x : ℂ) * A.dot (A.lam A.P.S l.1)) *
        (hasseDeriv (m A.j₀) (A.Qp l)).eval (x : ℂ) *
        ∏ j : A.Jdx, (r j).eval ((A.chiT (A.lam A.P.S l.1) j : ℝ) : ℂ) := by
  classical
  rw [Fintype.sum_prod_type, sum_comm, mul_sum]
  set g : {l // l ∈ A.L₀} → ℂ := fun l ↦ ∑ l₀ : Fin (A.P.L0 + 1),
    A.coefT A.P.S m x (l₀, l) * ∏ j : A.Jdx, (r j).eval (A.yv A.P.S (l₀, l) j) with hg
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l ↦ A.inLs A.P.S l) g]
  have h0 : ∑ l : {l // ¬ A.inLs A.P.S l}, g l = 0 := by
    refine sum_eq_zero fun l _ ↦ sum_eq_zero fun l₀ _ ↦ ?_
    unfold coefT
    rw [ite_eq_right l.2, zero_mul]
  rw [h0, add_zero]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [hg]
  rw [eval_hasse_Qp (A := A) (l := l), mul_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun l₀ _ ↦ ?_
  unfold coefT qpol yv
  rw [ite_eq_left l.2]
  simp only [Nat.sub_self, pow_zero, one_mul]
  ring

/-- **(19.2) from (17.1) at `(S, n)`** ([M] §20): the values of the derivatives of
`P = Σ_l ϑ^{−t₀K(l)} Q_l(Y₀ − t₀) Y^{K(l)}` at `(x', ϑ^{x'})` vanish for `x' ≤ 2t₀` and
`μ₀ + ‖μ‖ ≤ M_{S,n}`, `μ_{j₀} = 0`. -/
theorem Hyp.zeroVal_vanish (hA : A.Hyp a) (hS : A.Van A.P.S A.P.n) (x' : ℕ) (hx' : x' ≤ 2 * A.t0)
    (μ₀ : ℕ) (μ : ι → ℕ) (hμ : μ A.j₀ = 0) (hM : ((μ₀ + ∑ j, μ j : ℕ) : ℤ) ≤ A.P.Mnu A.P.S A.P.n) :
    zeroVal A.b A.j₀ A.vth (A.Lp a) (famCoeff (A.ES a) (A.Qsh a)) μ₀ μ x' = 0 := by
  classical
  have hP := A.hP
  set x : ℤ := (x' : ℤ) - A.t0 with hxdef
  set M : ℕ := (A.P.Mnu A.P.S A.P.n).toNat with hMdef
  have hM0 : 0 ≤ A.P.Mnu A.P.S A.P.n := le_trans (by positivity) hM
  have hMcast : (M : ℤ) = A.P.Mnu A.P.S A.P.n := Int.toNat_of_nonneg hM0
  -- the point `x ∈ 𝒳_{S,n}`
  have hx : x ∈ A.P.Xset A.P.S A.P.n := by
    have hn0 : A.P.n ≠ 0 := by have := hP.hn; omega
    unfold MData.Xset
    rw [ite_eq_right hn0, mem_Icc]
    have ht : ((A.t0 : ℕ) : ℤ) = 2 ^ A.P.n * (A.P.X A.P.S : ℤ) := by unfold t0; push_cast; ring
    have hx'' : (x' : ℤ) ≤ 2 * (A.t0 : ℤ) := by exact_mod_cast hx'
    rw [ht] at hx''
    rw [hxdef, ht]
    have : (0 : ℤ) ≤ x' := Nat.cast_nonneg _
    constructor <;> linarith
  have hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS A.P.S x m' = 0 := by
    intro m' hm'
    exact hS x hx m' (by rw [← hMcast]; exact_mod_cast hm')
  -- Lemma 3.1 with `r_j = (N Y − χ̃_j(lo − r))^{μ_j}`
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ) with hNdef
  set cst : ι → ℂ := fun j ↦
    ((A.b A.j₀ * (A.loS a j - A.rS j) - A.b j * (A.loS a A.j₀ - A.rS A.j₀) : ℤ) : ℂ) with hcst
  set r : A.Jdx → ℂ[X] := fun j ↦ (C N * X - C (cst j)) ^ μ j with hr
  have hrdeg : ∀ j, (r j).natDegree ≤ μ j := by
    intro j
    refine natDegree_pow_le.trans ?_
    have : (C N * X - C (cst j)).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_C, max_le_iff]
      exact ⟨(natDegree_C_mul_le _ _).trans (by simp), zero_le_one⟩
    nlinarith
  set m : ι → ℕ := Pi.single A.j₀ μ₀ with hm
  have hmj : m A.j₀ = μ₀ := by simp [hm]
  have hsumμ : ∑ j, μ j = ∑ j : A.Jdx, μ j := by
    have := A.sum_eq_j₀_add μ; rw [hμ, zero_add] at this; exact this
  have hd : m A.j₀ + ∑ j : A.Jdx, μ j ≤ M := by
    rw [hmj, ← hsumμ]
    have : ((μ₀ + ∑ j, μ j : ℕ) : ℤ) ≤ (M : ℤ) := by rw [hMcast]; exact hM
    exact_mod_cast this
  have hv := A.power_vanish A.P.S x M hΦ m r (fun j ↦ μ j) hrdeg hd
  rw [coefT_sum_S, hmj] at hv
  have hd0 : (d0 A.P.H A.hP.one_le_H μ₀ A.P.L0 : ℂ) ≠ 0 := by
    exact_mod_cast (d0_pos _ _ _ _).ne'
  have hv' := (mul_eq_zero.mp hv).resolve_left hd0
  -- the common factor `e^{xΣ(lo − r)θ}`
  set F : ℂ := Complex.exp ((x : ℂ) * ∑ j, ((A.loS a j - A.rS j : ℤ) : ℂ) * A.theta j) with hF
  have hF0 : F ≠ 0 := Complex.exp_ne_zero _
  have hterm : ∀ l : A.Lcls,
      Complex.exp ((x : ℂ) * A.dot (A.lam A.P.S l.1)) * (hasseDeriv μ₀ (A.Qp l)).eval (x : ℂ) *
        ∏ j : A.Jdx, (r j).eval ((A.chiT (A.lam A.P.S l.1) j : ℝ) : ℂ) =
      F * (Complex.exp ((x : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) *
        (hasseDeriv μ₀ (A.Qp l)).eval (x : ℂ) *
        ∏ j ∈ univ.erase A.j₀,
          (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j) := by
    intro l
    have hexp : Complex.exp ((x : ℂ) * A.dot (A.lam A.P.S l.1)) =
        F * Complex.exp ((x : ℂ) * ∑ j, (A.KS a l j : ℂ) * A.theta j) := by
      rw [hF, ← Complex.exp_add, dot_lam_eq]
      congr 1
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      unfold KS; push_cast; ring
    have hprod : ∏ j : A.Jdx, (r j).eval ((A.chiT (A.lam A.P.S l.1) j : ℝ) : ℂ) =
        ∏ j ∈ univ.erase A.j₀,
          (((A.b A.j₀ * A.KS a l j - A.b j * A.KS a l A.j₀ : ℤ)) : ℂ) ^ μ j := by
      rw [← prod_coe_sort (univ.erase A.j₀)]
      refine prod_congr rfl fun j _ ↦ ?_
      simp only [hr, eval_pow, eval_sub, eval_mul, eval_C, eval_X]
      congr 1
      have h1 := A.kS_eq l j
      have h2 := A.kS_eq l A.j₀
      unfold chiT KS
      simp only [hcst, hNdef]
      push_cast
      have hN0 : ((intLattice ι).relIndex A.lat : ℂ) ≠ 0 := by exact_mod_cast A.hN
      have e1 : ((intLattice ι).relIndex A.lat : ℂ) * (A.lam A.P.S l.1 j : ℂ) =
          (A.kS l j : ℂ) - A.rS j := by
        have : ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l.1 j =
            (A.kS l j : ℝ) - A.rS j := by linarith
        exact_mod_cast this
      have e2 : ((intLattice ι).relIndex A.lat : ℂ) * (A.lam A.P.S l.1 A.j₀ : ℂ) =
          (A.kS l A.j₀ : ℂ) - A.rS A.j₀ := by
        have : ((intLattice ι).relIndex A.lat : ℝ) * A.lam A.P.S l.1 A.j₀ =
            (A.kS l A.j₀ : ℝ) - A.rS A.j₀ := by linarith
        exact_mod_cast this
      linear_combination (A.b A.j₀ : ℂ) * e1 - (A.b j : ℂ) * e2
    rw [hexp, hprod]; ring
  simp_rw [hterm] at hv'
  rw [← mul_sum] at hv'
  have hsum := (mul_eq_zero.mp hv').resolve_left hF0
  rw [hA.zeroVal_eq]
  have hxc : ((x' : ℂ) - A.t0) = (x : ℂ) := by rw [hxdef]; push_cast; ring
  rw [hxc, hsum, mul_zero]

/-- **`P ≠ 0`**: the class of `v₀` carries `p(·, v₀) ≠ 0`. -/
theorem Hyp.famCoeff_nonzero (hA : A.Hyp a)
    (hpv : ∃ u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}, u.2.1 = A.v₀ ∧ A.p u ≠ 0) :
    ∃ k ∈ expBox (A.Lp a), famCoeff (A.ES a) (A.Qsh a) k ≠ 0 := by
  classical
  set v : {l // l ∈ A.L₀} := ⟨A.v₀, hA.hv₀⟩ with hvdef
  have hin : A.inLs A.P.S v := by
    rw [inLs, show A.lam A.P.S v = 0 by simp [lam, hvdef]]; exact zero_mem _
  set l₁ : A.Lcls := ⟨v, hin⟩
  refine famCoeff_ne_zero (A.Lp a) (A.ES a) hA.ES_injective (A.Qsh a)
    (fun l ↦ natDegree_Qsh_le l) (fun l j ↦ hA.ES_le l j) ⟨l₁, ?_⟩
  have hQp : A.Qp l₁ ≠ 0 := by
    obtain ⟨u, hu1, hu2⟩ := hpv
    have hu : u = (u.1, v) := Prod.ext rfl (Subtype.ext hu1)
    have h := sum_genBinom_ne_zero (K := ℂ) A.P.H A.P.L0 (fun l₀ ↦ A.σ (A.p (l₀, v)))
      ⟨u.1, by rw [hu] at hu2; exact (map_ne_zero A.σ).mpr hu2⟩
    unfold Qp
    simpa [map_genBinom] using h
  unfold Qsh
  refine mul_ne_zero (C_ne_zero.mpr (Complex.exp_ne_zero _)) ?_
  intro h
  apply hQp
  apply Polynomial.funext
  intro y
  have := congrArg (fun F : ℂ[X] ↦ F.eval (y + A.t0)) h
  simpa [eval_comp] using this

end AuxSetup






end Matveev
