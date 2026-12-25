module

public import Matveev.ZeroCount
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Invariant derivations and multiplicities

`docs/blueprint/zero-estimate.md`, Step 6. `der w`, `w = (a, v)`, is the derivation `a ∂/∂Y₀ + Σ v_j Y_j ∂/∂Y_j`, and `dirs b` the space
of the directions with `b·v = 0`. `sym b p M` is the ideal of the `g` such that all the derivatives of `g` of order `≤ M` along
`dirs b` lie in the prime `p`.

`coeff_mem`: if `y_i ∈ p` and `D_i y_j ∈ p` for `i ≠ j`, `D_i y_i ∉ p`, then a form of degree `m ≤ M` in the `y_i` lies in `sym b p m` only if
its coefficients lie in `p`.
-/

@[expose] public section

open MvPolynomial Finset

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

/-- The invariant derivation in the direction `w`. -/
noncomputable def der (w : ℂ × (ι → ℂ)) : Derivation ℂ (R ι) (R ι) :=
  w.1 • pderiv none + ∑ j, (C (w.2 j) * X (some j)) • pderiv (some j)

lemma der_apply (w : ℂ × (ι → ℂ)) (f : R ι) :
    der w f = w.1 • pderiv none f + ∑ j, C (w.2 j) * X (some j) * pderiv (some j) f := by
  classical
  have h : ∀ s : Finset ι, (∑ j ∈ s, (C (w.2 j) * X (some j)) • pderiv (some j) :
      Derivation ℂ (R ι) (R ι)) f = ∑ j ∈ s, C (w.2 j) * X (some j) * pderiv (some j) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => rw [sum_insert hj, sum_insert hj, add_apply, ih]; rfl
  rw [der, add_apply, smul_apply, h]

@[simp] lemma der_X_none (w : ℂ × (ι → ℂ)) : der w (X none) = C w.1 := by
  classical
  rw [der_apply, pderiv_X_self, sum_eq_zero fun j _ ↦ by
    rw [pderiv_X_of_ne (by simp), mul_zero], add_zero, MvPolynomial.smul_eq_C_mul, mul_one]

@[simp] lemma der_X_some (w : ℂ × (ι → ℂ)) (j : ι) : der w (X (some j)) = C (w.2 j) * X (some j) := by
  classical
  rw [der_apply, pderiv_X_of_ne (by simp), smul_zero, zero_add, sum_eq_single j]
  · rw [pderiv_X_self, mul_one]
  · intro k _ hk
    rw [pderiv_X_of_ne (by simpa using hk.symm), mul_zero]
  · intro h; exact absurd (mem_univ j) h

/-- Derivations commute with translations. -/
lemma der_tr (w : ℂ × (ι → ℂ)) (g : G ι) (f : R ι) : der w (tr g f) = tr g (der w f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [tr, MvPolynomial.algHom_C, derivation_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hi : der w (tr g (X i)) = tr g (der w (X i)) := by
      cases i with
      | none =>
        have h1 : tr g (X none) = X none + C (Multiplicative.toAdd g.1) := by rw [tr, aeval_X]; rfl
        have h2 : tr g (C w.1) = C w.1 := MvPolynomial.algHom_C (tr g) w.1
        rw [h1, map_add, der_X_none, derivation_C, add_zero, h2]
      | some j =>
        have h1 : tr g (X (some j)) = C (g.2 j : ℂ) * X (some j) := by rw [tr, aeval_X]; rfl
        have h2 : tr g (C (w.2 j)) = C (w.2 j) := MvPolynomial.algHom_C (tr g) (w.2 j)
        rw [h1, Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul, der_X_some, map_mul, h1, h2]
        ring
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hi, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]

/-- The derivative of a monomial. -/
lemma der_monomial (w : ℂ × (ι → ℂ)) (m : Option ι →₀ ℕ) (c : ℂ) :
    der w (monomial m c) = monomial (m - Finsupp.single none 1) (w.1 * c * m none) +
      monomial m (c * dot (ex m) w.2) := by
  classical
  rw [der_apply, pderiv_monomial, smul_monomial, smul_eq_mul, ← mul_assoc]
  congr 1
  have h : ∀ j, C (w.2 j) * X (some j) * pderiv (some j) (monomial m c) = monomial m (c * (m (some j) * w.2 j)) := by
    intro j
    rw [pderiv_monomial]
    rcases Nat.eq_zero_or_pos (m (some j)) with h0 | h0
    · simp [h0]
    · rw [X, C_mul_monomial, monomial_mul_monomial, mul_one, add_tsub_cancel_of_le
        (Finsupp.single_le_iff.mpr h0)]
      congr 1
      ring
  simp only [h]
  rw [← map_sum, ← mul_sum]
  congr 2

/-- Derivations preserve the boxes. -/
lemma der_mem_box (w : ℂ × (ι → ℂ)) {T : Option ι → ℕ} {f : R ι} (hf : f ∈ box T) : der w f ∈ box T := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hT := mem_box.mp hf m hm
  rw [der_monomial]
  refine Submodule.add_mem _ ?_ ?_
  · refine mem_box.mpr fun m' hm' i ↦ ?_
    have := Finset.mem_singleton.mp (support_monomial_subset hm')
    rw [this]
    exact (Nat.sub_le _ _).trans (hT i)
  · refine mem_box.mpr fun m' hm' i ↦ ?_
    have := Finset.mem_singleton.mp (support_monomial_subset hm')
    rw [this]
    exact hT i

/-- Translations preserve the boxes. -/
lemma tr_mem_box (g : G ι) {T : Option ι → ℕ} {f : R ι} (hf : f ∈ box T) : tr g f ∈ box T := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hT := mem_box.mp hf m hm
  have hpow : ∀ (U : Option ι → ℕ) (p : R ι), p ∈ box U → ∀ k : ℕ, p ^ k ∈ box (k • U) := by
    intro U p hp k
    induction k with
    | zero =>
      rw [pow_zero, zero_smul]
      refine mem_box.mpr fun m hm i ↦ ?_
      have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := (1 : ℂ)) hm)
      simp [h0]
    | succ k ih =>
      rw [pow_succ, add_smul, one_smul]
      exact mul_mem_box ih hp
  have hone : (1 : R ι) ∈ box (0 : Option ι → ℕ) := by
    refine mem_box.mpr fun m hm i ↦ ?_
    have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := (1 : ℂ)) hm)
    simp [h0]
  have hX : ∀ i : Option ι, trX g i ∈ box (Pi.single i 1) := by
    intro i
    have hC : ∀ c : ℂ, (C c : R ι) ∈ box (Pi.single i 1) := fun c ↦ mem_box.mpr fun m hm k ↦ by
      have := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := c) hm)
      simp [this]
    have hXi : (X i : R ι) ∈ box (Pi.single i 1) := mem_box.mpr fun m hm k ↦ by
      rw [support_X] at hm
      rw [Finset.mem_singleton.mp hm]
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    cases i with
    | none => exact Submodule.add_mem _ hXi (hC _)
    | some j =>
      rw [trX, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hXi
  have hprod : ∀ s : Finset (Option ι), ∏ i ∈ s, trX g i ^ m i ∈ box (∑ i ∈ s, m i • Pi.single i 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert i s his ih =>
      rw [prod_insert his, sum_insert his]
      exact mul_mem_box (hpow _ _ (hX i) _) ih
  have h1 : tr g (monomial m (f.coeff m)) = f.coeff m • ∏ i, trX g i ^ m i := by
    rw [tr, aeval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), MvPolynomial.smul_eq_C_mul]
    rfl
  rw [h1]
  refine Submodule.smul_mem _ _ (box_mono ?_ (hprod univ))
  intro k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true]
  exact hT k

/-- The directions orthogonal to `b`. -/
def dirs (b : ι → ℤ) : Set (ℂ × (ι → ℂ)) := {w | dot b w.2 = 0}

/-- `U` and its first derivatives. -/
noncomputable def op (b : ι → ℤ) (U : Submodule ℂ (R ι)) : Submodule ℂ (R ι) :=
  U ⊔ ⨆ w ∈ dirs b, U.map (der w).toLinearMap

lemma le_op (b : ι → ℤ) (U : Submodule ℂ (R ι)) : U ≤ op b U := le_sup_left

lemma der_mem_op {b : ι → ℤ} {U : Submodule ℂ (R ι)} {w : ℂ × (ι → ℂ)} (hw : w ∈ dirs b) {f : R ι}
    (hf : f ∈ U) : der w f ∈ op b U :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ⟨f, hf, rfl⟩))

lemma op_le {b : ι → ℤ} {U V : Submodule ℂ (R ι)} (h1 : U ≤ V) (h2 : ∀ w ∈ dirs b, ∀ f ∈ U, der w f ∈ V) :
    op b U ≤ V := by
  refine sup_le h1 (iSup₂_le fun w hw ↦ ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact h2 w hw f hf

/-- The ideal of the `g` whose derivatives of order `≤ M` lie in `p`. -/
noncomputable def sym (b : ι → ℤ) (p : Ideal (R ι)) : ℕ → Ideal (R ι)
  | 0 => p
  | M + 1 =>
    { carrier := {g | g ∈ sym b p M ∧ ∀ w ∈ dirs b, der w g ∈ sym b p M}
      zero_mem' := ⟨zero_mem _, fun w _ ↦ by rw [map_zero]; exact zero_mem _⟩
      add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, fun w hw ↦ by
        rw [map_add]; exact add_mem (ha.2 w hw) (hb.2 w hw)⟩
      smul_mem' := fun c a ha ↦ ⟨Ideal.mul_mem_left _ _ ha.1, fun w hw ↦ by
        rw [smul_eq_mul, Derivation.leibniz]
        exact add_mem (Ideal.mul_mem_left _ _ (ha.2 w hw)) (Ideal.mul_mem_right _ _ ha.1)⟩ }

lemma mem_sym_succ {b : ι → ℤ} {p : Ideal (R ι)} {M : ℕ} {g : R ι} :
    g ∈ sym b p (M + 1) ↔ g ∈ sym b p M ∧ ∀ w ∈ dirs b, der w g ∈ sym b p M := Iff.rfl

lemma sym_le (b : ι → ℤ) (p : Ideal (R ι)) (M : ℕ) : sym b p M ≤ p := by
  induction M with
  | zero => exact le_rfl
  | succ M ih => exact fun g hg ↦ ih (mem_sym_succ.mp hg).1

lemma sym_anti (b : ι → ℤ) (p : Ideal (R ι)) {M N : ℕ} (h : M ≤ N) : sym b p N ≤ sym b p M := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => exact fun g hg ↦ ih (mem_sym_succ.mp hg).1

/-- If the derivatives of `U` lie in `p`, then `U ⊆ sym b p M`. -/
lemma le_sym {b : ι → ℤ} {p : Ideal (R ι)} (M : ℕ) : ∀ U : Submodule ℂ (R ι),
    (∀ f ∈ (op b)^[M] U, f ∈ p) → ∀ f ∈ U, f ∈ sym b p M := by
  induction M with
  | zero => exact fun U h f hf ↦ h f hf
  | succ M ih =>
    intro U h f hf
    have h1 := ih (op b U) (by rw [Function.iterate_succ_apply] at h; exact h)
    exact mem_sym_succ.mpr ⟨h1 f (le_op b U hf), fun w hw ↦ h1 _ (der_mem_op hw hf)⟩

/-- `sym b p M` is saturated. -/
lemma sym_saturated {b : ι → ℤ} {p : Ideal (R ι)} (hp : p.IsPrime) {s : R ι} (hs : s ∉ p) (M : ℕ) :
    ∀ g, s * g ∈ sym b p M → g ∈ sym b p M := by
  induction M with
  | zero => exact fun g hg ↦ (hp.mem_or_mem hg).resolve_left hs
  | succ M ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := mem_sym_succ.mp hg
    have h3 := ih g h1
    refine mem_sym_succ.mpr ⟨h3, fun w hw ↦ ih _ ?_⟩
    have h4 := h2 w hw
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h4
    have h5 : g * der w s ∈ sym b p M := Ideal.mul_mem_right _ _ h3
    have h6 := sub_mem h4 h5
    rwa [add_sub_cancel_right] at h6

lemma der_pow_mem (w : ℂ × (ι → ℂ)) (p : Ideal (R ι)) (n : ℕ) :
    ∀ g ∈ p ^ (n + 1), der w g ∈ p ^ n := by
  induction n with
  | zero => intro g _; rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha c hc ↦ ?_) (fun a c ha hc ↦ ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ, mul_comm c]
      exact Ideal.mul_mem_mul (ih a ha) hc
    · rw [map_add]; exact add_mem ha hc

lemma pow_le_sym (b : ι → ℤ) (p : Ideal (R ι)) (M : ℕ) : p ^ (M + 1) ≤ sym b p M := by
  induction M with
  | zero => rw [zero_add, pow_one]; exact le_rfl
  | succ M ih =>
    intro g hg
    exact mem_sym_succ.mpr ⟨ih (Ideal.pow_le_pow_right (by omega) hg), fun w _ ↦ ih (der_pow_mem w p _ g hg)⟩

section Transversal

variable {κ : Type*} [Fintype κ] (y : κ → R ι)

/-- The part of the chain rule that comes from the coefficients. -/
noncomputable def rest' (w : ℂ × (ι → ℂ)) (A : MvPolynomial κ (R ι)) : R ι :=
  der w (eval y A) - ∑ j, der w (y j) * eval y (pderiv j A)

lemma rest'_add (w : ℂ × (ι → ℂ)) (A B : MvPolynomial κ (R ι)) :
    rest' y w (A + B) = rest' y w A + rest' y w B := by
  simp only [rest', map_add, mul_add, sum_add_distrib]
  ring

lemma rest'_mul_X (w : ℂ × (ι → ℂ)) (A : MvPolynomial κ (R ι)) (k : κ) :
    rest' y w (A * X k) = y k * rest' y w A := by
  classical
  have h : ∀ j, der w (y j) * eval y (pderiv j (A * X k)) =
      y k * (der w (y j) * eval y (pderiv j A)) + if j = k then der w (y k) * eval y A else 0 := by
    intro j
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hjk : j = k
    · subst hjk
      rw [pderiv_X_self, map_one, ite_eq_left rfl]
      ring
    · rw [pderiv_X_of_ne (Ne.symm hjk), map_zero, ite_eq_right hjk]
      ring
  unfold rest'
  rw [sum_congr rfl fun j _ ↦ h j, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ k), ← mul_sum, map_mul,
    eval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma rest'_monomial (w : ℂ × (ι → ℂ)) (n : ℕ) : ∀ (m : κ →₀ ℕ) (a : R ι), m.degree = n →
    rest' y w (monomial m a) = der w a * eval y (monomial m 1) := by
  classical
  induction n with
  | zero =>
    intro m a hm
    have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    subst hm0
    have h1 : (monomial 0 a : MvPolynomial κ (R ι)) = C a := rfl
    have h2 : (monomial 0 1 : MvPolynomial κ (R ι)) = C 1 := rfl
    rw [h1, h2, rest', eval_C, eval_C, mul_one, sum_eq_zero fun j _ ↦ by
      rw [pderiv_C, map_zero, mul_zero], sub_zero]
  | succ n ih =>
    intro m a hm
    have hne : m ≠ 0 := fun h ↦ by
      rw [h] at hm
      simp at hm
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne
    have hk1 : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    set m' := m - Finsupp.single k 1 with hm'
    have hmm : m = m' + Finsupp.single k 1 := (tsub_add_cancel_of_le hk1).symm
    have hdeg : m'.degree = n := by
      have : m.degree = m'.degree + 1 := by
        conv_lhs => rw [hmm]
        rw [map_add, Finsupp.degree_single]
      omega
    have hX : ∀ c : R ι, (monomial m c : MvPolynomial κ (R ι)) = monomial m' c * X k := fun c ↦ by
      rw [X, monomial_mul_monomial, mul_one, ← hmm]
    rw [hX, hX, rest'_mul_X, ih m' a hdeg, map_mul, eval_X]
    ring

lemma rest'_mem (w : ℂ × (ι → ℂ)) {p : Ideal (R ι)} (hy : ∀ j, y j ∈ p) {n : ℕ}
    {A : MvPolynomial κ (R ι)} (hA : A.IsHomogeneous n) : rest' y w A ∈ p ^ n := by
  classical
  have hsum : ∀ s : Finset (κ →₀ ℕ), rest' y w (∑ m ∈ s, monomial m (A.coeff m)) =
      ∑ m ∈ s, rest' y w (monomial m (A.coeff m)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rest']
    | insert m s hm ih => rw [sum_insert hm, sum_insert hm, rest'_add, ih]
  rw [A.as_sum, hsum]
  refine sum_mem fun m hm ↦ ?_
  have hdeg : m.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp hm) (hA.coeff_eq_zero hne)
  rw [rest'_monomial y w n m _ hdeg]
  refine Ideal.mul_mem_left _ _ ?_
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  have h1 : ∏ j, y j ^ m j ∈ ∏ j : κ, p ^ m j := Ideal.prod_mem_prod fun j _ ↦ Ideal.pow_mem_pow (hy j) _
  rw [prod_pow_eq_pow_sum] at h1
  rw [Finsupp.degree_eq_sum] at hdeg
  rwa [hdeg] at h1

omit [Fintype ι] in
lemma eval_mem_pow {p : Ideal (R ι)} (hy : ∀ j, y j ∈ p) {n : ℕ} {A : MvPolynomial κ (R ι)}
    (hA : A.IsHomogeneous n) : eval y A ∈ p ^ n := by
  classical
  rw [A.as_sum, map_sum]
  refine sum_mem fun m hm ↦ ?_
  have hdeg : m.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp hm) (hA.coeff_eq_zero hne)
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  refine Ideal.mul_mem_left _ _ ?_
  have h1 : ∏ j, y j ^ m j ∈ ∏ j : κ, p ^ m j := Ideal.prod_mem_prod fun j _ ↦ Ideal.pow_mem_pow (hy j) _
  rw [prod_pow_eq_pow_sum] at h1
  rw [Finsupp.degree_eq_sum] at hdeg
  rwa [hdeg] at h1

/-- **The transversal lemma.** -/
theorem coeff_mem {b : ι → ℤ} {p : Ideal (R ι)} (hp : p.IsPrime) (hy : ∀ j, y j ∈ p)
    (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b) (hne : ∀ i j, i ≠ j → der (w i) (y j) ∈ p)
    (heq : ∀ i, der (w i) (y i) ∉ p) (n : ℕ) : ∀ A : MvPolynomial κ (R ι), A.IsHomogeneous n →
      eval y A ∈ sym b p n → ∀ m, A.coeff m ∈ p := by
  classical
  induction n with
  | zero =>
    intro A hA hmem m
    by_cases hm : m = 0
    · subst hm
      have hC : A = C (A.coeff 0) := by
        exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hA.totalDegree_le)
      rw [hC, eval_C] at hmem
      exact hmem
    · rw [hA.coeff_eq_zero (fun h ↦ hm ((Finsupp.degree_eq_zero_iff m).mp h))]
      exact zero_mem _
  | succ n ih =>
    intro A hA hmem
    obtain ⟨-, h2⟩ := mem_sym_succ.mp hmem
    -- the coefficients of the derivatives
    have key : ∀ i m, (pderiv i A).coeff m ∈ p := by
      intro i m
      set B : MvPolynomial κ (R ι) := ∑ j, C (der (w i) (y j)) * pderiv j A with hB
      have hBh : B.IsHomogeneous n := by
        refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
        have h3 := (isHomogeneous_C κ (der (w i) (y j))).mul (hA.pderiv (i := j))
        rwa [zero_add, Nat.add_sub_cancel] at h3
      have hBe : eval y B ∈ sym b p n := by
        have h3 := h2 (w i) (hw i)
        have h4 : der (w i) (eval y A) = rest' y (w i) A + eval y B := by
          rw [rest', hB, map_sum]
          simp only [map_mul, eval_C]
          ring
        rw [h4] at h3
        have h5 : rest' y (w i) A ∈ sym b p n := pow_le_sym b p n (rest'_mem y (w i) hy hA)
        have h6 := sub_mem h3 h5
        rwa [add_sub_cancel_left] at h6
      have h7 := ih B hBh hBe m
      rw [hB, coeff_sum] at h7
      simp only [coeff_C_mul] at h7
      rw [← add_sum_erase _ _ (mem_univ i)] at h7
      have h8 : ∑ j ∈ univ.erase i, der (w i) (y j) * (pderiv j A).coeff m ∈ p :=
        sum_mem fun j hj ↦ Ideal.mul_mem_right _ _ (hne i j (ne_of_mem_erase hj).symm)
      have h9 := sub_mem h7 h8
      rw [add_sub_cancel_right] at h9
      exact (hp.mem_or_mem h9).resolve_left (heq i)
    intro m
    by_cases hdeg : m.degree = n + 1
    · have hne0 : m ≠ 0 := fun h ↦ by
        rw [h] at hdeg
        simp at hdeg
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne0
      have hk1 : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      have h3 := key k (m - Finsupp.single k 1)
      rw [coeff_pderiv, tsub_add_cancel_of_le hk1] at h3
      generalize (m - Finsupp.single k 1 : κ →₀ ℕ) k = u at h3
      have h4 : ((u : R ι) + 1) ∉ p := by
        intro hmem'
        have h5 : (C ((u : ℂ) + 1) : R ι) ∈ p := by
          rw [map_add, map_natCast, map_one]
          exact hmem'
        have h6 : IsUnit (C ((u : ℂ) + 1) : R ι) :=
          (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero u)).map C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h5 h6)
      exact (hp.mem_or_mem h3).resolve_right h4
    · rw [hA.coeff_eq_zero hdeg]
      exact zero_mem _

end Transversal

end Matveev.Zero
