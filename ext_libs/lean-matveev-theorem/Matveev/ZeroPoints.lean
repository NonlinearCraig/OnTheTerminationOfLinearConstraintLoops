module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The group `𝔾ₐ × 𝔾ₘⁿ` and its closed sets

`docs/blueprint/zero-estimate.md`, notation. `G ι` is the group of points `ℂ × (ℂ*)^ι`, and `R ι` the polynomial ring
in `Y₀` (the index `none`) and `Y_j` (`some j`). `ev g` is the evaluation at a point, `tr g` the translation, `I A` the ideal of a
set of points, and `V S` the set of common zeros in `G ι`.
-/

@[expose] public section

open MvPolynomial
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*}

/-- The points of `𝔾ₐ × 𝔾ₘ^ι`. -/
abbrev G (ι : Type*) := Multiplicative ℂ × (ι → ℂˣ)

/-- The polynomials in `Y₀` and `Y_j`, `j ∈ ι`. -/
abbrev R (ι : Type*) := MvPolynomial (Option ι) ℂ

/-- The coordinates of a point. -/
def pt (g : G ι) : Option ι → ℂ
  | none => Multiplicative.toAdd g.1
  | some j => (g.2 j : ℂ)

@[simp] lemma pt_none (g : G ι) : pt g none = Multiplicative.toAdd g.1 := rfl
@[simp] lemma pt_some (g : G ι) (j : ι) : pt g (some j) = (g.2 j : ℂ) := rfl

/-- Evaluation at a point. -/
noncomputable def ev (g : G ι) : R ι →+* ℂ := MvPolynomial.eval (pt g)

@[simp] lemma ev_C (g : G ι) (c : ℂ) : ev g (C c) = c := by simp [ev]
@[simp] lemma ev_X_none (g : G ι) : ev g (X none) = Multiplicative.toAdd g.1 := by simp [ev]
@[simp] lemma ev_X_some (g : G ι) (j : ι) : ev g (X (some j)) = (g.2 j : ℂ) := by simp [ev]

lemma ev_smul (g : G ι) (c : ℂ) (f : R ι) : ev g (c • f) = c * ev g f := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, ev_C]

/-- The images of the variables under a translation. -/
noncomputable def trX (g : G ι) : Option ι → R ι
  | none => X none + C (Multiplicative.toAdd g.1)
  | some j => C (g.2 j : ℂ) * X (some j)

/-- Translation by `g`: `(tr g f)(h) = f(gh)`. -/
noncomputable def tr (g : G ι) : R ι →ₐ[ℂ] R ι := aeval (trX g)

lemma ev_tr (g h : G ι) (f : R ι) : ev h (tr g f) = ev (g * h) f := by
  have : (ev h).comp (tr g : R ι →+* R ι) = ev (g * h) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ by simp [tr]) fun i ↦ ?_
    cases i with
    | none => simp [tr, trX, add_comm]
    | some j => simp [tr, trX]
  exact RingHom.congr_fun this f

lemma tr_tr (g h : G ι) (f : R ι) : tr g (tr h f) = tr (g * h) f := by
  have : (tr g).comp (tr h) = tr (g * h) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    cases i with
    | none => simp [tr, trX, add_assoc]
    | some j => simp [tr, trX]; ring
  exact AlgHom.congr_fun this f

lemma tr_one (f : R ι) : tr (1 : G ι) f = f := by
  have : tr (1 : G ι) = AlgHom.id ℂ (R ι) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    cases i with
    | none => simp [tr, trX]
    | some j => simp [tr, trX]
  rw [this, AlgHom.id_apply]

/-- Translation as an automorphism. -/
noncomputable def trEquiv (g : G ι) : R ι ≃+* R ι where
  toFun := tr g
  invFun := tr g⁻¹
  left_inv f := by rw [tr_tr, inv_mul_cancel, tr_one]
  right_inv f := by rw [tr_tr, mul_inv_cancel, tr_one]
  map_mul' := map_mul _
  map_add' := map_add _

@[simp] lemma trEquiv_apply (g : G ι) (f : R ι) : trEquiv g f = tr g f := rfl

/-- The ideal of a set of points. -/
noncomputable def I (A : Set (G ι)) : Ideal (R ι) where
  carrier := {f | ∀ g ∈ A, ev g f = 0}
  zero_mem' := fun g _ ↦ map_zero _
  add_mem' := fun hf hh g hg ↦ by rw [map_add, hf g hg, hh g hg, add_zero]
  smul_mem' := fun c f hf g hg ↦ by rw [smul_eq_mul, map_mul, hf g hg, mul_zero]

lemma mem_I {A : Set (G ι)} {f : R ι} : f ∈ I A ↔ ∀ g ∈ A, ev g f = 0 := Iff.rfl

/-- The common zeros of a set of polynomials. -/
def V (S : Set (R ι)) : Set (G ι) := {g | ∀ f ∈ S, ev g f = 0}

lemma mem_V {S : Set (R ι)} {g : G ι} : g ∈ V S ↔ ∀ f ∈ S, ev g f = 0 := Iff.rfl

lemma I_anti {A B : Set (G ι)} (h : A ⊆ B) : I B ≤ I A := fun _ hf g hg ↦ hf g (h hg)

lemma V_anti {S T : Set (R ι)} (h : S ⊆ T) : V T ⊆ V S := fun _ hg f hf ↦ hg f (h hf)

lemma subset_V_I (A : Set (G ι)) : A ⊆ V (I A : Set (R ι)) := fun g hg _ hf ↦ hf g hg

lemma mem_I_singleton {g : G ι} {f : R ι} : f ∈ I {g} ↔ ev g f = 0 := by
  rw [mem_I]
  exact ⟨fun h ↦ h g rfl, fun h g' hg' ↦ by rw [hg']; exact h⟩

instance (g : G ι) : (I {g} : Ideal (R ι)).IsPrime := by
  have : I {g} = RingHom.ker (ev g) := by
    ext f
    rw [mem_I_singleton, RingHom.mem_ker]
  rw [this]
  exact RingHom.ker_isPrime _

lemma mem_V_iff_le {J : Ideal (R ι)} {g : G ι} : g ∈ V (J : Set (R ι)) ↔ J ≤ I {g} :=
  ⟨fun h f hf ↦ mem_I_singleton.mpr (h f hf), fun h _ hf ↦ mem_I_singleton.mp (h hf)⟩

/-- **Nullstellensatz** in `G`. -/
theorem I_V [Finite ι] {q : Ideal (R ι)} (hq : q.IsPrime) {g : G ι} (hg : q ≤ I {g}) :
    I (V (q : Set (R ι))) = q := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun f hf ↦ ?_) fun f hf g hg ↦ hg f hf
  -- `f ∏ Y_j` vanishes on the zero set in affine space
  set Y : R ι := ∏ j, X (some j) with hY
  have hYq : Y ∉ q := fun h ↦ by
    have h1 := mem_I_singleton.mp (hg h)
    rw [hY, map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨j, -, hj⟩ := h1
    rw [ev_X_some] at hj
    exact (g.2 j).ne_zero hj
  have h2 : f * Y ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := by
    intro x hx
    rw [map_mul]
    by_cases hall : ∀ j, x (some j) ≠ 0
    · set g' : G ι := (Multiplicative.ofAdd (x none), fun j ↦ Units.mk0 (x (some j)) (hall j)) with hg'
      have hpt : pt g' = x := by
        funext i
        cases i <;> simp [g']
      have hev : ∀ p : R ι, aeval x p = ev g' p := fun p ↦ by
        rw [ev, hpt, MvPolynomial.aeval_eq_eval]
      have h3 : g' ∈ V (q : Set (R ι)) := fun p hp ↦ by
        rw [← hev]
        exact hx p hp
      rw [hev f, hf g' h3, zero_mul]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have : aeval x Y = 0 := by
        rw [hY, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [aeval_X]; exact hj)
      rw [this, mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus q] at h2
  exact (hq.mem_or_mem h2).resolve_right hYq

lemma mem_I_smul {g : G ι} {A : Set (G ι)} {f : R ι} : f ∈ I (g • A) ↔ tr g f ∈ I A := by
  rw [mem_I, mem_I]
  constructor
  · intro h a ha
    rw [ev_tr]
    exact h _ (Set.smul_mem_smul_set ha)
  · rintro h _ ⟨a, ha, rfl⟩
    have := h a ha
    rw [ev_tr] at this
    exact this

lemma I_smul (g : G ι) (A : Set (G ι)) : I (g • A) = (I A).comap (trEquiv g) := by
  ext f
  rw [mem_I_smul, Ideal.mem_comap, RingHom.coe_coe, trEquiv_apply]

lemma height_I_smul (g : G ι) (A : Set (G ι)) : (I (g • A)).height = (I A).height := by
  rw [I_smul]
  exact RingEquiv.height_comap (trEquiv g) (I A)

lemma isPrime_I_smul (g : G ι) {A : Set (G ι)} (h : (I A).IsPrime) : (I (g • A)).IsPrime := by
  rw [I_smul]
  exact Ideal.comap_isPrime _ _

lemma height_le [Fintype ι] (g : G ι) : (I {g} : Ideal (R ι)).height ≤ (Fintype.card ι + 1 : ℕ) := by
  have h := Ideal.height_le_ringKrullDim_of_ne_top (I := (I {g} : Ideal (R ι)))
    (Ideal.IsPrime.ne_top inferInstance)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), zero_add,
    Nat.card_eq_fintype_card, Fintype.card_option] at h
  exact_mod_cast h

/-- Primes of the same height that contain each other are equal. -/
lemma eq_of_le_of_height [Finite ι] {p q : Ideal (R ι)} (hp : p.IsPrime) (hq : q.IsPrime) (h : p ≤ q)
    (hh : q.height ≤ p.height) : p = q := by
  by_contra hne
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne h hne)
  have h2 : p.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
  have h3 : p.height + 1 ≤ p.height := h1.trans hh
  exact absurd h3 (not_le.mpr ((ENat.lt_add_one_iff h2).mpr le_rfl))

end Matveev.Zero
