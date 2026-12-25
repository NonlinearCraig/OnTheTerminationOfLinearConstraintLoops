module

public import Matveev.ZeroSeq
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Degree boxes and the iterated count

`docs/blueprint/zero-estimate.md`, Step 5. `box T` is the space of polynomials of degree `≤ T_i` in `Y_i`, and `hd J U` the dimension of
the image of `U` in `R/J`. If `f_0, …, f_{r−1} ∈ box L` form a regular sequence at some primes, then

`c·binom(τ + r, r) ≤ ∏ (T_i + τ L_i + 1)`   (`count`)

for a lower bound `c` of the dimension of the image of `box T` modulo the ideal `J` of the polynomials that lie in
`(f_0, …, f_{r−1})` locally at these primes.
-/

@[expose] public section

open MvPolynomial Finset Module

namespace Matveev.Zero

variable {ι : Type*}

/-- Polynomials of degree `≤ T_i` in `Y_i`. -/
noncomputable def box (T : Option ι → ℕ) : Submodule ℂ (R ι) := restrictSupport ℂ {m | ∀ i, m i ≤ T i}

lemma mem_box {T : Option ι → ℕ} {f : R ι} : f ∈ box T ↔ ∀ m ∈ f.support, ∀ i, m i ≤ T i :=
  mem_restrictSupport_iff ℂ

lemma box_mono {T T' : Option ι → ℕ} (h : T ≤ T') : box T ≤ box T' :=
  restrictSupport_mono ℂ fun _ hm i ↦ (hm i).trans (h i)

lemma mul_mem_box {T T' : Option ι → ℕ} {f g : R ι} (hf : f ∈ box T) (hg : g ∈ box T') :
    f * g ∈ box (T + T') := by
  classical
  rw [mem_box] at *
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
  exact Nat.add_le_add (hf a ha i) (hg b hb i)

lemma exists_mem_box [Fintype ι] (f : R ι) : ∃ T : Option ι → ℕ, f ∈ box T :=
  ⟨fun i ↦ f.degreeOf i, mem_box.mpr fun _ hm i ↦ monomial_le_degreeOf i hm⟩

lemma exists_mem_box_of_finset [Fintype ι] {κ : Type*} (s : Finset κ) (f : κ → R ι) :
    ∃ T : Option ι → ℕ, ∀ k ∈ s, f k ∈ box T := by
  choose T hT using fun k ↦ exists_mem_box (f k)
  refine ⟨fun i ↦ ∑ k ∈ s, T k i, fun k hk ↦ box_mono (fun i ↦ ?_) (hT k)⟩
  exact single_le_sum (f := fun k ↦ T k i) (fun _ _ ↦ Nat.zero_le _) hk

section Finite

variable [Fintype ι]

lemma box_le_span (T : Option ι → ℕ) : ∃ s : Finset (R ι), box T ≤ Submodule.span ℂ (s : Set (R ι)) ∧
    s.card ≤ ∏ i, (T i + 1) := by
  classical
  set s : Finset (R ι) := (Fintype.piFinset fun i ↦ range (T i + 1)).image
    fun m ↦ monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℂ) with hs
  refine ⟨s, ?_, ?_⟩
  · rw [box, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    refine Submodule.subset_span ?_
    rw [hs, coe_image]
    refine ⟨fun i ↦ m i, ?_, ?_⟩
    · rw [mem_coe, Fintype.mem_piFinset]
      intro i
      rw [mem_range]
      have := hm i
      omega
    · refine congrArg (fun m ↦ monomial m (1 : ℂ)) ?_
      ext i
      simp
  · refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp

instance (T : Option ι → ℕ) : FiniteDimensional ℂ (box (ι := ι) T) := by
  obtain ⟨s, hs, -⟩ := box_le_span T
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set (R ι))) := FiniteDimensional.span_finset ℂ s
  exact Submodule.finiteDimensional_of_le hs

lemma finrank_box_le (T : Option ι → ℕ) : finrank ℂ (box (ι := ι) T) ≤ ∏ i, (T i + 1) := by
  obtain ⟨s, hs, hcard⟩ := box_le_span T
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set (R ι))) := FiniteDimensional.span_finset ℂ s
  exact (Submodule.finrank_mono hs).trans ((finrank_span_finset_le_card s).trans hcard)

end Finite

/-- The reduction modulo `J`. -/
noncomputable def red (J : Ideal (R ι)) : R ι →ₗ[ℂ] (R ι ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap

lemma red_eq_zero {J : Ideal (R ι)} {f : R ι} : red J f = 0 ↔ f ∈ J := Ideal.Quotient.eq_zero_iff_mem

/-- The dimension of the image of `U` in `R/J`. -/
noncomputable def hd (J : Ideal (R ι)) (U : Submodule ℂ (R ι)) : ℕ := finrank ℂ (U.map (red J))

lemma hd_mono (J : Ideal (R ι)) {U U' : Submodule ℂ (R ι)} [FiniteDimensional ℂ U'] (h : U ≤ U') :
    hd J U ≤ hd J U' := Submodule.finrank_mono (Submodule.map_mono h)

lemma hd_le (J : Ideal (R ι)) (U : Submodule ℂ (R ι)) [FiniteDimensional ℂ U] : hd J U ≤ finrank ℂ U :=
  Submodule.finrank_map_le _ _

lemma hd_anti {J J' : Ideal (R ι)} (h : J ≤ J') (U : Submodule ℂ (R ι)) [FiniteDimensional ℂ U] :
    hd J' U ≤ hd J U := by
  have h1 : U.map (red J') = (U.map (red J)).map (Ideal.Quotient.factorₐ ℂ h).toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  rw [hd, h1]
  exact Submodule.finrank_map_le _ _

/-- One step of the count. -/
lemma hd_step {J J' : Ideal (R ι)} (hJ : J ≤ J') {f : R ι} (hf : f ∈ J') (hreg : ∀ g, f * g ∈ J → g ∈ J)
    {U U' : Submodule ℂ (R ι)} [FiniteDimensional ℂ U] (hU : ∀ g ∈ U', f * g ∈ U) :
    hd J' U + hd J U' ≤ hd J U := by
  set V := U.map (red J) with hV
  set φ : V →ₗ[ℂ] (R ι ⧸ J') := (Ideal.Quotient.factorₐ ℂ hJ).toLinearMap.domRestrict V with hφ
  have hrange : LinearMap.range φ = U.map (red J') := by
    rw [hφ, LinearMap.range_domRestrict, hV, ← Submodule.map_comp]
    rfl
  -- multiplication by `f`
  set μ : (R ι ⧸ J) →ₗ[ℂ] (R ι ⧸ J) := LinearMap.mulLeft ℂ (red J f) with hμ
  have hμinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : red J (f * g) = 0 := hx
    exact red_eq_zero.mpr (hreg g (red_eq_zero.mp h1))
  have hsub : (U'.map (red J)).map μ ≤ V := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f * g, hU g hg, rfl⟩
  have hker : ((U'.map (red J)).map μ).comap V.subtype ≤ LinearMap.ker φ := by
    rintro ⟨x, hx⟩ hmem
    obtain ⟨_, ⟨g, hg, rfl⟩, hgx⟩ := hmem
    rw [LinearMap.mem_ker]
    have h1 : φ ⟨x, hx⟩ = red J' (f * g) := by
      show Ideal.Quotient.factorₐ ℂ hJ x = _
      have h2 : x = red J (f * g) := hgx.symm
      rw [h2]
      rfl
    rw [h1, red_eq_zero]
    exact J'.mul_mem_right _ hf
  have h1 : finrank ℂ (((U'.map (red J)).map μ).comap V.subtype) = hd J U' := by
    rw [(Submodule.comapSubtypeEquivOfLe hsub).finrank_eq]
    exact (Submodule.equivMapOfInjective μ hμinj _).finrank_eq.symm
  have h2 := Submodule.finrank_mono hker
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at h3
  rw [h1] at h2
  show finrank ℂ (U.map (red J')) + hd J U' ≤ finrank ℂ V
  omega

/-- The ideal of the polynomials that lie in `(f_0, …, f_{i−1})` locally at the primes in `P`. -/
def locIdeal (P : Set (Ideal (R ι))) (hP : ∀ p ∈ P, p.IsPrime) (fs : List (R ι)) : Ideal (R ι) where
  carrier := {g | ∀ p ∈ P, ∃ s ∉ p, s * g ∈ Ideal.ofList fs}
  zero_mem' := fun p hp ↦ ⟨1, fun h ↦ (hP p hp).ne_top ((Ideal.eq_top_iff_one _).mpr h), by
    rw [mul_zero]; exact zero_mem _⟩
  add_mem' := by
    intro a b ha hb p hp
    obtain ⟨s, hs, hsa⟩ := ha p hp
    obtain ⟨u, hu, hub⟩ := hb p hp
    refine ⟨s * u, fun h ↦ ((hP p hp).mem_or_mem h).elim hs hu, ?_⟩
    have e : s * u * (a + b) = u * (s * a) + s * (u * b) := by ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ hsa) (Ideal.mul_mem_left _ _ hub)
  smul_mem' := by
    intro c a ha p hp
    obtain ⟨s, hs, hsa⟩ := ha p hp
    refine ⟨s, hs, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hsa

/-- The iterated sums. -/
lemma sum_choose (c : ℕ) (a b : ℕ → ℕ) (k : ℕ) (hb : ∀ τ, c * (τ + k).choose k ≤ b τ) (h0 : b 0 ≤ a 0)
    (hs : ∀ τ, b (τ + 1) + a τ ≤ a (τ + 1)) (τ : ℕ) : c * (τ + (k + 1)).choose (k + 1) ≤ a τ := by
  induction τ with
  | zero =>
    have h1 := (hb 0).trans h0
    simpa using h1
  | succ τ ih =>
    have h1 := hb (τ + 1)
    have h2 := hs τ
    have h3 : (τ + 1 + (k + 1)).choose (k + 1) = (τ + 1 + k).choose k + (τ + (k + 1)).choose (k + 1) := by
      have e1 : τ + 1 + (k + 1) = (τ + 1 + k) + 1 := by ring
      have e2 : τ + (k + 1) = τ + 1 + k := by ring
      rw [e1, e2, Nat.choose_succ_succ]
    rw [h3, mul_add]
    omega

/-- **Step 5.** -/
theorem count [Fintype ι] (P : Set (Ideal (R ι))) (hP : ∀ p ∈ P, p.IsPrime)
    (L : Option ι → ℕ) (fs : List (R ι)) (hL : ∀ f ∈ fs, f ∈ box L)
    (hreg : ∀ p ∈ P, ∀ (i : ℕ) (hi : i < fs.length) (g : R ι),
      (∃ s ∉ p, s * (fs[i] * g) ∈ Ideal.ofList (fs.take i)) → ∃ s ∉ p, s * g ∈ Ideal.ofList (fs.take i))
    (T : Option ι → ℕ) (c : ℕ) (hc : c ≤ hd (locIdeal P hP fs) (box T)) (τ : ℕ) :
    c * (τ + fs.length).choose fs.length ≤ ∏ i, (T i + τ * L i + 1) := by
  set J : ℕ → Ideal (R ι) := fun i ↦ locIdeal P hP (fs.take i) with hJ
  set a : ℕ → ℕ → ℕ := fun i τ ↦ hd (J i) (box (T + τ • L)) with ha
  -- downward induction
  have key : ∀ k ≤ fs.length, ∀ τ, c * (τ + k).choose k ≤ a (fs.length - k) τ := by
    intro k
    induction k with
    | zero =>
      intro _ τ
      rw [Nat.choose_zero_right, mul_one, Nat.sub_zero]
      refine hc.trans ?_
      rw [ha]
      simp only [hJ, List.take_length]
      exact hd_mono _ (box_mono (by intro i; simp))
    | succ k ih =>
      intro hk τ
      set i := fs.length - (k + 1) with hi
      have hil : i < fs.length := by omega
      have hi1 : fs.length - k = i + 1 := by omega
      have hb := ih (by omega)
      rw [hi1] at hb
      have htake : fs.take (i + 1) = fs.take i ++ [fs[i]] := List.take_succ_eq_append_getElem hil
      have hofle : Ideal.ofList (fs.take i) ≤ Ideal.ofList (fs.take (i + 1)) := by
        rw [htake, Ideal.ofList_append]
        exact le_sup_left
      have hle : J i ≤ J (i + 1) := by
        intro g hg p hp
        obtain ⟨s, hs, hsg⟩ := hg p hp
        exact ⟨s, hs, hofle hsg⟩
      have hmem : fs[i] ∈ J (i + 1) := by
        intro p hp
        refine ⟨1, fun h ↦ (hP p hp).ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
        rw [one_mul, htake]
        exact Ideal.subset_span (List.mem_append_right _ (List.mem_singleton_self _))
      have hinj : ∀ g, fs[i] * g ∈ J i → g ∈ J i := fun g hg p hp ↦ hreg p hp i hil g (hg p hp)
      refine sum_choose c (a i) (a (i + 1)) k hb (hd_anti hle _) (fun τ ↦ ?_) τ
      refine hd_step hle hmem hinj fun g hg ↦ ?_
      have h1 := mul_mem_box (hL _ (List.getElem_mem hil)) hg
      refine box_mono ?_ h1
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)
  have h1 := key fs.length le_rfl τ
  rw [Nat.sub_self] at h1
  refine h1.trans ((hd_le _ _).trans ((finrank_box_le _).trans (le_of_eq ?_)))
  simp

end Matveev.Zero
