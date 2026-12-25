import SLC.Concise.SpectralJordan
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Unconditional finite-dimensional primary decomposition and Lemma 72

For any finite-dimensional complex vector space `V` and endomorphism `T`,
the generalized eigenspaces span `V` (`Module.End.iSup_maxGenEigenspace_eq_top`),
are independent (`Module.End.independent_maxGenEigenspace`), and stabilize at
exponent `Module.finrank ℂ V` (`Module.End.maxGenEigenspace_eq_genEigenspace_finrank`).

This discharges the decomposition and nilpotence hypotheses of
`SLC.Spectral.lemma72` unconditionally, automatically selects the
lexicographically maximal growing order `(r, k)`, and establishes complex
conjugation symmetry for real and rational matrices.
-/

noncomputable section

open Filter Finset Topology Matrix

namespace SLC.Spectral

section PrimaryDecomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (T : Module.End ℂ V)

/-- Membership in `T.maxGenEigenspace u` is equivalent to vanishing under
`(shift T u) ^ Module.finrank ℂ V`. -/
theorem mem_maxGenEigenspace_iff_shift_pow (u : ℂ) (x : V) :
    x ∈ T.maxGenEigenspace u ↔ (shift T u ^ Module.finrank ℂ V) x = 0 := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  rfl

/-- Canonical direct-sum equivalence decomposing `V` into the generalized
eigenspaces of `T`. -/
def primaryEquiv : V ≃ₗ[ℂ] (Π₀ u : ℂ, T.maxGenEigenspace u) :=
  (T.independent_maxGenEigenspace.linearEquiv T.iSup_maxGenEigenspace_eq_top).symm

/-- Canonical linear projection onto the generalized `u`-eigenspace of `T`. -/
def primaryPart (u : ℂ) : V →ₗ[ℂ] V :=
  (T.maxGenEigenspace u).subtype.comp
    ((DFinsupp.lapply u).comp (primaryEquiv T).toLinearMap)

/-- Finite support of the canonical primary decomposition of `v`. -/
def primarySupport (v : V) : Finset ℂ := by
  classical
  exact (primaryEquiv T v).support

theorem primaryPart_apply (u : ℂ) (v : V) :
    primaryPart T u v = ((primaryEquiv T v u : T.maxGenEigenspace u) : V) := rfl

theorem primaryPart_mem (u : ℂ) (v : V) :
    primaryPart T u v ∈ T.maxGenEigenspace u :=
  (primaryEquiv T v u).2

theorem primaryPart_shift_pow (u : ℂ) (v : V) :
    (shift T u ^ Module.finrank ℂ V) (primaryPart T u v) = 0 :=
  (mem_maxGenEigenspace_iff_shift_pow T u _).mp (primaryPart_mem T u v)

theorem primaryPart_eq_zero_of_notMem {v : V} {u : ℂ} (hu : u ∉ primarySupport T v) :
    primaryPart T u v = 0 := by
  classical
  have hmem : u ∉ (primaryEquiv T v).support := by simpa [primarySupport] using hu
  have hzero : primaryEquiv T v u = 0 := DFinsupp.notMem_support_iff.mp hmem
  rw [primaryPart_apply, hzero, Submodule.coe_zero]

theorem mem_primarySupport_iff {v : V} {u : ℂ} :
    u ∈ primarySupport T v ↔ primaryPart T u v ≠ 0 := by
  classical
  simp [primarySupport, primaryPart_apply]

/-- Every vector equals the sum of its canonical generalized eigencomponents. -/
theorem sum_primaryPart (v : V) :
    ∑ u ∈ primarySupport T v, primaryPart T u v = v := by
  classical
  have hinv : (primaryEquiv T).symm (primaryEquiv T v) = v :=
    (primaryEquiv T).symm_apply_apply v
  change (T.independent_maxGenEigenspace.linearEquiv T.iSup_maxGenEigenspace_eq_top)
    (primaryEquiv T v) = v at hinv
  rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_apply] at hinv
  simpa [primarySupport, primaryPart_apply, DFinsupp.sum] using hinv

/-- Uniqueness of generalized eigenspace decompositions: any finite sum of
generalized eigenvectors summing to `v` agrees with `primaryPart T · v`. -/
theorem primaryPart_unique {v : V} {s : Finset ℂ} {q : ℂ → V}
    (hv : v = ∑ u ∈ s, q u)
    (hq : ∀ u ∈ s, q u ∈ T.maxGenEigenspace u) :
    (∀ u ∈ s, q u = primaryPart T u v) ∧ (∀ u ∉ s, primaryPart T u v = 0) := by
  classical
  let t : Finset ℂ := s ∪ primarySupport T v
  let q' : ℂ → V := fun u => if u ∈ s then q u else 0
  have hq' : ∀ u ∈ t, q' u ∈ T.maxGenEigenspace u := by
    intro u _
    by_cases hu : u ∈ s
    · simp [q', hu, hq u hu]
    · simp [q', hu]
  have hp' : ∀ u ∈ t, primaryPart T u v ∈ T.maxGenEigenspace u :=
    fun u _ => primaryPart_mem T u v
  have hsum_q : ∑ u ∈ t, q' u = v := by
    calc
      ∑ u ∈ t, q' u = ∑ u ∈ s, q' u := by
        symm
        refine Finset.sum_subset subset_union_left (fun u _ hu => ?_)
        simp [q', hu]
      _ = ∑ u ∈ s, q u := Finset.sum_congr rfl (fun u hu => if_pos hu)
      _ = v := hv.symm
  have hsum_p : ∑ u ∈ t, primaryPart T u v = v := by
    calc
      ∑ u ∈ t, primaryPart T u v = ∑ u ∈ primarySupport T v, primaryPart T u v := by
        symm
        refine Finset.sum_subset subset_union_right (fun u _ hu => ?_)
        exact primaryPart_eq_zero_of_notMem T hu
      _ = v := sum_primaryPart T v
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq T.maxGenEigenspace).mp
    T.independent_maxGenEigenspace t q' (fun u => primaryPart T u v)
    (fun u hu => ⟨hq' u hu, hp' u hu⟩) (hsum_q.trans hsum_p.symm)
  constructor
  · intro u hu
    have h := hind u (mem_union_left _ hu)
    simpa [q', hu] using h
  · intro u hu
    by_cases hsup : u ∈ primarySupport T v
    · have h := hind u (mem_union_right _ hsup)
      simpa [q', hu] using h.symm
    · exact primaryPart_eq_zero_of_notMem T hsup

/-- Uniqueness of generalized eigenspace decompositions phrased directly in
terms of `(shift T u ^ N) (q u) = 0`. -/
theorem primaryPart_unique_of_shift_pow {v : V} {s : Finset ℂ} {q : ℂ → V} {N : ℕ}
    (hv : v = ∑ u ∈ s, q u)
    (hq : ∀ u ∈ s, (shift T u ^ N) (q u) = 0) :
    (∀ u ∈ s, q u = primaryPart T u v) ∧ (∀ u ∉ s, primaryPart T u v = 0) := by
  refine primaryPart_unique T hv (fun u hu => ?_)
  rw [Module.End.mem_genEigenspace]
  exact ⟨N, le_top, by simpa [shift, LinearMap.mem_ker] using hq u hu⟩

/-- Unconditional primary decomposition for any finite-dimensional complex
vector space. -/
theorem exists_primary_decomposition (v : V) :
    ∃ (s : Finset ℂ) (p : ℂ → V),
      v = ∑ u ∈ s, p u ∧
      (∀ u ∈ s, (shift T u ^ Module.finrank ℂ V) (p u) = 0) ∧
      (∀ u ∉ s, p u = 0) :=
  ⟨primarySupport T v, fun u => primaryPart T u v,
    (sum_primaryPart T v).symm,
    fun u _ => primaryPart_shift_pow T u v,
    fun _ hu => primaryPart_eq_zero_of_notMem T hu⟩

/-- Unconditional binomial expansion of `G ((T ^ t) v)` in any
finite-dimensional complex vector space. -/
theorem row_expansion_finite (G : V →ₗ[ℂ] ℂ) (v : V) (t : ℕ) :
    G ((T ^ t) v) =
      ∑ u ∈ primarySupport T v, ∑ d ∈ range (Module.finrank ℂ V),
        jordanTerm u d (rowCoeff T G (fun u => primaryPart T u v) u d) t :=
  row_expansion T G (sum_primaryPart T v).symm
    (fun u _ => primaryPart_shift_pow T u v) t

end PrimaryDecomposition

section UnconditionalLemma72

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (T : Module.End ℂ V) (G : V →ₗ[ℂ] ℂ)

/-- Any finite collection of nonzero `(u, d)` pairs with `u ∈ s`, `d < N`, and
at least one pair having `1 < ‖u‖` has a lexicographically maximal pair
`(r, k)`. -/
theorem exists_maxOrder_of_decomposition {s : Finset ℂ} {N : ℕ} {c : ℂ → ℕ → ℂ}
    (hgrow : ∃ u ∈ s, ∃ d < N, 1 < ‖u‖ ∧ c u d ≠ 0) :
    ∃ (r : ℝ) (k : ℕ),
      1 < r ∧ k < N ∧ MaxOrder s N c r k ∧ ∃ u ∈ s, ‖u‖ = r ∧ c u k ≠ 0 := by
  classical
  let pairs : Finset (ℂ × ℕ) := (s ×ˢ range N).filter (fun ud => c ud.1 ud.2 ≠ 0)
  obtain ⟨u₀, hu₀, d₀, hd₀, hu₀_gt, hc₀⟩ := hgrow
  have hp₀ : (u₀, d₀) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hu₀, mem_range.mpr hd₀⟩, hc₀⟩
  let R : Finset ℝ := pairs.image (fun ud => ‖ud.1‖)
  have hR : R.Nonempty := ⟨‖u₀‖, mem_image_of_mem _ hp₀⟩
  let r : ℝ := R.max' hR
  have hr_gt : 1 < r := hu₀_gt.trans_le (le_max' R _ (mem_image_of_mem _ hp₀))
  obtain ⟨⟨u₁, d₁⟩, h₁, hu₁_norm⟩ := mem_image.mp (max'_mem R hR)
  let D : Finset ℕ := (pairs.filter (fun ud => ‖ud.1‖ = r)).image Prod.snd
  have hD : D.Nonempty :=
    ⟨d₁, mem_image_of_mem _ (mem_filter.mpr ⟨h₁, hu₁_norm⟩)⟩
  let k : ℕ := D.max' hD
  obtain ⟨⟨u₂, k'⟩, hk'_mem, hk'_snd⟩ := mem_image.mp (max'_mem D hD)
  change k' = k at hk'_snd
  subst hk'_snd
  obtain ⟨hk_pair, hu₂_norm⟩ := mem_filter.mp hk'_mem
  obtain ⟨hk_prod, hc₂⟩ := mem_filter.mp hk_pair
  obtain ⟨hu₂_s, hk_range⟩ := mem_product.mp hk_prod
  refine ⟨r, k, hr_gt, mem_range.mp hk_range, ?_, u₂, hu₂_s, hu₂_norm, hc₂⟩
  intro u hu d hd hcud
  have hpair : (u, d) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_range.mpr hd⟩, hcud⟩
  have hle : ‖u‖ ≤ r := le_max' R _ (mem_image_of_mem _ hpair)
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_max' D _ (mem_image_of_mem _ (mem_filter.mpr ⟨hpair, heq⟩))⟩

/-- `lemma72` with automatic selection of the maximal growing order `(r, k)`. -/
theorem lemma72_of_decomposition {s : Finset ℂ} {p : ℂ → V} {n : ℕ} {v : V}
    {slack : ℕ → ℝ} {e : ℕ → ℂ}
    (hv : v = ∑ u ∈ s, p u)
    (hnil : ∀ u ∈ s, (shift T u ^ n) (p u) = 0)
    (hgrow : ∃ u ∈ s, ∃ d < n, 1 < ‖u‖ ∧ rowCoeff T G p u d ≠ 0)
    (hslack : ∀ᶠ t in atTop, (slack t : ℂ) = e t + G ((T ^ t) v))
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t) :
    ∃ (r : ℝ) (k : ℕ),
      1 < r ∧ k < n ∧ MaxOrder s n (rowCoeff T G p) r k ∧
      (r : ℂ) ∈ s ∧ (∃ y : V, y ≠ 0 ∧ T y = (r : ℂ) • y) ∧
      0 < (rowCoeff T G p r k).re ∧ (rowCoeff T G p r k).im = 0 := by
  obtain ⟨r, k, hr, hk, hmax, hn⟩ := exists_maxOrder_of_decomposition hgrow
  obtain ⟨hrs, heig, hpos, him⟩ := lemma72 T G hv hnil hr hk hmax hn hslack he hg
  exact ⟨r, k, hr, hk, hmax, hrs, heig, hpos, him⟩

section Finite

variable [FiniteDimensional ℂ V]

theorem rowCoeff_primaryPart_eq_zero_of_notMem {v : V} {u : ℂ} {d : ℕ}
    (hu : u ∉ primarySupport T v) :
    rowCoeff T G (fun u => primaryPart T u v) u d = 0 := by
  rw [rowCoeff, primaryPart_eq_zero_of_notMem T hu, map_zero, map_zero]

theorem rowCoeff_primaryPart_eq_zero_of_finrank_le {v : V} {u : ℂ} {d : ℕ}
    (hd : Module.finrank ℂ V ≤ d) :
    rowCoeff T G (fun u => primaryPart T u v) u d = 0 := by
  rw [rowCoeff, Module.End.pow_map_zero_of_le hd (primaryPart_shift_pow T u v), map_zero]

/-- Unconditional finite-dimensional Lemma 72: no explicit primary
decomposition, nilpotence bound, or leading order `(r, k)` need be supplied. -/
theorem lemma72_finite {v : V} {slack : ℕ → ℝ} {e : ℕ → ℂ}
    (hslack : ∀ᶠ t in atTop, (slack t : ℂ) = e t + G ((T ^ t) v))
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t)
    (hgrow : ∃ (u : ℂ) (d : ℕ),
      1 < ‖u‖ ∧ rowCoeff T G (fun u => primaryPart T u v) u d ≠ 0) :
    ∃ (r : ℝ) (k : ℕ),
      1 < r ∧
      (∃ y : V, y ≠ 0 ∧ T y = (r : ℂ) • y) ∧
      0 < (rowCoeff T G (fun u => primaryPart T u v) r k).re ∧
      (rowCoeff T G (fun u => primaryPart T u v) r k).im = 0 := by
  obtain ⟨u, d, hu_gt, hne⟩ := hgrow
  have hu_mem : u ∈ primarySupport T v := by
    by_contra hnot
    exact hne (rowCoeff_primaryPart_eq_zero_of_notMem T G hnot)
  have hd_lt : d < Module.finrank ℂ V := by
    by_contra hle
    exact hne (rowCoeff_primaryPart_eq_zero_of_finrank_le T G (Nat.le_of_not_lt hle))
  obtain ⟨r, k, hr, _, _, _, heig, hpos, him⟩ :=
    lemma72_of_decomposition T G (sum_primaryPart T v).symm
      (fun u _ => primaryPart_shift_pow T u v)
      ⟨u, hu_mem, d, hd_lt, hu_gt, hne⟩ hslack he hg
  exact ⟨r, k, hr, heig, hpos, him⟩

end Finite

end UnconditionalLemma72

section RealMatrixSymmetry

variable {n : ℕ}

/-- Real vector embedded into `Fin n → ℂ`. -/
def realVec (x : Fin n → ℝ) : Fin n → ℂ := fun i => (x i : ℂ)

/-- Real guard row viewed as a complex linear functional on `Fin n → ℂ`. -/
def realRowLinear (g : Fin n → ℝ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun w := ∑ i, (g i : ℂ) * w i
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl (fun i _ => by ring)

/-- Real matrix viewed as a complex linear endomorphism of `Fin n → ℂ`. -/
def realMatEnd (M : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (Fin n → ℂ) :=
  (M.map Complex.ofReal).toLin'

@[simp]
theorem star_realVec (x : Fin n → ℝ) : star (realVec x) = realVec x := by
  ext i
  simp [realVec]

theorem realRowLinear_realVec (g y : Fin n → ℝ) :
    realRowLinear g (realVec y) = ((g ⬝ᵥ y : ℝ) : ℂ) := by
  simp [realRowLinear, realVec, dotProduct]

theorem realRowLinear_star (g : Fin n → ℝ) (w : Fin n → ℂ) :
    realRowLinear g (star w) = star (realRowLinear g w) := by
  simp [realRowLinear, Complex.conj_ofReal]

theorem realMatEnd_realVec (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    realMatEnd M (realVec x) = realVec (M *ᵥ x) := by
  ext i
  simp [realMatEnd, realVec, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

theorem realMatEnd_pow_realVec (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℕ) :
    (realMatEnd M ^ t) (realVec x) = realVec ((M ^ t) *ᵥ x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, ih, realMatEnd_realVec,
      pow_succ', Matrix.mulVec_mulVec]

theorem star_realMatEnd (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    star (realMatEnd M w) = realMatEnd M (star w) := by
  ext i
  simp [realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Complex.conj_ofReal]

theorem star_shift_realMatEnd (M : Matrix (Fin n) (Fin n) ℝ) (u : ℂ) (w : Fin n → ℂ) :
    star (shift (realMatEnd M) u w) = shift (realMatEnd M) (star u) (star w) := by
  simp [shift, star_realMatEnd, star_sub]

theorem star_shift_pow_realMatEnd (M : Matrix (Fin n) (Fin n) ℝ)
    (u : ℂ) (d : ℕ) (w : Fin n → ℂ) :
    star ((shift (realMatEnd M) u ^ d) w) = (shift (realMatEnd M) (star u) ^ d) (star w) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      star_shift_realMatEnd, ih]

theorem star_mem_maxGenEigenspace_realMatEnd (M : Matrix (Fin n) (Fin n) ℝ)
    {u : ℂ} {w : Fin n → ℂ} (hw : w ∈ (realMatEnd M).maxGenEigenspace u) :
    star w ∈ (realMatEnd M).maxGenEigenspace (star u) := by
  rw [mem_maxGenEigenspace_iff_shift_pow] at hw ⊢
  rw [← star_shift_pow_realMatEnd, hw, star_zero]

/-- Conjugation symmetry of canonical generalized eigencomponents for a real
matrix and real starting vector. -/
theorem primaryPart_conj (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (u : ℂ) :
    primaryPart (realMatEnd M) (star u) (realVec x) =
      star (primaryPart (realMatEnd M) u (realVec x)) := by
  classical
  let T := realMatEnd M
  let v := realVec x
  let s := primarySupport T v
  let s' : Finset ℂ := s.image star
  let q : ℂ → (Fin n → ℂ) := fun z => star (primaryPart T (star z) v)
  have hsum : v = ∑ z ∈ s', q z := by
    rw [Finset.sum_image (fun a _ b _ h => star_injective h)]
    calc
      v = star v := (star_realVec x).symm
      _ = star (∑ z ∈ s, primaryPart T z v) := by rw [sum_primaryPart T v]
      _ = ∑ z ∈ s, star (primaryPart T z v) := by rw [star_sum]
      _ = ∑ z ∈ s, q (star z) := by
        refine sum_congr rfl (fun z _ => ?_)
        simp [q]
  have hmem : ∀ z ∈ s', q z ∈ T.maxGenEigenspace z := by
    intro z _
    simpa [q] using star_mem_maxGenEigenspace_realMatEnd M (primaryPart_mem T (star z) v)
  obtain ⟨huniq_in, huniq_out⟩ := primaryPart_unique T hsum hmem
  by_cases hu : star u ∈ s'
  · have h := huniq_in (star u) hu
    simpa [q] using h.symm
  · have hu_s : u ∉ s := fun h => hu (mem_image.mpr ⟨u, h, rfl⟩)
    rw [huniq_out (star u) hu, primaryPart_eq_zero_of_notMem T hu_s, star_zero]

/-- Conjugation symmetry of Jordan row coefficients for real matrices, rows,
and starting vectors. -/
theorem rowCoeff_conj (M : Matrix (Fin n) (Fin n) ℝ) (g x : Fin n → ℝ)
    (u : ℂ) (d : ℕ) :
    rowCoeff (realMatEnd M) (realRowLinear g)
        (fun z => primaryPart (realMatEnd M) z (realVec x)) (star u) d =
      star (rowCoeff (realMatEnd M) (realRowLinear g)
        (fun z => primaryPart (realMatEnd M) z (realVec x)) u d) := by
  simp only [rowCoeff]
  rw [primaryPart_conj, ← star_shift_pow_realMatEnd, realRowLinear_star]

/-- Jordan row coefficients at real eigenvalues are real. -/
theorem rowCoeff_real_im (M : Matrix (Fin n) (Fin n) ℝ) (g x : Fin n → ℝ)
    (r : ℝ) (d : ℕ) :
    (rowCoeff (realMatEnd M) (realRowLinear g)
      (fun z => primaryPart (realMatEnd M) z (realVec x)) (r : ℂ) d).im = 0 := by
  have h := rowCoeff_conj M g x (r : ℂ) d
  rw [Complex.star_def, Complex.conj_ofReal] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Extracting a nonzero real eigenvector from a complex eigenvector of a real
matrix at a real eigenvalue. -/
theorem real_eigenvector_of_realMatEnd (M : Matrix (Fin n) (Fin n) ℝ)
    {r : ℝ} {y : Fin n → ℂ} (hy : y ≠ 0) (heig : realMatEnd M y = (r : ℂ) • y) :
    ∃ y₀ : Fin n → ℝ, y₀ ≠ 0 ∧ M *ᵥ y₀ = r • y₀ := by
  have hre : M *ᵥ (fun i => (y i).re) = r • (fun i => (y i).re) := by
    ext i
    have h := congrArg Complex.re (congrFun heig i)
    simpa [realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  have him : M *ᵥ (fun i => (y i).im) = r • (fun i => (y i).im) := by
    ext i
    have h := congrArg Complex.im (congrFun heig i)
    simpa [realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  by_cases hre0 : (fun i => (y i).re) = 0
  · refine ⟨fun i => (y i).im, ?_, him⟩
    intro him0
    apply hy
    ext i
    exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
  · exact ⟨fun i => (y i).re, hre0, hre⟩

/-- Unconditional Lemma 72 for a real matrix `M`, real row `g`, and real
initial vector `x`, producing a positive real eigenvalue `r > 1` with a real
eigenvector and a positive real leading Jordan coefficient. -/
theorem lemma72_matrix (M : Matrix (Fin n) (Fin n) ℝ) (g x : Fin n → ℝ)
    {slack : ℕ → ℝ} {e : ℕ → ℂ}
    (hslack : ∀ᶠ t in atTop, (slack t : ℂ) = e t + ((g ⬝ᵥ ((M ^ t) *ᵥ x) : ℝ) : ℂ))
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t)
    (hgrow : ∃ (u : ℂ) (d : ℕ),
      1 < ‖u‖ ∧ rowCoeff (realMatEnd M) (realRowLinear g)
        (fun z => primaryPart (realMatEnd M) z (realVec x)) u d ≠ 0) :
    ∃ (r : ℝ) (k : ℕ),
      1 < r ∧
      (∃ y : Fin n → ℝ, y ≠ 0 ∧ M *ᵥ y = r • y) ∧
      0 < (rowCoeff (realMatEnd M) (realRowLinear g)
        (fun z => primaryPart (realMatEnd M) z (realVec x)) r k).re ∧
      (rowCoeff (realMatEnd M) (realRowLinear g)
        (fun z => primaryPart (realMatEnd M) z (realVec x)) r k).im = 0 := by
  have hslack' : ∀ᶠ t in atTop,
      (slack t : ℂ) = e t + realRowLinear g ((realMatEnd M ^ t) (realVec x)) := by
    refine hslack.mono (fun t ht => ?_)
    rw [realMatEnd_pow_realVec, realRowLinear_realVec]
    exact ht
  obtain ⟨r, k, hr, ⟨y, hy0, heig⟩, hpos, him⟩ :=
    lemma72_finite (realMatEnd M) (realRowLinear g) hslack' he hg hgrow
  exact ⟨r, k, hr, real_eigenvector_of_realMatEnd M hy0 heig, hpos, him⟩

/-- Unconditional Lemma 72 for a rational matrix `M`, rational row `g`, and
rational initial vector `x`. -/
theorem lemma72_rat_matrix (M : Matrix (Fin n) (Fin n) ℚ) (g x : Fin n → ℚ)
    {slack : ℕ → ℝ} {e : ℕ → ℂ}
    (hslack : ∀ᶠ t in atTop,
      (slack t : ℂ) = e t + (((g ⬝ᵥ ((M ^ t) *ᵥ x) : ℚ) : ℝ) : ℂ))
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t)
    (hgrow : ∃ (u : ℂ) (d : ℕ),
      1 < ‖u‖ ∧ rowCoeff (realMatEnd (M.map Rat.cast))
        (realRowLinear (fun i => (g i : ℝ)))
        (fun z => primaryPart (realMatEnd (M.map Rat.cast)) z
          (realVec (fun i => (x i : ℝ)))) u d ≠ 0) :
    ∃ (r : ℝ) (k : ℕ),
      1 < r ∧
      (∃ y : Fin n → ℝ, y ≠ 0 ∧ (M.map (Rat.cast : ℚ → ℝ)) *ᵥ y = r • y) ∧
      0 < (rowCoeff (realMatEnd (M.map Rat.cast))
        (realRowLinear (fun i => (g i : ℝ)))
        (fun z => primaryPart (realMatEnd (M.map Rat.cast)) z
          (realVec (fun i => (x i : ℝ)))) r k).re ∧
      (rowCoeff (realMatEnd (M.map Rat.cast))
        (realRowLinear (fun i => (g i : ℝ)))
        (fun z => primaryPart (realMatEnd (M.map Rat.cast)) z
          (realVec (fun i => (x i : ℝ)))) r k).im = 0 := by
  have hmap_pow : ∀ k : ℕ,
      (M ^ k).map (Rat.cast : ℚ → ℝ) = (M.map (Rat.cast : ℚ → ℝ)) ^ k := by
    intro k
    induction k with
    | zero =>
      ext i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      ext i j
      simp [Matrix.mul_apply]
  have hslack' : ∀ᶠ t in atTop, (slack t : ℂ) =
      e t + (((fun i => (g i : ℝ)) ⬝ᵥ (((M.map (Rat.cast : ℚ → ℝ)) ^ t) *ᵥ
        (fun i => (x i : ℝ))) : ℝ) : ℂ) := by
    refine hslack.mono (fun t ht => ?_)
    have hcast : ((g ⬝ᵥ ((M ^ t) *ᵥ x) : ℚ) : ℝ) =
        (fun i => (g i : ℝ)) ⬝ᵥ
          (((M.map (Rat.cast : ℚ → ℝ)) ^ t) *ᵥ (fun i => (x i : ℝ))) := by
      rw [← hmap_pow t]
      simp [dotProduct, Matrix.mulVec]
    rwa [← hcast]
  exact lemma72_matrix (M.map Rat.cast) (fun i => (g i : ℝ))
    (fun i => (x i : ℝ)) hslack' he hg hgrow

end RealMatrixSymmetry

end SLC.Spectral
