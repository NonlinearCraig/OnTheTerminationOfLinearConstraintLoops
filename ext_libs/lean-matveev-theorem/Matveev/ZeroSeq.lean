module

public import Matveev.ZeroStall
public import Matveev.ZeroSub
public import Matveev.ZeroReg
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The regular sequence for the subgroup of the stabilizer

`docs/blueprint/zero-estimate.md`, Steps 3 and 4.

* `exists_basis`: the subgroup `sub M e` is given by a basis `l` of a saturated lattice, and `chain`: its ideal has a chain as in
  `ZeroReg.lean`, of length `ν + 1` or `ν`.
* `exists_seq`: choice of a sequence in a space of polynomials, by avoiding finitely many primes.
* `Tower.Stall.exists_regular`: for the subgroup `H` of the stabilizer there are `r' = ht I(H)` polynomials of the form
  `Σ f(·c)`, `f ∈ T_{r−1}`, `c ∈ C`, that form a regular sequence at all the primes `I(γ^x H)`, `x ≤ X_{r−1}`.
-/

@[expose] public section

open MvPolynomial
open scoped Pointwise

namespace Matveev.Zero

section ChainComap

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- A chain can be transported by an automorphism. -/
lemma Chain.comap {h : Ideal R} {r : ℕ} {a : ℕ → Ideal R} {y : ℕ → R} (c : Chain h r a y) (σ : R ≃+* R) :
    Chain (h.comap σ) r (fun k ↦ (a k).comap σ) (fun k ↦ σ.symm (y k)) where
  prime k hk := by
    have := c.prime k hk
    exact Ideal.comap_isPrime (a k) _
  le k hk := Ideal.comap_mono (c.le k hk)
  last := by rw [c.last]
  notMem k hk := by
    rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    exact c.notMem k hk
  mem k hk j hj := by
    rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]
    exact c.mem k hk j hj
  gen k hk b hb := by
    obtain ⟨s, hs, hsb⟩ := c.gen k hk (σ b) hb
    refine ⟨σ.symm s, ?_, ?_⟩
    · rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]
      exact hs
    · have h1 : Ideal.span (y '' {j | j < k}) ≤
          (Ideal.span ((fun k ↦ σ.symm (y k)) '' {j | j < k})).comap σ.symm := by
        rw [Ideal.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact Ideal.subset_span ⟨j, hj, rfl⟩
      have h2 := h1 hsb
      rw [Ideal.mem_comap, map_mul, RingHom.coe_coe, RingEquiv.symm_apply_apply] at h2
      exact h2

end ChainComap

variable {ι : Type*} [Fintype ι]

section Basis

lemma sub_congr {M N : Set (ι → ℤ)} (h : perp M = perp N) (e : Prop) : sub M e = sub N e := by
  ext g
  rw [mem_sub, mem_sub, h]

lemma sub_false {M : Set (ι → ℤ)} {e : Prop} (he : ¬ e) : sub M e = sub M False := by
  ext g
  rw [mem_sub, mem_sub]
  constructor
  · rintro ⟨a, w, h1, h2, -⟩
    exact ⟨a, w, h1, h2, fun h ↦ h.elim⟩
  · rintro ⟨a, w, h1, h2, -⟩
    exact ⟨a, w, h1, h2, fun h ↦ absurd h he⟩

lemma sub_le {M N : Set (ι → ℤ)} {e e' : Prop} (h : perp N ≤ perp M) (he : e → e') : sub N e' ≤ sub M e := by
  rintro _ ⟨a, w, rfl, hw, ha⟩
  exact ⟨a, w, rfl, h hw, fun h ↦ ha (he h)⟩

/-- A basis of the saturated lattice. -/
theorem exists_basis (M : Set (ι → ℤ)) : ∃ (ν : ℕ) (l : Fin ν → ι → ℤ), LinearIndependent ℤ l ∧
    perp (Set.range l) = perp M ∧
    ∀ x : ι → ℤ, (∀ w ∈ perp M, dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l) := by
  -- the saturated lattice
  let Λ : Submodule ℤ (ι → ℤ) :=
    { carrier := {x | ∀ w ∈ perp M, dot x w = 0}
      zero_mem' := fun w _ ↦ by simp [dot]
      add_mem' := fun ha hb w hw ↦ by rw [add_dot, ha w hw, hb w hw, add_zero]
      smul_mem' := fun c x hx w hw ↦ by rw [smul_dot, hx w hw, mul_zero] }
  have hΛ : ∀ x, x ∈ Λ ↔ ∀ w ∈ perp M, dot x w = 0 := fun _ ↦ Iff.rfl
  set b := Module.finBasis ℤ Λ with hb
  refine ⟨_, fun i ↦ (b i : ι → ℤ), ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' Λ.subtype (Submodule.ker_subtype _)
  · have hspan : ∀ x ∈ Λ, x ∈ Submodule.span ℤ (Set.range fun i ↦ (b i : ι → ℤ)) := by
      intro x hx
      have h1 := b.sum_repr ⟨x, hx⟩
      have h2 := congrArg Λ.subtype h1
      simp only [map_sum, map_smul, Submodule.coe_subtype] at h2
      rw [← h2]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    apply le_antisymm
    · intro w hw l hl
      have h1 := hspan l ((hΛ l).mpr fun w hw ↦ hw l hl)
      clear hl
      induction h1 using Submodule.span_induction with
      | mem x hx => exact hw x hx
      | zero => simp [dot]
      | add x y _ _ hx hy => rw [add_dot, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_dot, hx, mul_zero]
    · rintro w hw _ ⟨i, rfl⟩
      exact (hΛ _).mp (b i).2 w hw
  · intro x hx
    have h1 := b.sum_repr ⟨x, (hΛ x).mpr hx⟩
    have h2 := congrArg Λ.subtype h1
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h2
    rw [← h2]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The vectors orthogonal to a set and those orthogonal to its span. -/
lemma dot_eq_zero_of_mem_span {M : Set (ι → ℤ)} {x : ι → ℤ} (hx : x ∈ Submodule.span ℤ M) {w : ι → ℂ}
    (hw : w ∈ perp M) : dot x w = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => simp [dot]
  | add x y _ _ hx hy => rw [add_dot, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_dot, hx, mul_zero]

variable {ν : ℕ} (l : Fin ν → ι → ℤ)

/-- The first `k` vectors. -/
def pre (k : ℕ) : Set (ι → ℤ) := l '' {i | (i : ℕ) < k}

omit [Fintype ι] in
lemma pre_subset (k : ℕ) : pre l k ⊆ Set.range l := Set.image_subset_range _ _

omit [Fintype ι] in
lemma pre_eq : pre l ν = Set.range l := by
  rw [pre, ← Set.image_univ]
  congr 1
  ext i
  simp

variable {l}

/-- The first vectors of a basis of a saturated lattice span a saturated lattice. -/
lemma pre_primitive (hl : LinearIndependent ℤ l)
    (hprim : ∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l))
    (k : ℕ) (x : ι → ℤ) (hx : ∀ w ∈ perp (pre l k), dot x w = 0) : x ∈ Submodule.span ℤ (pre l k) := by
  have h1 := hprim x fun w hw ↦ hx w (perp_anti (pre_subset l k) hw)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h1
  obtain ⟨q, hq, hqx⟩ := exists_smul_mem_span hx
  -- the coefficients of a multiple vanish from `k` on
  rw [pre, Finsupp.mem_span_image_iff_linearCombination] at hqx
  obtain ⟨d, hd, hdx⟩ := hqx
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℤ (l i))] at hdx
  have h2 : ∑ i, (q * c i - d i) • l i = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [hdx, sub_self]
  have h3 := Fintype.linearIndependent_iff.mp hl _ h2
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hik, rfl⟩)
  · have h4 : d i = 0 := by
      by_contra hne
      exact hik (hd (Finsupp.mem_support_iff.mpr hne))
    have h5 := h3 i
    rw [h4, sub_zero] at h5
    rw [(mul_eq_zero.mp h5).resolve_left hq, zero_smul]
    exact zero_mem _

open Classical in
/-- The codimension of the subgroup. -/
noncomputable def codim (ν : ℕ) (e : Prop) : ℕ := ν + if e then 1 else 0

open Classical in
/-- The primes of the chain. -/
noncomputable def chainI (l : Fin ν → ι → ℤ) (e : Prop) (k : ℕ) : Ideal (R ι) :=
  if k ≤ ν then I (sub (pre l k) False : Set (G ι)) else I (sub (Set.range l) e : Set (G ι))

open Classical in
/-- The equations of the chain. -/
noncomputable def chainY (l : Fin ν → ι → ℤ) (k : ℕ) : R ι :=
  if h : k < ν then binom (l ⟨k, h⟩) else X none

omit [Fintype ι] in
lemma I_mono_le {A B : Subgroup (G ι)} (h : A ≤ B) : I (B : Set (G ι)) ≤ I (A : Set (G ι)) := I_anti h

/-- The chain of the ideal of a connected subgroup. -/
theorem chain (hl : LinearIndependent ℤ l)
    (hprim : ∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l))
    (e : Prop) : Chain (I (sub (Set.range l) e : Set (G ι))) (codim ν e) (chainI l e) (chainY l) := by
  classical
  have hcod : codim ν e = ν + if e then 1 else 0 := rfl
  have hle : ∀ k ≤ codim ν e, chainI l e k ≤ I (sub (Set.range l) e : Set (G ι)) := by
    intro k _
    rw [chainI]
    split_ifs
    · exact I_mono_le (sub_le (perp_anti (pre_subset l k)) fun h ↦ h.elim)
    · exact le_rfl
  refine ⟨fun k _ ↦ ?_, hle, ?_, fun k hk ↦ ?_, fun k hk j hj ↦ ?_, fun k hk b hb ↦ ?_⟩
  · rw [chainI]
    split_ifs <;> exact isPrime_I_sub _ _
  · rw [chainI]
    by_cases he : e
    · rw [ite_eq_right (by rw [hcod, ite_eq_left he]; omega)]
    · rw [ite_eq_left (by rw [hcod, ite_eq_right he]; omega), hcod, ite_eq_right he, add_zero, pre_eq,
        sub_false he]
  · by_cases hkν : k < ν
    · rw [chainI, ite_eq_left hkν.le, chainY, dite_eq_left hkν]
      intro hmem
      have h1 : ∀ g ∈ sub (pre l k) False, chi' (l ⟨k, hkν⟩) g = 1 := fun g hg ↦
        ev_binom_eq_zero.mp (hmem g hg)
      have h2 := pre_primitive hl hprim k _ (chi'_sub_iff.mp h1)
      exact hl.notMem_span_image (s := {i | (i : ℕ) < k}) (x := ⟨k, hkν⟩) (by simp) h2
    · have he : e := by
        by_contra he
        rw [hcod, ite_eq_right he] at hk
        omega
      have hk' : k = ν := by
        rw [hcod, ite_eq_left he] at hk
        omega
      rw [chainI, ite_eq_left hk'.le, chainY, dite_eq_right hkν]
      intro hmem
      obtain ⟨x, hx, hx0⟩ := exists_add_ne_zero (M := pre l k) (e := False) id
      exact hx0 (by simpa [add] using hmem x hx)
  · by_cases hkν : k ≤ ν
    · rw [chainI, ite_eq_left hkν, chainY, dite_eq_left (by omega : j < ν)]
      rintro _ ⟨a, w, rfl, hw, -⟩
      rw [ev_binom_eq_zero]
      have h0 : ∀ g ∈ sub (pre l k) False, chi' (l ⟨j, by omega⟩) g = 1 :=
        chi'_sub_iff.mpr fun w hw ↦ mem_perp.mp hw _ ⟨⟨j, by omega⟩, hj, rfl⟩
      exact h0 _ (expPt_mem hw fun h ↦ h.elim)
    · have he : e := by
        by_contra he
        rw [hcod, ite_eq_right he] at hk
        omega
      rw [chainI, ite_eq_right hkν, chainY]
      rintro _ ⟨a, w, rfl, hw, ha⟩
      split_ifs with hjν
      · rw [ev_binom_eq_zero]
        have h0 : ∀ g ∈ sub (Set.range l) e, chi' (l ⟨j, hjν⟩) g = 1 :=
          chi'_sub_iff.mpr fun w hw ↦ mem_perp.mp hw _ ⟨⟨j, hjν⟩, rfl⟩
        exact h0 _ (expPt_mem hw ha)
      · rw [ev_X_none]
        exact ha he
  · have hmono : ∀ N : ℕ, (mono : R ι) ^ N ∉ I (sub (Set.range l) e : Set (G ι)) := by
      intro N hmem
      have h1 := hmem 1 (sub (Set.range l) e).one_mem
      rw [map_pow] at h1
      exact pow_ne_zero N (ev_mono_ne_zero 1) h1
    by_cases hkν : k ≤ ν
    · rw [chainI, ite_eq_left hkν] at hb
      obtain ⟨N, hN⟩ := exists_pow_mul_mem (pre_primitive hl hprim k) hb
      refine ⟨mono ^ N, hmono N, ?_⟩
      refine (Ideal.span_le.mpr ?_) hN
      rintro p (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨h, -⟩)
      · have hi' : (i : ℕ) < k := hi
        refine Ideal.subset_span ⟨i, hi', ?_⟩
        rw [chainY, dite_eq_left i.2]
      · exact h.elim
    · have he : e := by
        by_contra he
        rw [hcod, ite_eq_right he] at hk
        omega
      rw [chainI, ite_eq_right hkν] at hb
      obtain ⟨N, hN⟩ := exists_pow_mul_mem hprim hb
      refine ⟨mono ^ N, hmono N, ?_⟩
      refine (Ideal.span_le.mpr ?_) hN
      rintro p (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨-, rfl⟩)
      · refine Ideal.subset_span ⟨i, ?_, ?_⟩
        · have := i.2
          show (i : ℕ) < k
          omega
        · rw [chainY, dite_eq_left i.2]
      · refine Ideal.subset_span ⟨ν, ?_, ?_⟩
        · show ν < k
          omega
        · rw [chainY, dite_eq_right (lt_irrefl ν)]

end Basis

section Avoid

/-- **Choice of a sequence** by avoiding finitely many primes. -/
theorem exists_seq (F : Submodule ℂ (R ι)) (P : Set (Ideal (R ι))) (r : ℕ)
    (hP : ∀ h ∈ P, h.IsPrime ∧ h.height = r ∧
      ∀ q : Ideal (R ι), q.IsPrime → q ≤ h → (∀ f ∈ F, f ∈ q) → q = h) (i : ℕ) (hi : i ≤ r) :
    ∃ fs : List (R ι), fs.length = i ∧ (∀ f ∈ fs, f ∈ F) ∧
      ∀ q : Ideal (R ι), q.IsPrime → (∃ h ∈ P, q ≤ h) → (∀ f ∈ fs, f ∈ q) → (i : ℕ∞) ≤ q.height := by
  induction i with
  | zero => exact ⟨[], rfl, by simp, fun _ _ _ _ ↦ zero_le⟩
  | succ i ih =>
    obtain ⟨fs, hlen, hF, hq⟩ := ih (by omega)
    -- the minimal primes to avoid
    set B : Set (Ideal (R ι)) := {q ∈ (Ideal.ofList fs).minimalPrimes | ¬ ∀ f ∈ F, f ∈ q} with hB
    have hBfin : B.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing (R ι) (Ideal.ofList fs)).subset fun q h ↦ h.1
    set s : Set (Submodule ℂ F) := (fun q : Ideal (R ι) ↦ (q.restrictScalars ℂ).comap F.subtype) '' B with hs
    have hsfin : s.Finite := hBfin.image _
    have htop : ⊤ ∉ s := by
      rintro ⟨q, hqB, hqtop⟩
      refine hqB.2 fun f hf ↦ ?_
      have h1 : (⟨f, hf⟩ : F) ∈ (q.restrictScalars ℂ).comap F.subtype := by
        have hqtop' : (q.restrictScalars ℂ).comap F.subtype = ⊤ := hqtop
        rw [hqtop']; trivial
      exact h1
    have hne := Subspace.biUnion_ne_univ_of_top_notMem (s := hsfin.toFinset) (by simpa using htop)
    obtain ⟨f, hf⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
    simp only [Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset] at hf
    refine ⟨fs ++ [(f : R ι)], by simp [hlen], ?_, ?_⟩
    · intro g hg
      rw [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact hF g hg
      · exact f.2
    · rintro q hqp ⟨h, hhP, hqh⟩ hqf
      have hle : Ideal.ofList fs ≤ q := Ideal.span_le.mpr fun g hg ↦ hqf g (by
        rw [List.mem_append]; exact Or.inl hg)
      obtain ⟨q₀, hq₀, hq₀q⟩ := Ideal.exists_minimalPrimes_le hle
      have hq₀p : q₀.IsPrime := hq₀.1.1
      have hq₀f : ∀ g ∈ fs, g ∈ q₀ := fun g hg ↦ hq₀.1.2 (Ideal.subset_span hg)
      have h1 := hq q₀ hq₀p ⟨h, hhP, hq₀q.trans hqh⟩ hq₀f
      obtain ⟨hhp, hhh, hhmin⟩ := hP h hhP
      by_cases hall : ∀ g ∈ F, g ∈ q₀
      · have h2 := hhmin q₀ hq₀p (hq₀q.trans hqh) hall
        have h3 : h.height ≤ q.height := Ideal.height_mono (h2 ▸ hq₀q)
        rw [hhh] at h3
        exact le_trans (by exact_mod_cast hi) h3
      · have h2 : (f : R ι) ∉ q₀ := fun hmem ↦ hf _ ⟨q₀, ⟨hq₀, hall⟩, rfl⟩ hmem
        have h3 : q₀ < q := lt_of_le_of_ne hq₀q fun heq ↦ h2 (by
          rw [heq]
          exact hqf _ (by simp))
        have h4 := Ideal.height_add_one_le_of_lt_of_isPrime h3
        push_cast
        exact (add_le_add_left h1 1).trans h4

end Avoid

namespace Tower

variable {t : Tower ι} {r : ℕ} {C : Set (G ι)}

/-- The space of the functions `g ↦ f(gc)`, `f ∈ T_{r−1}`, `c ∈ C`. -/
noncomputable def space (t : Tower ι) (r : ℕ) (C : Set (G ι)) : Submodule ℂ (R ι) :=
  Submodule.span ℂ {p | ∃ f ∈ t.T (r - 1), ∃ c ∈ C, p = tr c f}

/-- The prime ideal of `γ^x H`. -/
noncomputable def coset (t : Tower ι) (S : Subgroup (G ι)) (x : ℕ) : Ideal (R ι) :=
  I (t.γ ^ x • (conn S : Set (G ι)))

lemma coset_isPrime (t : Tower ι) (S : Subgroup (G ι)) (x : ℕ) : (t.coset S x).IsPrime :=
  isPrime_I_smul _ (isPrime_I_sub _ _)

/-- The primes `I(γ^x H)` are minimal over the space. -/
lemma Stall.eq_coset (h : t.Stall r C) {x : ℕ} (hx : x ≤ t.X (r - 1)) {q : Ideal (R ι)} (hq : q.IsPrime)
    (hqh : q ≤ t.coset (stab C) x) (hF : ∀ f ∈ t.space r C, f ∈ q) : q = t.coset (stab C) x := by
  set H := conn (stab C) with hH
  have hpt : t.γ ^ x ∈ t.γ ^ x • (H : Set (G ι)) := by
    have := Set.smul_mem_smul_set (a := t.γ ^ x) H.one_mem
    rwa [smul_eq_mul, mul_one] at this
  have hqp : q ≤ I {t.γ ^ x} := hqh.trans (I_anti (Set.singleton_subset_iff.mpr hpt))
  have hIV := I_V hq hqp
  set Z := V (q : Set (R ι)) with hZ
  have hHZ : t.γ ^ x • (H : Set (G ι)) ⊆ Z := fun g hg f hf ↦ hqh hf g hg
  have hsub : Z ⊆ t.γ ^ x • (stab C : Set (G ι)) := by
    refine h.subset_of_irreducible hx (by rw [hIV]; exact hq) (fun g hg f hf ↦ ?_)
      ⟨1, (stab C).one_mem, by rw [mul_one]; exact hHZ hpt⟩
    rintro _ ⟨c, hc, rfl⟩
    have h1 := hg _ (hF _ (Submodule.subset_span ⟨f, hf, c, hc, rfl⟩))
    rw [ev_tr, mul_comm] at h1
    exact h1
  -- translate back
  set Z' := (t.γ ^ x)⁻¹ • Z with hZ'
  have hZZ : Z = t.γ ^ x • Z' := by rw [hZ', smul_inv_smul]
  have h1 : (H : Set (G ι)) ⊆ Z' := by
    have := Set.smul_set_mono (a := (t.γ ^ x)⁻¹) hHZ
    rwa [inv_smul_smul] at this
  have h2 : Z' ⊆ stab C := by
    have := Set.smul_set_mono (a := (t.γ ^ x)⁻¹) hsub
    rwa [inv_smul_smul] at this
  have h3 := I_eq_of_between (isPrime_I_smul _ (by rw [hIV]; exact hq)) h1 h2
  rw [coset, I_smul, ← hH, ← h3, ← I_smul, ← hZZ, hIV]

/-- **Step 4**: the regular sequence. -/
theorem Stall.exists_regular (h : t.Stall r C) : ∃ (ν : ℕ) (l : Fin ν → ι → ℤ),
    LinearIndependent ℤ l ∧
    (∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l)) ∧
    conn (stab C) = sub (Set.range l) (AddZero (stab C)) ∧
    r ≤ codim ν (AddZero (stab C)) ∧
    ∃ fs : List (R ι), fs.length = codim ν (AddZero (stab C)) ∧ (∀ f ∈ fs, f ∈ t.space r C) ∧
      ∀ x ≤ t.X (r - 1), ∀ (i : ℕ) (hi : i < fs.length) (g : R ι),
        (∃ s ∉ t.coset (stab C) x, s * (fs[i] * g) ∈ Ideal.ofList (fs.take i)) →
        ∃ s ∉ t.coset (stab C) x, s * g ∈ Ideal.ofList (fs.take i) := by
  obtain ⟨ν, l, hl, hperp, hprim'⟩ := exists_basis (trivChars (stab C))
  have hprim : ∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) →
      x ∈ Submodule.span ℤ (Set.range l) := fun x hx ↦ hprim' x (by rw [← hperp]; exact hx)
  set e := AddZero (stab C) with he
  have hconn : conn (stab C) = sub (Set.range l) e := sub_congr hperp.symm e
  have c := chain hl hprim e
  have hcx : ∀ x, t.coset (stab C) x =
      (I (sub (Set.range l) e : Set (G ι))).comap (trEquiv (t.γ ^ x)) := fun x ↦ by
    rw [coset, hconn, I_smul]
  have hheight : ∀ x, (t.coset (stab C) x).height = codim ν e := fun x ↦ by
    rw [coset, height_I_smul, hconn]
    exact c.height
  refine ⟨ν, l, hl, hprim, hconn, ?_, ?_⟩
  · -- `cH ⊆ C`
    obtain ⟨z, -, hz⟩ := h.point
    have h1 : t.γ ^ z • (conn (stab C) : Set (G ι)) ⊆ C := by
      rintro _ ⟨s, hs, rfl⟩
      have h2 : s ∈ stab C := conn_le h.stab_closed hs
      have h3 := Set.smul_mem_smul_set (a := s) hz
      rw [mem_stab.mp h2, smul_eq_mul, mul_comm] at h3
      exact h3
    have h2 := Ideal.height_mono (I_anti h1)
    have h3 := hheight z
    rw [coset] at h3
    rw [h.height, h3] at h2
    exact_mod_cast h2
  · set P : Set (Ideal (R ι)) := {q | ∃ x ≤ t.X (r - 1), q = t.coset (stab C) x} with hP
    obtain ⟨fs, hlen, hF, hq⟩ := exists_seq (t.space r C) P (codim ν e) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨t.coset_isPrime _ _, hheight x, fun q hq hqh hF ↦ h.eq_coset hx hq hqh hF⟩) _ le_rfl
    refine ⟨fs, hlen, hF, fun x hx ↦ ?_⟩
    have cx := c.comap (trEquiv (t.γ ^ x))
    rw [← hcx] at cx
    have hspace : ∀ f ∈ t.space r C, f ∈ t.coset (stab C) x := by
      intro f hf
      have hle : t.space r C ≤ (t.coset (stab C) x).restrictScalars ℂ := by
        rw [space, Submodule.span_le]
        rintro _ ⟨f, hf, c, hc, rfl⟩
        rintro _ ⟨s, hs, rfl⟩
        have h2 : s ∈ stab C := conn_le h.stab_closed hs
        show ev (t.γ ^ x * s) (tr c f) = 0
        rw [ev_tr, mul_comm, mul_assoc]
        have h3 : s * c ∈ C := by
          have := Set.smul_mem_smul_set (a := s) hc
          rwa [mem_stab.mp h2] at this
        exact h.vanish_smul hx hf _ (Set.smul_mem_smul_set h3)
      exact hle hf
    intro i hi g hg
    refine cx.regular fs hlen (fun f hf ↦ hspace f (hF f hf)) (fun q hqp hqh hqf ↦ ?_) i hi g hg
    refine eq_of_le_of_height hqp (t.coset_isPrime _ _) hqh ?_
    rw [hheight]
    exact hq q hqp ⟨_, ⟨x, hx, rfl⟩, hqh⟩ hqf

end Tower

end Matveev.Zero
