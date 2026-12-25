module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama

/-!
# Systems of parameters in a Cohen–Macaulay local ring

`docs/blueprint/zero-estimate.md`, Step 4. Let `A` be a Noetherian local ring with maximal ideal `𝔪`, and `M` a
finite `A`-module that has *some* regular sequence of length `d` in `𝔪`.

* `exchange`: if `y ∈ 𝔪` is regular on `M`, then `M/yM` has a regular sequence of length `d − 1` in `𝔪`.
* `le_ringKrullDim_of_mem_associatedPrimes`: `d ≤ dim A/𝔭` for every associated prime `𝔭` of `M`.
* `isWeaklyRegular_of_parameters`: if `f_1, …, f_d ∈ 𝔪` and `𝔪` is the only prime that contains the `f_i` and the annihilator of
  `M`, then `f_1, …, f_d` is a regular sequence on `M`.

The last statement is the theorem that in a Cohen–Macaulay local ring systems of parameters are regular
sequences. It is classical; Mathlib v4.36 does not have Cohen–Macaulay rings.
-/

@[expose] public section

open RingTheory.Sequence IsLocalRing
open scoped Pointwise

namespace Matveev.CohenMacaulay

universe u v

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- There is a weakly regular sequence of length `d` in the maximal ideal. -/
def HasDepth (M : Type v) [AddCommGroup M] [Module A M] (d : ℕ) : Prop :=
  ∃ rs : List A, rs.length = d ∧ (∀ r ∈ rs, r ∈ maximalIdeal A) ∧ IsWeaklyRegular M rs

variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

omit [IsLocalRing A] [Module.Finite A M] in
/-- An element is regular iff it avoids the associated primes. -/
lemma isSMulRegular_iff_notMem {x : A} :
    IsSMulRegular M x ↔ ∀ p ∈ associatedPrimes A M, x ∉ p := by
  have h := biUnion_associatedPrimes_eq_compl_regular A M
  have h1 : x ∈ (⋃ p ∈ associatedPrimes A M, (p : Set A)) ↔ ¬ IsSMulRegular M x := by
    rw [h]; rfl
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at h1
  constructor
  · intro hx p hp hxp
    exact h1.mp ⟨p, hp, hxp⟩ hx
  · intro hx
    by_contra hcon
    obtain ⟨p, hp, hxp⟩ := h1.mpr hcon
    exact hx p hp hxp

omit [Module.Finite A M] in
/-- The elementary exchange step: if `x` and `y` are regular on `M`, and `𝔪` is associated to `M/yM`, then no
element of `𝔪` is regular on `M/xM`. -/
lemma maximalIdeal_mem_exchange {x y : A} (hx : x ∈ maximalIdeal A)
    (hxM : IsSMulRegular M x) (hyM : IsSMulRegular M y)
    (h : maximalIdeal A ∈ associatedPrimes A (QuotSMulTop y M)) :
    ∀ z ∈ maximalIdeal A, ¬ IsSMulRegular (QuotSMulTop x M) z := by
  intro t ht htreg
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at h
  obtain ⟨-, zb, hz⟩ := h
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ zb
  have hann : ∀ a ∈ maximalIdeal A, a • z ∈ y • (⊤ : Submodule A M) := by
    intro a ha
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul] at ha
    exact (Submodule.Quotient.mk_eq_zero _).mp ha
  have hznot : z ∉ y • (⊤ : Submodule A M) := by
    intro hmem
    have h0 : (y • (⊤ : Submodule A M)).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    have h1 : (1 : A) ∈ maximalIdeal A := by
      rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, h0, smul_zero]
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance) h1
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hann x hx)
  -- `x z = y w`
  have hw1 : ∀ a ∈ maximalIdeal A, a • w ∈ x • (⊤ : Submodule A M) := by
    intro a ha
    obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hann a ha)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, trivial, ?_⟩
    refine hyM ?_
    show y • x • v = y • a • w
    rw [smul_comm y x v, hv, smul_comm y a w, hw, smul_comm]
  have hw2 : (x • (⊤ : Submodule A M)).mkQ w = 0 := by
    refine htreg ?_
    show t • (x • (⊤ : Submodule A M)).mkQ w = t • 0
    rw [smul_zero, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hw1 t ht)
  have hw3 : w ∈ x • (⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp hw2
  obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw3
  refine hznot ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v, trivial, ?_⟩)
  refine hxM ?_
  show x • y • v = x • z
  rw [smul_comm x y v, hv, hw]

/-- Prime avoidance: a common regular element for three modules of positive depth. -/
lemma exists_regular {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module A M₁] [Module.Finite A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂]
    [AddCommGroup M₃] [Module A M₃] [Module.Finite A M₃]
    (h₁ : maximalIdeal A ∉ associatedPrimes A M₁) (h₂ : maximalIdeal A ∉ associatedPrimes A M₂)
    (h₃ : maximalIdeal A ∉ associatedPrimes A M₃) :
    ∃ z ∈ maximalIdeal A, IsSMulRegular M₁ z ∧ IsSMulRegular M₂ z ∧ IsSMulRegular M₃ z := by
  set U : Set (Ideal A) := associatedPrimes A M₁ ∪ associatedPrimes A M₂ ∪ associatedPrimes A M₃ with hU
  have hfin : U.Finite :=
    ((associatedPrimes.finite A M₁).union (associatedPrimes.finite A M₂)).union
      (associatedPrimes.finite A M₃)
  have hprime : ∀ p ∈ U, p.IsPrime := by
    rintro p ((hp | hp) | hp) <;> exact IsAssociatedPrime.isPrime hp
  have hne : ∀ p ∈ U, ¬ maximalIdeal A ≤ p := by
    intro p hp hle
    have := hprime p hp
    have heq : p = maximalIdeal A := le_antisymm (le_maximalIdeal this.ne_top) hle
    rw [heq] at hp
    rcases hp with (hp | hp) | hp
    · exact h₁ hp
    · exact h₂ hp
    · exact h₃ hp
  have hav : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ p ∈ hfin.toFinset, ((id p : Ideal A) : Set A)) := by
    intro hsub
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun p hp _ _ ↦ hprime p (hfin.mem_toFinset.mp hp))).mp hsub
    exact hne p (hfin.mem_toFinset.mp hp) hle
  obtain ⟨z, hz, hzU⟩ := Set.not_subset.mp hav
  simp only [Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset, id] at hzU
  refine ⟨z, hz, ?_, ?_, ?_⟩ <;> rw [isSMulRegular_iff_notMem] <;> intro p hp hzp
  · exact hzU p (Or.inl (Or.inl hp)) hzp
  · exact hzU p (Or.inl (Or.inr hp)) hzp
  · exact hzU p (Or.inr hp) hzp

omit [IsNoetherianRing A] [Module.Finite A M] in
lemma notMem_associatedPrimes [IsNoetherianRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (h : IsSMulRegular M x) : maximalIdeal A ∉ associatedPrimes A M :=
  fun hm ↦ isSMulRegular_iff_notMem.mp h _ hm hx

/-- **Exchange.** -/
theorem exchange (d : ℕ) : ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (y : A), HasDepth (A := A) M (d + 1) → y ∈ maximalIdeal A → IsSMulRegular M y →
    HasDepth (A := A) (QuotSMulTop y M) d := by
  induction d with
  | zero =>
    intro M _ _ _ y _ _ _
    exact ⟨[], rfl, by simp, IsWeaklyRegular.nil A _⟩
  | succ d ih =>
    intro M _ _ _ y ⟨rs, hlen, hmem, hreg⟩ hy hyM
    obtain ⟨x, rs₁, rfl⟩ : ∃ x rs₁, rs = x :: rs₁ := by
      cases rs with
      | nil => simp at hlen
      | cons x rs₁ => exact ⟨x, rs₁, rfl⟩
    obtain ⟨hxM, hreg₁⟩ := (isWeaklyRegular_cons_iff M x rs₁).mp hreg
    have hx : x ∈ maximalIdeal A := hmem x (by simp)
    have hlen₁ : rs₁.length = d + 1 := by simpa using hlen
    have hmem₁ : ∀ r ∈ rs₁, r ∈ maximalIdeal A := fun r hr ↦ hmem r (by simp [hr])
    obtain ⟨x₂, rs₂, rfl⟩ : ∃ x₂ rs₂, rs₁ = x₂ :: rs₂ := by
      cases rs₁ with
      | nil => simp at hlen₁
      | cons x₂ rs₂ => exact ⟨x₂, rs₂, rfl⟩
    have hx₂ : IsSMulRegular (QuotSMulTop x M) x₂ := ((isWeaklyRegular_cons_iff _ _ _).mp hreg₁).1
    have hx₂m : x₂ ∈ maximalIdeal A := hmem₁ x₂ (by simp)
    obtain ⟨z, hz, hzM, hzx, hzy⟩ := exists_regular (A := A) (M₁ := M) (M₂ := QuotSMulTop x M)
      (M₃ := QuotSMulTop y M) (notMem_associatedPrimes hx hxM) (notMem_associatedPrimes hx₂m hx₂)
      (fun h ↦ maximalIdeal_mem_exchange hx hxM hyM h x₂ hx₂m hx₂)
    -- `M/x` modulo `z`
    obtain ⟨rs', hlen', hmem', hreg'⟩ := ih (QuotSMulTop x M) z ⟨x₂ :: rs₂, hlen₁, hmem₁, hreg₁⟩ hz hzx
    have hperm : IsWeaklyRegular M (z :: x :: rs') :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hxM (IsWeaklyRegular.cons hzx hreg')) (List.Perm.swap z x rs') (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · exact hx
          · exact hz
          · exact hmem' r hr)
    have hdepth : HasDepth (A := A) (QuotSMulTop z M) (d + 1) := by
      refine ⟨x :: rs', by simp [hlen'], ?_, ((isWeaklyRegular_cons_iff _ _ _).mp hperm).2⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hx
      · exact hmem' r hr
    -- `y` is regular on `M/z`
    have hyz : IsWeaklyRegular M [z, y] :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hyM (IsWeaklyRegular.cons hzy (IsWeaklyRegular.nil A _)))
        (List.Perm.swap z y []) (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hy
          · exact hz)
    have hyMz : IsSMulRegular (QuotSMulTop z M) y :=
      ((isWeaklyRegular_cons_iff _ _ _).mp ((isWeaklyRegular_cons_iff _ _ _).mp hyz).2).1
    obtain ⟨rs₃, hlen₃, hmem₃, hreg₃⟩ := ih (QuotSMulTop z M) y hdepth hy hyMz
    have hfin : IsWeaklyRegular M (y :: z :: rs₃) :=
      isWeaklyRegular_of_perm_of_subset_maximalIdeal
        (IsWeaklyRegular.cons hzM (IsWeaklyRegular.cons hyMz hreg₃)) (List.Perm.swap y z rs₃) (by
          intro r hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | hr
          · exact hz
          · exact hy
          · exact hmem₃ r hr)
    refine ⟨z :: rs₃, by simp [hlen₃], ?_, ((isWeaklyRegular_cons_iff _ _ _).mp hfin).2⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hz
    · exact hmem₃ r hr

/-- A regular element moves an associated prime up: `𝔭 + (x) ⊆ 𝔮` for some `𝔮` associated to `M/xM`. -/
lemma exists_associatedPrime_quot {x : A} (hx : x ∈ maximalIdeal A) (hxM : IsSMulRegular M x)
    {p : Ideal A} (hp : p ∈ associatedPrimes A M) :
    ∃ q ∈ associatedPrimes A (QuotSMulTop x M), p ≤ q ∧ x ∈ q := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
  obtain ⟨hpp, m, hm⟩ := hp
  -- the elements killed by `𝔭`
  set N : Submodule A M := Submodule.torsionBySet A M (p : Set A) with hN
  have hNmem : ∀ n : M, n ∈ N ↔ ∀ a ∈ p, a • n = 0 := fun n ↦ by
    rw [hN, Submodule.mem_torsionBySet_iff]
    exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h a ↦ h a a.2⟩
  have hmN : m ∈ N := (hNmem m).mpr fun a ha ↦ by
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
    exact ha
  have hm0 : m ≠ 0 := fun h0 ↦ by
    refine hpp.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [hm, Submodule.mem_colon_singleton, Submodule.mem_bot, h0, smul_zero]
  obtain ⟨n, hn, hnx⟩ : ∃ n ∈ N, n ∉ x • (⊤ : Submodule A M) := by
    by_contra! hcon
    have hle : N ≤ maximalIdeal A • N := by
      intro n hn
      obtain ⟨n', -, hn'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hcon n hn)
      have hn'N : n' ∈ N := (hNmem n').mpr fun a ha ↦ by
        refine hxM ?_
        show x • a • n' = x • 0
        rw [smul_zero, smul_comm, hn']
        exact (hNmem n).mp hn a ha
      rw [← hn']
      exact Submodule.smul_mem_smul hx hn'N
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) N
      (IsNoetherian.noetherian N) hle (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    rw [hbot, Submodule.mem_bot] at hmN
    exact hm0 hmN
  have hne : (x • (⊤ : Submodule A M)).mkQ n ≠ 0 := fun h0 ↦
    hnx ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hne
  refine ⟨q, hq, fun a ha ↦ hle ?_, hle ?_⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, (hNmem n).mp hn a ha, map_zero]
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul n x ⊤ trivial)

/-- `depth M ≤ dim A/𝔭` for the associated primes of `M`. -/
theorem le_ringKrullDim_of_mem_associatedPrimes (d : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M], HasDepth (A := A) M d →
      ∀ p ∈ associatedPrimes A M, (d : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p) := by
  induction d with
  | zero =>
    intro M _ _ _ _ p hp
    have := IsAssociatedPrime.isPrime hp
    exact ringKrullDim_nonneg_of_nontrivial
  | succ d ih =>
    intro M _ _ _ ⟨rs, hlen, hmem, hreg⟩ p hp
    obtain ⟨x, rs₁, rfl⟩ : ∃ x rs₁, rs = x :: rs₁ := by
      cases rs with
      | nil => simp at hlen
      | cons x rs₁ => exact ⟨x, rs₁, rfl⟩
    obtain ⟨hxM, hreg₁⟩ := (isWeaklyRegular_cons_iff M x rs₁).mp hreg
    have hx : x ∈ maximalIdeal A := hmem x (by simp)
    have hpp : p.IsPrime := IsAssociatedPrime.isPrime hp
    obtain ⟨q, hq, hpq, hxq⟩ := exists_associatedPrime_quot hx hxM hp
    have h1 := ih (QuotSMulTop x M) ⟨rs₁, by simpa using hlen, fun r hr ↦ hmem r (by simp [hr]), hreg₁⟩ q hq
    have hxp : Ideal.Quotient.mk p x ≠ 0 := fun h0 ↦
      isSMulRegular_iff_notMem.mp hxM p hp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have h2 : ringKrullDim (A ⧸ q) + 1 ≤ ringKrullDim (A ⧸ p) :=
      ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hpq)
        (Ideal.Quotient.factor_surjective hpq) (r := Ideal.Quotient.mk p x)
        (mem_nonZeroDivisors_of_ne_zero hxp) (by
          rw [Ideal.Quotient.factor_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hxq)
    push_cast
    exact (add_le_add_left h1 1).trans h2

/-- If only `𝔪` contains `𝔭` and the `g_i`, then `dim A/𝔭` is at most the number of the `g_i`. -/
lemma ringKrullDim_le_card {p : Ideal A} (hp : p.IsPrime) (gs : List A)
    (hgs : ∀ g ∈ gs, g ∈ maximalIdeal A)
    (h : ∀ q : Ideal A, q.IsPrime → p ≤ q → (∀ g ∈ gs, g ∈ q) → q = maximalIdeal A) :
    ringKrullDim (A ⧸ p) ≤ gs.length := by
  classical
  set s : Finset (A ⧸ p) := (gs.map (Ideal.Quotient.mk p)).toFinset with hs
  have hcard : s.card ≤ gs.length := by
    refine (List.toFinset_card_le _).trans (by simp)
  have hloc : IsLocalRing (A ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p)
    Ideal.Quotient.mk_surjective
  have hsub : (s : Set (A ⧸ p)) ⊆ Ring.jacobson (A ⧸ p) := by
    intro a ha
    simp only [hs, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    rw [SetLike.mem_coe, IsLocalRing.ringJacobson_eq_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have := (hgs g hg)
    obtain ⟨b, hb⟩ := hunit.exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk p), Ideal.Quotient.eq] at hb
    have h1 : (1 : A) ∈ maximalIdeal A := by
      have h2 := le_maximalIdeal hp.ne_top hb
      have h3 := (maximalIdeal A).mul_mem_right b this
      have := (maximalIdeal A).sub_mem h3 h2
      simp at this
    exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance) h1
  have hdim : ringKrullDim ((A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p))) ≤ 0 := by
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
    refine Ring.krullDimLE_zero_iff.mpr fun I hI ↦ ?_
    -- the preimage of `I` in `A`
    set f : A →+* (A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p)) :=
      (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk p) with hf
    have hfs : Function.Surjective f :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hq : (I.comap f).IsPrime := Ideal.comap_isPrime I f
    have heq := h (I.comap f) hq (fun a ha ↦ by
        rw [Ideal.mem_comap, hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
        exact I.zero_mem) (fun g hg ↦ by
        have : Ideal.Quotient.mk p g ∈ Ideal.span (s : Set (A ⧸ p)) :=
          Ideal.subset_span (by simp only [hs, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
                                exact ⟨g, hg, rfl⟩)
        rw [Ideal.mem_comap, hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr this]
        exact I.zero_mem)
    have hmax : (I.comap f).IsMaximal := by rw [heq]; infer_instance
    have hI2 : I = (I.comap f).map f := (Ideal.map_comap_of_surjective f hfs I).symm
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hfs hmax with htop | hm
    · exact absurd (hI2.trans htop) hI.ne_top
    · rw [hI2]; exact hm
  calc ringKrullDim (A ⧸ p) ≤ ringKrullDim ((A ⧸ p) ⧸ Ideal.span (s : Set (A ⧸ p))) + s.card :=
        ringKrullDim_le_ringKrullDim_quotient_add_card s hsub
    _ ≤ 0 + s.card := by gcongr
    _ ≤ gs.length := by rw [zero_add]; exact_mod_cast hcard

/-- **Systems of parameters are regular sequences**, if there is some regular sequence of that length. -/
theorem isWeaklyRegular_of_parameters (fs : List A) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasDepth (A := A) M fs.length → (∀ f ∈ fs, f ∈ maximalIdeal A) →
      (∀ q : Ideal A, q.IsPrime → Module.annihilator A M ≤ q → (∀ f ∈ fs, f ∈ q) →
        q = maximalIdeal A) → IsWeaklyRegular M fs := by
  induction fs with
  | nil => intro M _ _ _ _ _ _; exact IsWeaklyRegular.nil A M
  | cons f fs ih =>
    intro M _ _ _ hdepth hmem hmin
    have hf : f ∈ maximalIdeal A := hmem f (by simp)
    have hreg : IsSMulRegular M f := by
      rw [isSMulRegular_iff_notMem]
      intro p hp hfp
      have hpp : p.IsPrime := IsAssociatedPrime.isPrime hp
      have h1 := le_ringKrullDim_of_mem_associatedPrimes _ M hdepth p hp
      have h2 := ringKrullDim_le_card hpp fs (fun g hg ↦ hmem g (by simp [hg])) fun q hq hpq hgq ↦
        hmin q hq ((Submodule.annihilator_top.symm.le.trans (IsAssociatedPrime.annihilator_le hp)).trans hpq) (by
          intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · exact hpq hfp
          · exact hgq g hg)
      have h3 : ((f :: fs).length : WithBot ℕ∞) ≤ (fs.length : ℕ) := h1.trans h2
      have h4 : (f :: fs).length ≤ fs.length := by exact_mod_cast h3
      simp at h4
    refine IsWeaklyRegular.cons hreg (ih (QuotSMulTop f M) ?_ (fun g hg ↦ hmem g (by simp [hg])) ?_)
    · exact exchange fs.length M f hdepth hf hreg
    · intro q hq hann hgq
      refine hmin q hq ?_ ?_
      · refine le_trans ?_ hann
        exact LinearMap.annihilator_le_of_surjective _ (Submodule.mkQ_surjective _)
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · refine hann (Module.mem_annihilator.mpr fun m ↦ ?_)
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
          rw [← map_smul]
          exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul m g ⊤ trivial)
        · exact hgq g hg

end Matveev.CohenMacaulay
