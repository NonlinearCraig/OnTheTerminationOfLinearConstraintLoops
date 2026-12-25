module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Linear independence of square roots in distinct classes

Proves `Matveev.kummer_sqrt_indep` (formerly a cited 📌 `sorry` in `Matveev/Cited/Kummer.lean`).

* `exists_conj_neg`: if `u² ∈ K` and `u ∉ K`, some `K`-automorphism of the algebraic closure of `K`
  in `Ω` sends `u` to `−u`.
* `sqrt_indep`: induction on the size of the relation `Σ_{c∈S} a_c β_c = 0`. Given `c ≠ c'` in `S`,
  take `σ` with `σ(β_c/β_{c'}) = −β_c/β_{c'}`, and say `σβ_d = ε_d β_d`, `ε_d = ±1`. Then
  `rel + ε_{c'} σ(rel)` is a relation without `c`, with `2a_{c'}` at `c'`. So `a_{c'} = 0`.
-/

@[expose] public section

open Finset Polynomial

namespace Matveev

namespace KummerProof

/-- If `u² ∈ K` and `u ∉ K`, some automorphism of a normal extension sends `u` to `−u`. -/
lemma exists_conj_neg {K A : Type*} [Field K] [Field A] [Algebra K A] [Normal K A] {u : A} {a : K}
    (hu2 : u ^ 2 = algebraMap K A a) (hu : ∀ x : K, u ≠ algebraMap K A x) :
    ∃ σ : A ≃ₐ[K] A, σ u = -u := by
  have hmonic : (X ^ 2 - C a : K[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have hirr : Irreducible (X ^ 2 - C a : K[X]) := by
    have hdeg : (X ^ 2 - C a : K[X]).natDegree = 2 := natDegree_X_pow_sub_C _
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    have hx2 : x ^ 2 = a := by
      have := (mem_roots hmonic.ne_zero).mp hx
      simpa [IsRoot, sub_eq_zero] using this
    have h : u ^ 2 = algebraMap K A x ^ 2 := by rw [hu2, ← hx2, map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact hu x h
    · exact hu (-x) (by rw [h, map_neg])
  have hmin : minpoly K u = X ^ 2 - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hu2]) hmonic).symm
  exact minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic u)
    (by rw [hmin]; simp [hu2])

/-- Square roots in pairwise distinct classes are independent, in a normal extension. -/
lemma sqrt_indep {K A : Type*} [Field K] [Field A] [Algebra K A] [Normal K A]
    (h2 : (2 : K) ≠ 0) {ι : Type*} [DecidableEq ι] (β : ι → A) (hβ0 : ∀ c, β c ≠ 0)
    (hsq : ∀ c, ∃ a : K, β c ^ 2 = algebraMap K A a)
    (hdist : ∀ c c', c ≠ c' → ∀ a : K, β c ≠ algebraMap K A a * β c') :
    ∀ (S : Finset ι) (a : ι → K), ∑ c ∈ S, algebraMap K A (a c) * β c = 0 → ∀ c ∈ S, a c = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro a hrel c' hc'
    by_cases hS : ∃ c ∈ S, c ≠ c'
    · obtain ⟨c, hc, hcc'⟩ := hS
      obtain ⟨p, hp⟩ := hsq c
      obtain ⟨q, hq⟩ := hsq c'
      obtain ⟨σ, hσ⟩ := exists_conj_neg (u := β c / β c') (a := p / q)
        (by rw [div_pow, hp, hq, map_div₀])
        (fun x hx ↦ hdist c c' hcc' x ((div_eq_iff (hβ0 c')).mp hx))
      -- `σ β_d = ± β_d`
      have hsign : ∀ d, ∃ e : K, (e = 1 ∨ e = -1) ∧ σ (β d) = algebraMap K A e * β d := by
        intro d
        obtain ⟨r, hr⟩ := hsq d
        have h : σ (β d) ^ 2 = β d ^ 2 := by rw [← map_pow, hr, AlgEquiv.commutes]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
        · exact ⟨1, Or.inl rfl, by simp [h]⟩
        · exact ⟨-1, Or.inr rfl, by simp [h]⟩
      choose e he hσe using hsign
      have hec : e c = -e c' := by
        have h : σ (β c) = -(β c / β c') * σ (β c') := by
          rw [← hσ, ← map_mul, div_mul_cancel₀ _ (hβ0 c')]
        rw [hσe, hσe] at h
        have h' : algebraMap K A (e c) * β c = algebraMap K A (-e c') * β c := by
          rw [h, map_neg]
          field_simp [hβ0 c']
        exact (algebraMap K A).injective (mul_right_cancel₀ (hβ0 c) h')
      have hee : ∀ d, e d * e d = 1 := fun d ↦ by rcases he d with h | h <;> simp [h]
      -- the relation `rel + ε_{c'} σ(rel)`
      have hσrel : ∑ d ∈ S, algebraMap K A (a d * e d) * β d = 0 := by
        have h := congrArg σ hrel
        rw [map_sum, map_zero] at h
        rw [← h]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [map_mul σ, AlgEquiv.commutes, hσe, map_mul, mul_assoc]
      have hnew : ∑ d ∈ S, algebraMap K A (a d * (1 + e c' * e d)) * β d = 0 := by
        have h : ∑ d ∈ S, algebraMap K A (a d * (1 + e c' * e d)) * β d =
            ∑ d ∈ S, algebraMap K A (a d) * β d +
              algebraMap K A (e c') * ∑ d ∈ S, algebraMap K A (a d * e d) * β d := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun d _ ↦ ?_
          simp only [map_mul, map_add, map_one]
          ring
        rw [h, hrel, hσrel, mul_zero, add_zero]
      have hc0 : algebraMap K A (a c * (1 + e c' * e c)) * β c = 0 := by
        rw [hec, mul_neg, hee, add_neg_cancel, mul_zero, map_zero, zero_mul]
      rw [← add_sum_erase S _ hc, hc0, zero_add] at hnew
      have h := ih (S.erase c) (erase_ssubset hc) _ hnew c' (mem_erase.mpr ⟨hcc'.symm, hc'⟩)
      rw [hee, one_add_one_eq_two] at h
      exact (mul_eq_zero.mp h).resolve_right h2
    · have hS' : S = {c'} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hc', fun d hd ↦ ?_⟩
        by_contra hne
        exact hS ⟨d, hd, hne⟩
      rw [hS', sum_singleton] at hrel
      exact (map_eq_zero _).mp ((mul_eq_zero.mp hrel).resolve_right (hβ0 c'))

/-- **Square roots in distinct classes are linearly independent.** -/
theorem kummer_sqrt_indep' {K F : Type*} [Field K] [Field F] [CharZero F] (f : K →+* F)
    {ι : Type*} [DecidableEq ι] (β : ι → F) (hβ0 : ∀ c, β c ≠ 0)
    (hsq : ∀ c, ∃ a : K, β c ^ 2 = f a)
    (hdist : ∀ c c', c ≠ c' → ∀ a : K, β c ≠ f a * β c')
    (S : Finset ι) (a : ι → K) (hrel : ∑ c ∈ S, f (a c) * β c = 0) :
    ∀ c ∈ S, a c = 0 := by
  let _ : Algebra K F := f.toAlgebra
  have hf : ∀ x, algebraMap K F x = f x := fun _ ↦ rfl
  have h2 : (2 : K) ≠ 0 := fun h ↦ by
    have : (2 : F) = 0 := by rw [← map_ofNat f 2, h, map_zero]
    exact two_ne_zero this
  -- `Ω ⊇ F` algebraically closed, `A` the algebraic closure of `K` in `Ω`
  let Ω := AlgebraicClosure F
  let A := algebraicClosure K Ω
  let g : F →+* Ω := algebraMap F Ω
  have hg : ∀ x : K, algebraMap K Ω x = g (f x) := fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K F Ω, hf]
  have : IsAlgClosure K A := algebraicClosure.isAlgClosure K Ω
  have : Normal K A := inferInstance
  have hmem : ∀ c, g (β c) ∈ A := fun c ↦ by
    obtain ⟨r, hr⟩ := hsq c
    refine mem_algebraicClosure_iff.mpr ⟨X ^ 2 - C r, (monic_X_pow_sub_C r two_ne_zero).ne_zero, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, hg, ← map_pow, hr, sub_self]
  let γ : ι → A := fun c ↦ ⟨g (β c), hmem c⟩
  have hA : ∀ x : K, ((algebraMap K A x : A) : Ω) = g (f x) := fun x ↦ hg x
  refine sqrt_indep h2 γ (fun c h ↦ hβ0 c ?_) (fun c ↦ ?_) (fun c c' hcc' x h ↦ ?_) S a ?_
  · exact (map_eq_zero g).mp (congrArg Subtype.val h)
  · obtain ⟨r, hr⟩ := hsq c
    exact ⟨r, Subtype.ext (by
      change g (β c) ^ 2 = ((algebraMap K A r : A) : Ω)
      rw [hA, ← map_pow, hr])⟩
  · refine hdist c c' hcc' x (g.injective ?_)
    have h' : g (β c) = ((algebraMap K A x : A) : Ω) * g (β c') := congrArg Subtype.val h
    rw [h', hA, map_mul]
  · refine Subtype.ext ?_
    have h := congrArg g hrel
    rw [map_sum, map_zero] at h
    refine (map_sum A.val _ _).trans (Eq.trans (sum_congr rfl fun d _ ↦ ?_) h)
    change ((algebraMap K A (a d) : A) : Ω) * g (β d) = _
    rw [hA, map_mul]

end KummerProof

end Matveev
