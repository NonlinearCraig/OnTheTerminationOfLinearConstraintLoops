import SLC.Paper.IntegerLiftRates
import SLC.Paper.SaturatedNecessary

/-! The union of supports is realized by a single polynomial kernel.
This yields condition (I) on that very support, with no rank hypothesis. -/

namespace SLC.IntegerLift
open Dual Slacks Chain Finset Polynomial

variable {n r s : ℕ} (A B : Fin r → Fin n → ℚ)
    (p : Fin s → Fin r)

abbrev forms (A : Fin r → Fin n → ℚ) := fun i => row (A i)

structure Support : Prop where
  inj : Function.Injective p
  yes : ∀ i, Supported (forms A) (forms B) (p i)
  all : ∀ i, Supported (forms A) (forms B) i → i ∈ Set.range p

theorem support_exists : ∃ (s : ℕ) (p : Fin s → Fin r), Support A B p := by
  classical
  let T := {i // Supported (forms A) (forms B) i}
  letI : Fintype T := by unfold T; infer_instance
  let e := (Fintype.equivFin T).symm
  refine ⟨_,fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h),
    fun i => (e i).property,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective (⟨i,hi⟩ : T)
  exact ⟨j,congrArg Subtype.val hj⟩

theorem restrict_kernel (hs : Support A B p) {d : ℕ} {u : ℕ → Fin r → ℚ}
    (h : Kernel (forms A) (forms B) d u) :
    PolyKernel (A ∘ p) (B ∘ p) d (polynomial d u ∘ p) := by
  obtain ⟨nn,mat⟩ := (matrix_kernel_iff A B d u).mp h
  refine ⟨fun j => polynomial_support u _,fun j => nn _,fun i => ?_⟩
  refine (Fintype.sum_of_injective p hs.inj _ _ ?_ (fun _ => rfl)).trans (mat i)
  intro j out
  have z : polynomial d u j = 0 := by
    ext t
    rw [polynomial_coeff,coeff_zero]
    split
    · next ht =>
        exact le_antisymm (le_of_not_gt fun pos =>
          out (hs.all j ⟨d,u,h,t,ht,pos⟩)) (h.1 t ht j)
    · rfl
  rw [z,mul_zero]

theorem full_support (hs : Support A B p) :
    ∃ (d : ℕ) (Y : Fin s → ℚ[X]), PolyKernel (A ∘ p) (B ∘ p) d Y ∧
      ∀ i, Y i ≠ 0 := by
  choose d u h j hj pos using hs.yes
  let Z := fun i => polynomial (d i) (u i) ∘ p
  let Y := fun k => ∑ i, Z i k
  have z (i) : PolyKernel (A ∘ p) (B ∘ p) (d i) (Z i) :=
    restrict_kernel A B p hs (h i)
  refine ⟨univ.sup d,Y,⟨?_,?_,?_⟩,?_⟩
  · intro k t ht
    apply mem_range.mpr
    by_contra! le
    apply mem_support_iff.mp ht
    unfold Y
    rw [finset_sum_coeff]
    apply sum_eq_zero
    intro i _
    apply notMem_support_iff.mp
    intro hm
    have a := mem_range.mp ((z i).1 k hm)
    have b : d i ≤ univ.sup d := le_sup (mem_univ i)
    omega
  · intro k t
    unfold Y
    rw [finset_sum_coeff]
    exact sum_nonneg fun i _ => (z i).2.1 k t
  · intro l
    simp only [Y,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => (z i).2.2 l
  · intro i he
    have nz : 0 < (Y i).coeff (j i) := by
      unfold Y
      rw [finset_sum_coeff]
      apply lt_of_lt_of_le _ (single_le_sum (fun a _ => (z a).2.1 i (j i)) (mem_univ i))
      simpa [Z,polynomial_coeff,hj i] using pos i
    rw [he,coeff_zero] at nz
    exact lt_irrefl _ nz

noncomputable abbrev embedR := Rat.castHom ℝ

def Interior (R : Matrix (Fin s) (Fin s) ℝ[X]) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ v ∈ Saturated.feasibleSet R t, ∀ i, 0 < v i

def Projected (R : Matrix (Fin s) (Fin s) ℝ[X]) : Prop :=
  let P := Saturated.pencil (A ∘ p) (B ∘ p)
  ∃ k < s, ∃ D : Matrix (Fin k) (Fin s) ℚ[X], ∃ g K h,
    Saturated.Selected P D ∧ Saturated.Reduction D g K h ∧
    (∀ t, Saturated.Fiber P k K h embedR t) ∧ R = Saturated.realQ embedR K h

theorem interior_of_support (hs : Support A B p) (ne : 0 < s) :
    ∃ R, Projected A B p R ∧ Interior R := by
  obtain ⟨d,Y,h,full⟩ := full_support A B p hs
  have strict : StrictMono embedR := by
    intro x y xy
    change (x : ℝ) < (y : ℝ)
    exact_mod_cast xy
  obtain ⟨k,lt,D,g,K,a,sel,red,fib,nec⟩ :=
    Saturated.necessary24 embedR strict ne h full 0
  exact ⟨_,⟨k,lt,D,g,K,a,sel,red,fib,rfl⟩,nec.interior⟩

end SLC.IntegerLift
