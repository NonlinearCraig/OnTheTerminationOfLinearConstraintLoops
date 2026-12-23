import SLC.Paper.IntegerLiftGraph

/-! Only 2n output coordinates are needed to identify a feasible letter.
The alphabet uses the integer image of the two endpoint matrices. -/

namespace SLC.IntegerLift
open Finset Module

variable {n s : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ) (c : Fin s → ℤ) (U : ℕ)

def value {U : ℕ} (u : Fin s → Fin (U+1)) (i : Fin s) : ℤ := c i + (u i).val

def Letter := {u : Fin s → Fin (U+1) // ∃ x y, step A B x y = value c u}

noncomputable instance : Fintype (Letter A B c U) := by
  classical
  unfold Letter
  infer_instance

instance : DecidableEq (Letter A B c U) :=
  inferInstanceAs (DecidableEq {u : Fin s → Fin (U+1) // ∃ x y, step A B x y = value c u})

def read (u : Letter A B c U) : Fin s → ℤ := value c u.val

private def pair (x y : Fin n → ℤ) (v : Bool × Fin n) : ℚ :=
  if v.1 then y v.2 else x v.2

private def projectedRow (i : Fin s) (v : Bool × Fin n) : ℚ :=
  if v.1 then B i v.2 else A i v.2

private theorem row_pair (i : Fin s) (x y : Fin n → ℤ) :
    projectedRow A B i ⬝ᵥ pair x y = ((step A B x y i : ℤ) : ℚ) := by
  simp [projectedRow,pair,step,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,add_comm]

theorem letters_card : Fintype.card (Letter A B c U) ≤ (U+1)^(2*n) := by
  classical
  obtain ⟨κ,p,inj,span,ind⟩ := exists_linearIndependent' ℚ (projectedRow A B)
  letI : Fintype κ := Fintype.ofInjective p inj
  have dim : Fintype.card κ ≤ 2*n := by
    have h := ind.fintype_card_le_finrank
    rw [finrank_pi] at h
    simpa using h
  let f := fun a : Letter A B c U => fun i => a.val (p i)
  have fi : Function.Injective f := by
    intro a b e
    obtain ⟨x,y,hxy⟩ := a.property
    obtain ⟨z,w,hzw⟩ := b.property
    have same (j : κ) : projectedRow A B (p j) ⬝ᵥ pair x y =
        projectedRow A B (p j) ⬝ᵥ pair z w := by
      rw [row_pair,row_pair,hxy,hzw]
      exact congrArg (fun u : Fin (U+1) => ((c (p j) + (u.val : ℤ) : ℤ) : ℚ)) (congrFun e j)
    have all (i : Fin s) : projectedRow A B i ⬝ᵥ pair x y = projectedRow A B i ⬝ᵥ pair z w := by
      have mem : projectedRow A B i ∈ Submodule.span ℚ (Set.range (projectedRow A B ∘ p)) := by
        rw [span]
        exact Submodule.subset_span ⟨i,rfl⟩
      obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
      rw [← hd,sum_dotProduct,sum_dotProduct]
      simp only [smul_dotProduct,Function.comp_apply,same]
    apply Subtype.ext
    funext i
    have eq := all i
    rw [row_pair,row_pair,hxy,hzw] at eq
    have eq' : value c a.val i = value c b.val i := Int.cast_injective (α := ℚ) eq
    apply Fin.ext
    simp only [value] at eq'
    omega
  exact (Fintype.card_le_of_injective f fi).trans (by
    simpa using Nat.pow_le_pow_right (show 0 < U+1 by omega) dim)

def InBox (v : Fin s → ℤ) : Prop :=
  ∀ i, c i ≤ v i ∧ v i ≤ c i + U

def BoxPath (k : ℕ) : Prop :=
  ∃ x : ℕ → Fin n → ℤ, ∀ t < k, InBox c U (step A B (x t) (x (t+1)))

theorem box_letter {x y : Fin n → ℤ} (h : InBox c U (step A B x y)) :
    ∃ a : Letter A B c U, step A B x y = read A B c U a := by
  let u : Fin s → Fin (U+1) := fun i => ⟨(step A B x y i - c i).toNat,by have := h i; omega⟩
  have hu : step A B x y = value c u := by
    funext i
    have := h i
    simp only [value,u]
    omega
  exact ⟨⟨u,x,y,hu⟩,hu⟩

theorem box_over {k : ℕ} (pos : 0 < k) (h : BoxPath A B c U k) :
    Over A B (read A B c U) k := by
  obtain ⟨x,hx⟩ := h
  choose a ha using fun i : Fin k => box_letter A B c U (hx i.val i.isLt)
  refine ⟨x,fun i => if h : i < k then a ⟨i,h⟩ else a ⟨0,pos⟩,fun t ht => ?_⟩
  simp only [dif_pos ht]
  exact ha ⟨t,ht⟩

theorem over_box {k : ℕ} (h : Over A B (read A B c U) k) : BoxPath A B c U k := by
  obtain ⟨x,a,hx⟩ := h
  refine ⟨x,fun t ht i => ?_⟩
  rw [hx t ht]
  have := ((a t).val i).isLt
  simp only [read,value]
  omega

def threshold (n m U : ℕ) := m^n * (U+1)^(2*n*(n+1)) + (n+1)

theorem box_cutoff {m : ℕ} {L} (h : Correct A B L m)
    (p : BoxPath A B c U (threshold n m U)) : ∀ k, BoxPath A B c U k := by
  have le : m^n * (Fintype.card (Letter A B c U))^(n+1) ≤ m^n * (U+1)^(2*n*(n+1)) := by
    rw [pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (letters_card A B c U) _)
  have cyc := path_cycle A B L _ h le (box_over A B c U (by omega) p)
  exact fun k => over_box A B c U (cycle_paths A B L _ h cyc k)

end SLC.IntegerLift
