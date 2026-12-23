import SLC.SpectrumCore
import SLC.RowMatrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-dimensional integer matrices for the joint spectrum

Six source inequalities and the two orientations of each update give
a single conjunction with fourteen rows. A missing timer leaves its two
guard rows identically zero and the last coordinate unchanged.
-/

namespace SLC.Spectrum

def enabled : Option ℕ → ℤ
  | none => 0
  | some _ => 1

def rate (t : Option ℕ) : ℤ := enabled t * K t

def ceiling : Option ℕ → ℤ
  | none => 0
  | some n => ((n : ℤ) - 1) * K (some n)

def A (M : ℕ) (t : Option ℕ) : Fin 14 → Vec 4 :=
  ![![0,1,0,0], ![0,0,1,0], ![1,0,0,0], ![-1,M,K t,0],
    ![0,0,0,enabled t], ![0,0,ceiling t,-enabled t],
    ![2,-1,0,0], ![-2,1,0,0], ![0,2,0,0], ![0,-2,0,0],
    ![0,0,1,0], ![0,0,-1,0], ![0,0,rate t,1], ![0,0,-rate t,-1]]

def B : Fin 14 → Vec 4 :=
  ![0,0,0,0,0,0,![-1,0,0,0], ![1,0,0,0], ![0,-1,0,0], ![0,1,0,0],
    ![0,0,-1,0], ![0,0,1,0], ![0,0,0,-1], ![0,0,0,1]]

def rhs (t : Option ℕ) : Fin 14 → ℤ :=
  ![1,0,0,0,0,0,0,0,0,0,0,0,enabled t,-enabled t]

def rows (M : ℕ) (t : Option ℕ) : Rows 4 14 where
  rhs := rhs t
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    (∑ j, A M t i j * z.1 j) + ∑ j, B i j * z.2 j) (by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      omega)

@[simp] theorem rows_A (M : ℕ) (t : Option ℕ) : (rows M t).A = A M t := by
  funext i j
  simp [Rows.A,rows,Rows.unitVec,mul_ite]

@[simp] theorem rows_B (M : ℕ) (t : Option ℕ) : (rows M t).B = B := by
  funext i j
  simp [Rows.B,rows,Rows.unitVec,mul_ite]

abbrev Point (F : Type) := Fin 4 → F

section Scalar

variable {F : Type} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]

def Over (M : ℕ) (t : Option ℕ) (x y : Point F) : Prop :=
  ∀ i, (rhs t i : F) ≤ (∑ j, (A M t i j : F) * x j) + ∑ j, (B i j : F) * y j

def eligible (M : ℕ) (t : Option ℕ) (x : Point F) : Prop :=
  1 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 0 ∧ x 0 ≤ (M : F) * x 1 + (K t : F) * x 2 ∧
    0 ≤ (enabled t : F) * x 3 ∧ (enabled t : F) * x 3 ≤ (ceiling t : F) * x 2

def advance (t : Option ℕ) (x : Point F) : Point F :=
  ![2 * x 0 - x 1, 2 * x 1, x 2, x 3 + (rate t : F) * x 2 - (enabled t : F)]

theorem over_iff (M : ℕ) (t : Option ℕ) (x y : Point F) :
    Over M t x y ↔ eligible M t x ∧ y = advance t x := by
  simp [Over,Fin.forall_fin_succ,Fin.sum_univ_succ,A,B,rhs,eligible,advance,
    funext_iff]

  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩
    exact ⟨⟨a,b,c,d,e,f⟩,by linarith only [g,h],le_antisymm i j,
      le_antisymm k l,by linarith only [m,n]⟩
  · rintro ⟨⟨a,b,c,d,e,f⟩,g,i,k,m⟩
    exact ⟨a,b,c,d,e,f,by linarith only [g],by linarith only [g],i.le,i.ge,k.le,k.ge,
      by linarith only [m],by linarith only [m]⟩

end Scalar

theorem over_int (M : ℕ) (t : Option ℕ) (x y : Vec 4) :
    Over M t x y ↔ Step M t x y := by
  rw [over_iff]
  cases t <;> simp [Step,guard,timerGuard,eligible,advance,update,tick,rate,ceiling,enabled]

theorem rows_eq (M : ℕ) (t : Option ℕ) : (rows M t).Step = Step M t := by
  funext x y
  apply propext
  rw [← over_int]
  simp only [Rows.Step,Rows.lhs_eq,rows_A,rows_B,Over,Int.cast_id]
  rfl

/-- A uniform polynomial magnitude bound, including every constant and
the two orientations of the affine timer update. -/
def cost (M : ℕ) (t : Option ℕ) : ℤ :=
  M + ((t.getD 0 : ℕ) + 1 : ℤ)^2 + 2

theorem entry_bound (M : ℕ) (t : Option ℕ) :
    (∀ i j, |(rows M t).A i j| ≤ cost M t) ∧
    (∀ i j, |(rows M t).B i j| ≤ cost M t) ∧
    (∀ i, |(rows M t).rhs i| ≤ cost M t) := by
  have base : 2 ≤ cost M t := by
    unfold cost
    have := sq_nonneg (((t.getD 0 : ℕ) : ℤ) + 1)
    omega
  have kb : |K t| ≤ cost M t := by
    cases t with
    | none => simp only [K,abs_one]; omega
    | some n =>
      simp only [K,abs_of_nonneg (show 0 ≤ (n : ℤ)+1 by omega),cost,Option.getD_some]
      linarith only [sq_nonneg (n : ℤ),Nat.cast_nonneg (α := ℤ) n,Nat.cast_nonneg (α := ℤ) M]
  have eb : |enabled t| ≤ cost M t := by
    cases t <;> simp only [enabled,abs_zero,abs_one] <;> omega
  have rb : |rate t| ≤ cost M t := by
    cases t <;> simp only [rate,enabled,zero_mul,one_mul,abs_zero] <;> omega
  have cb : |ceiling t| ≤ cost M t := by
    cases t with
    | none => simp only [ceiling,abs_zero]; omega
    | some n =>
      simp only [ceiling,K,abs_le,cost,Option.getD_some]
      constructor <;> linarith only [sq_nonneg (n : ℤ),Nat.cast_nonneg (α := ℤ) n,
        Nat.cast_nonneg (α := ℤ) M]
  have mb : (M : ℤ) ≤ cost M t := by
    unfold cost
    have := sq_nonneg (((t.getD 0 : ℕ) : ℤ) + 1)
    omega
  have b₀ : 0 ≤ cost M t := by omega
  have b₁ : 1 ≤ cost M t := by omega
  have c : (rows M t).rhs = rhs t := rfl
  simp [Fin.forall_fin_succ,rows_A,rows_B,A,B,c,rhs,kb,eb,rb,cb,mb,base,b₀,b₁]

end SLC.Spectrum
