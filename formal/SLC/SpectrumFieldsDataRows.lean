import SLC.SpectrumFields
import SLC.SpectrumBits
import SLC.SpectrumEndsBounds

/-!
# Explicit integer matrices for the field spectrum

In the finite case the guard uses 2b = q and both equations use qa = p.
Thus the guard and update rows are cleared separately.
-/

namespace SLC.SpectrumFields

open Spectrum (MatrixStep cost)

variable {n r : ℕ}

def makeRows (A B : Fin r → Vec n) (c : Fin r → ℤ) : Rows n r where
  rhs := c
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    (∑ j, A i j * z.1 j) + ∑ j, B i j * z.2 j) (by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      omega)

@[simp] theorem makeRows_A (A B : Fin r → Vec n) (c : Fin r → ℤ) :
    (makeRows A B c).A = A := by
  funext i j
  simp [Rows.A,makeRows,Rows.unitVec,mul_ite]

@[simp] theorem makeRows_B (A B : Fin r → Vec n) (c : Fin r → ℤ) :
    (makeRows A B c).B = B := by
  funext i j
  simp [Rows.B,makeRows,Rows.unitVec,mul_ite]

@[simp] theorem makeRows_rhs (A B : Fin r → Vec n) (c : Fin r → ℤ) :
    (makeRows A B c).rhs = c := rfl

def finiteRows (p q : ℕ) : Rows 2 7 :=
  makeRows ![![0,1],![1,0],![-2,q],![p,-(q:ℤ)],![-(p:ℤ),q],![0,p],![0,-(p:ℤ)]]
    ![0,0,0,![-(q:ℤ),0],![q,0],![0,-(q:ℤ)],![0,q]] ![1,0,0,0,0,0,0]

def slackRows (M : ℕ) : Rows 3 10 := makeRows (Slack.A M) Slack.B Slack.rhs

theorem finite_small {p q t : ℕ} (hq : q ≤ p) (hp : p ≤ 2*t) :
    Spectrum.Small (finiteRows p q) 0 (some t) := by
  have a : 2 ≤ cost 0 (some t) := by
    simp only [cost,Option.getD_some]
    linarith only [sq_nonneg ((t:ℤ)+1)]
  have b : (p:ℤ) ≤ cost 0 (some t) := by
    simp only [cost,Option.getD_some]
    linarith only [show (p:ℤ) ≤ 2*t by exact_mod_cast hp,sq_nonneg (t:ℤ)]
  have c : (q:ℤ) ≤ cost 0 (some t) := by omega
  have e : 1 ≤ cost 0 (some t) := by omega
  have f : 0 ≤ cost 0 (some t) := by omega
  simp [Spectrum.Small,finiteRows,Fin.forall_fin_succ,a,b,c,e,f]

theorem slack_small (M : ℕ) : Spectrum.Small (slackRows M) M none := by
  have a : 2 ≤ cost M none := by simp [cost]; omega
  have b : (M:ℤ) ≤ cost M none := by simp [cost]; omega
  have c : 1 ≤ cost M none := by omega
  have d : 0 ≤ cost M none := by omega
  simp [Spectrum.Small,slackRows,Slack.A,Slack.B,Slack.rhs,Fin.forall_fin_succ,a,b,c,d]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
theorem slack_matrix (M : ℕ) : MatrixStep (F := K) (slackRows M) = Slack.Step M := by
  funext x y
  simp only [MatrixStep,slackRows,makeRows_A,makeRows_B,makeRows_rhs]
  rfl

theorem finite_matrix {p q : ℕ} {a b : K} (hq : 1 ≤ q) (ha : q*a = p) (hb : 2*b = q)
    (x y : Fin 2 → K) : MatrixStep (finiteRows p q) x y ↔ Sharp.Step a b (x 0,x 1) (y 0,y 1) := by
  have pos : 0 < (q:K) := Nat.cast_pos.mpr hq
  have ax := congrArg (fun t => t*x 0) ha
  have ay := congrArg (fun t => t*x 1) ha
  have by' := congrArg (fun t => t*x 1) hb
  simp [MatrixStep,finiteRows,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Sharp.Step,Sharp.guard,Sharp.advance]
  constructor
  · rintro ⟨i,j,k,l,m,n,o⟩
    refine ⟨⟨i,j,by linarith only [by',k]⟩,?_,?_⟩
    · apply mul_left_cancel₀ pos.ne'
      linarith only [l,m,ax]
    · apply mul_left_cancel₀ pos.ne'
      linarith only [n,o,ay]
  · rintro ⟨⟨i,j,k⟩,l,m⟩
    rw [l,m]
    refine ⟨i,j,by linarith only [k,by'],?_,?_,?_,?_⟩ <;> linarith only [ax,ay]

end SLC.SpectrumFields
