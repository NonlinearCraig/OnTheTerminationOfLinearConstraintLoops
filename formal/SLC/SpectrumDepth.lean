import SLC.SpectrumLower
import Mathlib.Algebra.BigOperators.Fin

/-!
# The optimal tuple for the four-coordinate construction

The first component bounds the slack. Once it is negative,
the remaining M+1 components suffice. The time coordinate never
appears in any component.
-/
namespace SLC.Spectrum
open Ranking

variable (M : ℕ) (t : Option ℕ)

def value : ℕ → Vec 4 → ℤ
  | 0, x => ((M:ℤ)+1)*K t*x 2 - x 1
  | i+1, x => ((M:ℤ)+1)*x 0 - M*((M:ℤ)-i)*x 1

def component : ℕ → Affine 4
  | 0 => ⟨![0,-1,(((M:ℤ)+1)*K t : ℤ),0],0⟩
  | i+1 => ⟨![(M:ℚ)+1,-((M:ℚ)*(M-i)),0,0],0⟩

theorem evaluate (i : ℕ) (x : Vec 4) : (component M t i).eval x = (value M t i x : ℚ) := by
  cases i <;> simp [value,component,Affine.eval,Fin.sum_univ_succ] <;> ring

private theorem first {x : Vec 4} (g : guard M t x) :
    ∃ i ≤ M+1, 0 ≤ value M t i x ∧ ∀ j < i, value M t j x < 0 := by
  have last : 0 ≤ value M t (M+1) x := by
    rw [value,sub_self,mul_zero,zero_mul,sub_zero]
    exact mul_nonneg (by omega) g.2.2.1
  have some : ∃ i, 0 ≤ value M t i x := ⟨_,last⟩
  refine ⟨Nat.find some,Nat.find_min' some last,Nat.find_spec some,fun j hj => ?_⟩
  exact lt_of_not_ge (Nat.find_min some hj)

private theorem fall {x : Vec 4} (g : guard M t x) (j : ℕ)
    (prev : ∀ i < j, value M t i x < 0) :
    1 ≤ value M t j x - value M t j (update t x) := by
  have pos := g.1
  cases j with
  | zero =>
    simp [value,update]
    linarith only [pos]
  | succ j =>
    have bound : value M t (j+1) x < ((M:ℤ)+1) * x 1 := by
      cases j with
      | zero =>
        have base := prev 0 (by omega)
        have lt := mul_le_mul_of_nonneg_left g.2.2.2.1 (show 0 ≤ (M:ℤ)+1 by omega)
        simp only [value, Nat.cast_zero] at base ⊢
        linarith only [base,lt]
      | succ i =>
        have before := prev (i+1) (by omega)
        simp only [value,Nat.cast_add,Nat.cast_one] at before ⊢
        linarith only [before,pos]
    have eq : value M t (j+1) x - value M t (j+1) (update t x) =
        ((M:ℤ)+1) * x 1 - value M t (j+1) x := by
      simp [value,update]
      ring
    omega

theorem upper {k : ℕ} (hk : M+2 ≤ k+1) :
    Multiphase (Step M t) (fun i : Fin (k+1) => (component M t i.val).eval) := by
  rintro x _ ⟨g,rfl⟩
  obtain ⟨i,hi,on,off⟩ := first M t g
  refine ⟨⟨i,by omega⟩,?_,?_,?_⟩
  · simp only [evaluate]
    exact_mod_cast on
  · intro j hj
    simp only [evaluate]
    exact_mod_cast (off j.val hj).le
  · intro j hj
    simp only [evaluate]
    exact_mod_cast fall M t g j.val (fun l hl => off _ (lt_of_lt_of_le hl hj))

theorem depth (ok : ∀ j, t = some j → 1 ≤ j) (k : ℕ) :
    (∃ f : Fin (k+1) → Affine 4, Multiphase (Step M t) (fun i => (f i).eval)) ↔ M+2 ≤ k+1 :=
  ⟨fun ⟨_,rank⟩ => lower M t ok rank,fun hk => ⟨_,upper M t hk⟩⟩

end SLC.Spectrum
