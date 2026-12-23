import SLC.SharpRank
import Mathlib.Data.Fin.VecNotation

/-!
# The integer instance of Theorem 36

For the lower bound there is a direct argument on integer rays. If
all earlier components are eventually negative on the ray of slope
p+1, the current component must decrease there, forcing a negative
linear part on the ray of slope p. This also handles nonzero intercepts.
-/

namespace SLC.Sharp

open Finset

def ZStep (M : ℕ) (x y : Vec 2) : Prop :=
  Step (2 : ℤ) (M : ℤ) (x 0,x 1) (y 0,y 1)

/-- Use the same affine functions and phase semantics as Corollary 16. -/
def ZRank (M k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Ranking.Affine 2,
    Ranking.Multiphase (ZStep M) (fun i => (f i).eval)

theorem integer_time (M t : ℕ) :
    (∃ x, PathFrom (ZStep M) x t) ↔ t ≤ 2*M+1 := by
  cases t with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨0,fun _ => 0,rfl,by simp⟩⟩
  | succ t =>
    have equivalence : (∃ x, PathFrom (ZStep M) x (t+1)) ↔
        ∃ x, PathFrom (Step (2 : ℤ) (M : ℤ)) x (t+1) := by
      constructor
      · rintro ⟨_,x,_,hs⟩
        exact ⟨_,fun j => (x j 0,x j 1),rfl,hs⟩
      · rintro ⟨_,x,_,hs⟩
        exact ⟨_,fun j => ![(x j).1,(x j).2],rfl,hs⟩
    rw [equivalence, runtime_threshold (by decide : (1:ℤ) ≤ 2),Nat.succ_le_succ_iff]
    omega

private def ray (p y : ℕ) : Vec 2 := ![(p : ℤ)*y,y]

private def slope (f : Ranking.Affine 2) (p : ℕ) : ℚ := f.coeff 0 * p + f.coeff 1

private theorem ray_eval (f : Ranking.Affine 2) (p y : ℕ) :
    f.eval (ray p y) = f.constant + slope f p * y := by
  simp [Ranking.Affine.eval,Fin.sum_univ_two,ray,slope]
  ring

private def target (p y : ℕ) : Vec 2 := ![(2*(p:ℤ)+1)*y,2*y]

private theorem next_ray {M p y : ℕ} (hp : p+1 ≤ M) (hy : 0 < y) :
    ZStep M (ray (p+1) y) (target p y) := by
  change guard (M : ℤ) 1 ((↑(p+1:ℕ) : ℤ)*y,(y : ℤ)) ∧
    ((2*(p:ℤ)+1)*y,2*(y:ℤ)) =
      advance (2 : ℤ) ((↑(p+1:ℕ) : ℤ)*y,(y : ℤ))
  refine ⟨⟨by omega, mul_nonneg (by omega) (by omega),
    mul_le_mul_of_nonneg_right (by omega) (by omega)⟩,?_⟩
  apply Prod.ext <;> simp [advance]
  ring

private theorem drop_ray (f : Ranking.Affine 2) (p y : ℕ) :
    f.eval (ray (p+1) y) - f.eval (target p y) = -slope f p * y := by
  simp [Ranking.Affine.eval,Fin.sum_univ_two,ray,target,slope]
  ring

/-- Simultaneously dominate all earlier intercepts at one integer scale. -/
private theorem negative {k : ℕ} (f : Fin (k+1) → Ranking.Affine 2) (p i : ℕ)
    (hs : ∀ j : Fin (k+1), j.val < i → slope (f j) p < 0) :
    ∃ y : ℕ, 0 < y ∧ ∀ j : Fin (k+1), j.val < i → (f j).eval (ray p y) < 0 := by
  choose n hn using fun j => exists_nat_gt ((f j).constant / (-slope (f j) p))
  let y := (∑ j, n j) + 1
  refine ⟨y,Nat.succ_pos _,fun j hj => ?_⟩
  have hj' : n j ≤ ∑ i, n i := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h := (hn j).trans_le (Nat.cast_le.mpr (show n j ≤ y by unfold y; omega))
  have pos := (div_lt_iff₀ (neg_pos.mpr (hs j hj))).mp h
  rw [ray_eval]
  linarith only [pos]

theorem integer_lower {M k : ℕ} (rank : ZRank M k) : M ≤ k := by
  obtain ⟨f,h⟩ := rank
  have descent (j : Fin (k+1)) (p : ℕ) (hp : p + j.val < M) :
      slope (f j) p < 0 := by
    induction j using WellFoundedLT.induction generalizing p with
    | ind j ih =>
      obtain ⟨y,hy,off⟩ := negative f (p+1) j.val (fun i hi =>
        ih i hi (p+1) (by omega))
      obtain ⟨i,on,_,drop⟩ := h _ _ (next_ray (M := M) (p := p) (by omega) hy)
      have le : j ≤ i := le_of_not_gt fun lt => (off i lt).not_ge on
      have hd := drop j le
      rw [drop_ray] at hd
      exact neg_pos.mp (pos_of_mul_pos_left (zero_lt_one.trans_le hd) (Nat.cast_nonneg y))
  by_contra! small
  obtain ⟨y,hy,off⟩ := negative f 0 (k+1) (fun i _ => descent i 0 (by omega))
  have edge : ZStep M (ray 0 y) ![-(y : ℤ),2*y] := by
    have mz : 0 ≤ (M : ℤ) * y := mul_nonneg (by omega) (by omega)
    have yh : (1 : ℤ) ≤ y := by omega
    simp [ZStep,ray,Step,guard,advance,mz,yh]
  obtain ⟨i,on,_⟩ := h _ _ edge
  exact (off i i.isLt).not_ge on

/-- Component j (zero based) is (M+1)x − M(M−j)y. -/
def affine (M j : ℕ) : Ranking.Affine 2 :=
  ⟨![(M:ℚ)+1,-((M:ℚ)-j)*M],0⟩

private def point (x : Vec 2) : ℚ × ℚ := (x 0,x 1)

private theorem eval_affine (M j : ℕ) (x : Vec 2) :
    (affine M j).eval x = component M ((M:ℚ)+1) M j (point x) := by
  simp [Ranking.Affine.eval, Fin.sum_univ_two, affine, component_apply, point]

private theorem step_cast {M : ℕ} {x y : Vec 2} (e : ZStep M x y) :
    Step (2:ℚ) (M:ℚ) (point x) (point y) := by
  obtain ⟨⟨h₁,h₂,h₃⟩,h⟩ := e
  have f := Prod.mk.inj h
  change (1:ℤ) ≤ x 1 at h₁
  change (0:ℤ) ≤ x 0 at h₂
  change x 0 ≤ (M:ℤ)*x 1 at h₃
  change y 0 = 2*x 0-x 1 ∧ y 1 = 2*x 1 at f
  simp only [Step,point,guard,advance,Prod.mk.injEq]
  exact ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂,by exact_mod_cast h₃⟩,
    by exact_mod_cast f⟩

theorem integer_upper {M k : ℕ} (h : M ≤ k) :
    Ranking.Multiphase (ZStep M) (fun i : Fin (k+1) => (affine M i.val).eval) := by
  have f := explicit (k := M) (a := (2:ℚ)) (b := M) (C := M+1) (r := M)
    (by norm_num) (Nat.cast_nonneg _) (by ring) rfl
  intro x y e
  obtain ⟨i,hi,on,off,drop⟩ := f _ _ (step_cast e)
  simp only [add_zero] at on off
  refine ⟨⟨i,by omega⟩,?_,?_,?_⟩
  · simp only [eval_affine]
    exact on
  · intro j hj
    simp only [eval_affine]
    exact off j.val hj
  · intro j hj
    simp only [eval_affine]
    exact drop j.val hj

theorem integer_rank (M k : ℕ) : ZRank M k ↔ M ≤ k :=
  ⟨integer_lower,fun h => ⟨_,integer_upper h⟩⟩

theorem integers (M : ℕ) :
    (∀ k, ZRank M k ↔ M+1 ≤ k+1) ∧
    ∀ t, (∃ x, PathFrom (ZStep M) x t) ↔ t ≤ 2*M+1 :=
  ⟨fun k => (integer_rank M k).trans Nat.succ_le_succ_iff.symm,integer_time M⟩

end SLC.Sharp
