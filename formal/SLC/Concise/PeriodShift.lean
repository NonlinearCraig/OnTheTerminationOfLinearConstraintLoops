import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common integral displacement for the periodic guards (Lemma 73)

The shift uses integer combinations of a finite family of integral
generators. Rounding is done only once, at the initial state. The
rounding errors are bounded in the coordinates of this family, so no
norm of an inverse basis matrix is needed. The affine forcing and the
right hand sides may depend on time.
-/

namespace SLC.PeriodShift

open Finset

variable {X I J : Type} [AddCommGroup X] [Fintype I] [Fintype J]

def orbit (T : X →+ X) (d : ℕ → X) (x : X) : ℕ → X
  | 0 => x
  | t+1 => T (orbit T d x t) + d t

def power (T : X →+ X) : ℕ → X →+ X
  | 0 => AddMonoidHom.id X
  | t+1 => T.comp (power T t)

theorem orbit_add (T : X →+ X) (d : ℕ → X) (x b : X) (t : ℕ) :
    orbit T d (x+b) t = orbit T d x t + power T t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit,ih,map_add,orbit,add_right_comm]
    rfl

noncomputable def response (T : X →+ X) (g : X →+ ℝ) (u : X) (t : ℕ) :=
  g (power T t u)

noncomputable def shift (U : I → X) (a : I → ℝ) (L : ℕ) : X :=
  ∑ i, ⌊L * a i⌋ • U i

noncomputable def slack (T : X →+ X) (d : ℕ → X) (g : X →+ ℝ)
    (h : ℕ → ℝ) (x : X) (t : ℕ) :=
  g (orbit T d x t) - h t

theorem shift_eq (T : X →+ X) (d : ℕ → X) (g : X →+ ℝ) (h : ℕ → ℝ)
    (x : X) (U : I → X) (a : I → ℝ) (L t : ℕ) :
    slack T d g h (x + shift U a L) t =
      slack T d g h x t + ∑ i, (⌊L*a i⌋ : ℤ) * response T g (U i) t := by
  simp only [slack,orbit_add,map_add,shift,map_sum,map_zsmul,zsmul_eq_mul,response]
  ring

/-- Tail bounds are uniform in the subsequent choice of L. -/
def Bounded (H f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N, ∀ t ≥ N, |f t| ≤ C * H t

def Dominates (H f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ t ≥ N, c * H t ≤ f t

private theorem round_error (a x : ℝ) : a*x - |x| ≤ (⌊a⌋ : ℤ) * x := by
  have small : |a - (⌊a⌋ : ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
    linarith only [Int.lt_floor_add_one a]
  have b : (a - (⌊a⌋ : ℤ)) * x ≤ |x| := calc
    _ ≤ |(a - (⌊a⌋ : ℤ)) * x| := le_abs_self _
    _ ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) small
  linarith only [b]

theorem round_sum (a p : I → ℝ) (L : ℕ) :
    L * (∑ i, a i * p i) - ∑ i, |p i| ≤ ∑ i, (⌊L*a i⌋ : ℤ) * p i := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact round_error _ _

theorem common_time {P : I → ℕ → Prop}
    (h : ∀ i, ∃ N, ∀ t ≥ N, P i t) :
    ∃ N, ∀ t ≥ N, ∀ i, P i t := by
  classical
  choose n ok using h
  refine ⟨∑ i, n i,fun t ht i => ok i t ?_⟩
  exact (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ht

theorem sum_bound {H : ℕ → ℝ} {p : I → ℕ → ℝ} (h : ∀ i, Bounded H (p i)) :
    ∃ B : ℝ, ∃ N, ∀ t ≥ N, (∑ i, |p i t|) ≤ B * H t := by
  unfold Bounded at h
  choose c b using h
  obtain ⟨N,ok⟩ := common_time b
  refine ⟨∑ i, c i,N,fun t ht => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i _ => ok t ht i

theorem row_shift {H f : ℕ → ℝ} {p : I → ℕ → ℝ} {a : I → ℝ}
    (nonneg : ∀ t, 0 ≤ H t)
    (old : Bounded H f) (err : ∀ i, Bounded H (p i))
    (dominant : Dominates H (fun t => ∑ i, a i * p i t)) :
    ∃ K : ℕ, ∀ L : ℕ, K ≤ L → ∃ N, ∀ t ≥ N,
      0 ≤ f t + ∑ i, (⌊L*a i⌋ : ℤ) * p i t := by
  obtain ⟨B,b,hb⟩ := sum_bound err
  obtain ⟨A,x,hx⟩ := old
  obtain ⟨c,hc,y,hy⟩ := dominant
  obtain ⟨K,hK⟩ := exists_nat_gt ((A+B)/c)
  refine ⟨K,fun L hL => ⟨max b (max x y),fun t ht => ?_⟩⟩
  have big := (div_lt_iff₀ hc).mp (hK.trans_le (Nat.cast_le.mpr hL))
  have cmp := mul_le_mul_of_nonneg_right big.le (nonneg t)
  have lo := mul_le_mul_of_nonneg_left (hy t (by omega)) (Nat.cast_nonneg (α := ℝ) L)
  have approx := round_sum a (fun i => p i t) L
  linarith only [(abs_le.mp (hx t (by omega))).1,hb t (by omega),cmp,lo,approx]

/-- A fixed row is unchanged on the lattice. Every other row has a
positive growing real direction, measured on its own scale. -/
def Ready (T : X →+ X) (d : ℕ → X) (g : X →+ ℝ) (h : ℕ → ℝ)
    (x : X) (U : I → X) (a : I → ℝ) : Prop :=
  ((∀ i t, response T g (U i) t = 0) ∧ (∃ N, ∀ t ≥ N, 0 ≤ slack T d g h x t)) ∨
  ∃ H : ℕ → ℝ, (∀ t, 0 ≤ H t) ∧ Bounded H (slack T d g h x) ∧
    (∀ i, Bounded H (response T g (U i))) ∧
    Dominates H (fun t => ∑ i, a i * response T g (U i) t)

/-- One integer shift, one initial state and one time for every row. -/
theorem common_shift (T : X →+ X) (d : ℕ → X) (g : J → X →+ ℝ) (h : J → ℕ → ℝ)
    (x : X) (U : I → X) (a : I → ℝ)
    (ready : ∀ j, Ready T d (g j) (h j) x U a) :
    ∃ K : ℕ, ∀ L : ℕ, K ≤ L → ∃ N, ∀ t ≥ N, ∀ j,
      h j t ≤ g j (orbit T d (x + shift U a L) t) := by
  have each (j : J) : ∃ K : ℕ, ∀ L : ℕ, K ≤ L → ∃ N, ∀ t ≥ N,
      0 ≤ slack T d (g j) (h j) (x + shift U a L) t := by
    simp only [shift_eq]
    rcases ready j with ⟨zero,n,ok⟩|⟨H,nn,old,err,dom⟩
    · exact ⟨0,fun _ _ => ⟨n,fun t ht => by simpa [zero] using ok t ht⟩⟩
    · exact row_shift nn old err dom
  obtain ⟨K,hK⟩ := common_time each
  refine ⟨K,fun L hL => ?_⟩
  obtain ⟨N,hN⟩ := common_time (hK L hL)
  exact ⟨N,fun t ht j => sub_nonneg.mp (hN t ht j)⟩

end SLC.PeriodShift
