import SLC.Paper.RegularSignsBlocks
import SLC.Paper.RegularSignsFirst
import Mathlib.Data.Fintype.EquivFin

/-!
# Polynomial matrices and the first layer in operator notation

Index sets are arbitrary finite types. Forward-shift evaluation is
identified with the actual sliding-window equations coefficient by
coefficient, including polynomial matrices of degree zero.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem act_coeff (p : ℝ[X]) (x : Seq) (n l : ℕ) (h : p.natDegree < l) :
    act p x n = ∑ i : Fin l, p.coeff i.val * x (n+i.val) := by
  conv => lhs; rw [p.as_sum_range_C_mul_X_pow' h]
  rw [act_sum,Finset.sum_apply,sum_range]
  exact sum_congr rfl fun j _ => by rw [act_mul,act_const,Pi.smul_apply,smul_eq_mul,act_shift]

def Kernel (T : I → J → ℝ[X]) (x : J → Seq) := ∀ i, rows T x i = 0

def coefficients (T : I → J → ℝ[X]) (l : ℕ) (e : Fin (Fintype.card J) ≃ J) :
    Windows.Matrix I l (Fintype.card J) := fun i t j => (T i (e j)).coeff t.val

omit [Fintype I] in
theorem kernel_iff (T : I → J → ℝ[X]) (l : ℕ) (e : Fin (Fintype.card J) ≃ J)
    (deg : ∀ i j, (T i j).natDegree ≤ l+1) (x : J → Seq) :
    Kernel T x ↔ Windows.Solves (coefficients T l e) (fun n j => x (e j) n) := by
  have eval (i : I) (n : ℕ) : rows T x i n =
      ∑ t, ∑ j, coefficients T l e i t j * x (e j) (n+t.val) := by
    rw [rows,Finset.sum_apply,← e.sum_comp (fun j => act (T i j) (x j) n),sum_comm (s := univ (α := Fin (l+2)))]
    exact sum_congr rfl fun j _ => act_coeff _ _ _ _ (Nat.lt_succ_of_le (deg _ _))
  exact ⟨fun h n i => (eval i n).symm.trans (congrFun (h i) n),
    fun h i => funext fun n => (eval i n).trans (h n i)⟩

/-- One positive rate with the specified support. -/
def Piece (T : I → J → ℝ[X]) (r : ℝ) (P : J → Prop) :=
  ∃ y : J → Seq, Kernel T y ∧ (∀ j, Block r (y j)) ∧
    ∀ j, (P j → ∀ n, r^n ≤ y j n) ∧ (¬P j → y j = 0)

omit [Fintype I] in
private theorem of_window_piece {T : I → J → ℝ[X]} {l : ℕ} (e : Fin (Fintype.card J) ≃ J)
    (deg : ∀ i j, (T i j).natDegree ≤ l+1) {r : ℝ} (hr : 0 < r)
    {P : Fin (Fintype.card J) → Prop} (piece : Windows.Piece (coefficients T l e) r P) :
    Piece T r (fun j => P (e.symm j)) := by
  obtain ⟨p,eq,degree,sel⟩ := piece
  let y (j : J) (n : ℕ) := r^n * p n (e.symm j)
  refine ⟨y,(kernel_iff T l e deg y).mpr ?_,fun j => of_degree (degree _) _,fun j => ⟨?_,?_⟩⟩
  · have hy : (fun n j => y (e j) n) = (fun n => r^n • p n) := by
      funext n j; simp [y]
    rw [hy]
    exact eq
  · exact fun h n => le_mul_of_one_le_right (pow_pos hr n).le ((sel _).1 h n)
  intro h
  funext n
  simp only [y,(sel _).2 h,mul_zero,Pi.zero_apply]

theorem first_layer [Nonempty J] (T : I → J → ℝ[X]) {x : J → Seq} (eq : Kernel T x)
    (nn : ∀ j n, 0 ≤ x j n) (often : ∀ j N, ∃ n ≥ N, 0 < x j n) :
    ∃ P : J → Prop, (∃ j, P j) ∧
      ((∃ C : ℝ, 1 ≤ C ∧ ∀ r ≥ C, Piece T r P) ∨
        ∃ r : ℝ, 0 < r ∧ Piece T r P ∧
          (∀ j, ¬ P j → RegularSigns.Polynomial.BoundedSum (fun n => r⁻¹ ^ n * x j n)) ∧
          (∀ j, ¬ RegularSigns.Polynomial.BoundedSum (x j) → 1 ≤ r)) := by
  classical
  let e := (Fintype.equivFin J).symm
  let l := ∑ i, ∑ j, (T i j).natDegree
  have deg (i : I) (j : J) : (T i j).natDegree ≤ l+1 := by
    have a : (T i j).natDegree ≤ ∑ j, (T i j).natDegree :=
      single_le_sum (fun j _ => Nat.zero_le (T i j).natDegree) (mem_univ j)
    have b : ∑ j, (T i j).natDegree ≤ l :=
      single_le_sum (fun i _ => Nat.zero_le (∑ j, (T i j).natDegree)) (mem_univ i)
    exact (a.trans b).trans (Nat.le_succ _)
  obtain ⟨P,⟨i,hi⟩,layers⟩ := Windows.first_layer Fintype.card_pos
    ((kernel_iff T l e deg x).mp eq) (fun n j => nn _ _) (fun j => often _)
  refine ⟨fun j => P (e.symm j),⟨e i,by simpa only [e.symm_apply_apply] using hi⟩,?_⟩
  rcases layers with ⟨C,hC,all⟩|⟨r,hr,h,tail,div⟩
  · exact .inl ⟨C,hC,fun r le => of_window_piece e deg (zero_lt_one.trans_le (hC.trans le))
      (all r le)⟩
  refine .inr ⟨r,hr,of_window_piece e deg hr h,fun j hj => ?_,fun j => ?_⟩
  · simpa only [e.apply_symm_apply] using tail (e.symm j) hj
  simpa only [e.apply_symm_apply] using div (e.symm j)

end
end SLC.RegularSigns.Shift
