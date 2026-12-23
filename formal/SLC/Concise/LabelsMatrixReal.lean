import SLC.Concise.LabelsMatrixRational
import SLC.Paper.SignsCover

/-!
# The recovered matrix works on the entire real polyhedron

Rational density transfers the uniform error inequalities to the real
points. In the converse direction any nonzero residual on an integral
recession direction would be magnified by translation from a real edge.
-/

namespace SLC.Labels
open Finset IntegerHull IntegerHull.Box Separations

variable {n r b m : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

private noncomputable def side (i : Fin n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(M (Rows.unitVec j) i : ℝ)) (fun j => if j = i then 1 else 0)

private theorem two_sides (i : Fin n) (C : ℝ) (v : Fin n ⊕ Fin n → ℝ) :
    (∀ t : Bool, -C ≤ ∑ j, (if t then side M i else -side M i) j * v j) ↔
    |v (.inr i) - ∑ j, (M (Rows.unitVec j) i : ℝ) * v (.inl j)| ≤ C := by
  have eq : (∑ j, side M i j * v j) =
      v (.inr i) - ∑ j, (M (Rows.unitVec j) i : ℝ) * v (.inl j) := by
    simp [side,Fintype.sum_sum_type,ite_mul,sub_eq_add_neg,add_comm]
  rw [← eq,abs_le]
  simp only [Bool.forall_bool,Bool.false_eq_true,if_false,if_true,Pi.neg_apply,
    neg_mul,sum_neg_distrib,neg_le_neg_iff]
  exact and_comm

theorem real_of_tested (hp : Height P (2^b)) (hm : MatrixSize M m) (h : Tested P M b) :
    RealDeviation P M := by
  let A : Fin r → Fin n ⊕ Fin n → ℚ := fun i =>
    Sum.elim (fun j => P.A i j) (fun j => P.B i j)
  let c : Fin r → ℚ := fun i => P.rhs i
  let C := (2:ℝ)^errorBits n b m
  refine ⟨C,fun x y hx i => ?_⟩
  let U (_ : Unit) (t : Bool) := if t then side M i else -side M i
  let V (_ : Unit) (_ : Bool) := -C
  have cov (w : Fin n ⊕ Fin n → ℚ) (hw : ∀ k, c k ≤ ∑ j, A k j * w j) :
      ∃ u, ∀ t, V u t ≤ ∑ j, U u t j * (w j : ℝ) := by
    let z : QEdge n := (fun j => w (.inl j),fun j => w (.inr j))
    have e : Over ℚ P z.1 z.2 := by
      intro k
      simpa only [A,c,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hw k
    refine ⟨(),(two_sides M i C (fun j => w j)).mpr ?_⟩
    have q := rational_bound P M hp hm h e i
    change |w (.inr i) - ∑ j, (M (Rows.unitVec j) i : ℚ) * w (.inl j)| ≤ _ at q
    unfold C
    exact_mod_cast q
  have he (k) : (c k : ℝ) ≤ ∑ j, (A k j : ℝ) * (Sum.elim x y) j := by
    simpa only [c,A,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_intCast]
      using hx k
  obtain ⟨u,hv⟩ := SLC.Paper.dense_cover A c U V cov _ he
  exact (two_sides M i C (Sum.elim x y)).mp hv

private theorem translated (a : Vec n) (x : Fin n → ℝ) (t : ℝ) (u : Vec n) :
    (∑ j, (a j : ℝ) * (x j + t * u j)) =
      (∑ j, (a j : ℝ) * x j) + t * ((∑ j, a j * u j : ℤ) : ℝ) := by
  simp only [mul_add,sum_add_distrib,Int.cast_sum,Int.cast_mul,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)

theorem tested_of_real (h : RealDeviation P M) {x y : Fin n → ℝ}
    (e : Over ℝ P x y) (b : ℕ) : Tested P M b := by
  obtain ⟨C,hc⟩ := h
  let t := 2*|C|+1
  have pos : 0 < t := by unfold t; positivity
  intro z mem
  let u (j : Fin n) := x j + t * z.1 j
  let v (j : Fin n) := y j + t * z.2 j
  have step : Over ℝ P u v := by
    intro i
    unfold u v
    rw [translated,translated,add_add_add_comm,← mul_add,← Int.cast_add,
      ← Rows.lhs_eq]
    exact le_add_of_le_of_nonneg (e i)
      (mul_nonneg pos.le (by exact_mod_cast ((rays_iff P _).mp mem).2 i))
  funext i
  by_contra ne
  have low : 1 ≤ |z.2 i - M z.1 i| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have low' : (1:ℝ) ≤ |(z.2 i : ℝ) - M z.1 i| := by exact_mod_cast low
  have le : t ≤ |t * ((z.2 i : ℝ) - M z.1 i)| := by
    rw [abs_mul,abs_of_pos pos]
    exact le_mul_of_one_le_right pos.le low'
  have base := abs_le.mp (hc _ _ e i)
  have upd := hc _ _ step i
  have mm : M z.1 i = ∑ j, M (Rows.unitVec j) i * z.1 j := by
    simpa only [mul_comm] using entry M z.1 i
  unfold u v at upd
  rw [translated (fun j => M (Rows.unitVec j) i),← mm,abs_le] at upd
  have upper : |t * ((z.2 i : ℝ) - M z.1 i)| ≤ 2*C := by
    rw [abs_le]
    constructor <;> linarith only [upd,base]
  have bad := le.trans upper
  unfold t at bad
  linarith only [bad,le_abs_self C]

theorem recover_correct (hp : Height P (2^b)) (h : ∃ M, RealDeviation P M) :
    RealDeviation P (recover P b) ∧ MatrixSize (recover P b) (matrixBits n b) := by
  refine ⟨?_,recover_size P b⟩
  by_cases empty : ∃ x y, Over ℝ P x y
  · obtain ⟨x,y,e⟩ := empty
    obtain ⟨M,hm⟩ := h
    exact real_of_tested P _ hp (recover_size P b)
      (recover_tested P M (tested_of_real P M hm e b))
  · exact ⟨0,fun x y e => (empty ⟨x,y,e⟩).elim⟩

end SLC.Labels
