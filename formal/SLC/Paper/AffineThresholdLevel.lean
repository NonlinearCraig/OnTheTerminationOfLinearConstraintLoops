import SLC.Paper.MarkovTestBox

/-!
# Bounding a feasible level by a small dual representation

Rows have the form Aᵢ x + pᵢ t ≥ bᵢ with pᵢ nonnegative. If a level is
infeasible, Farkas yields a representation of the last unit vector with
objective strictly above that level. Feasibility at some other level
ensures that deleting a nonnegative zero combination cannot lower this
objective. Thus the integer-box estimate applies to a representation
that retains the strict inequality.
-/

namespace SLC.AffineThreshold.Level
open Finset
noncomputable section

variable {n R : ℕ} {I : Type} [Fintype I]
  (A : I → Fin n → ℚ) (p b : I → ℚ)

def vec (i : I) : Fin (n+1) → ℚ := Fin.snoc (A i) (p i)
def last (n : ℕ) : Fin (n+1) → ℚ := Fin.snoc 0 1

def Can (t : ℚ) : Prop := ∃ x : Fin n → ℚ, ∀ i, b i - p i * t ≤ Chain.row (A i) x

def limit (m r R : ℕ) : ℕ := m * (2 * (m * R + 1) + 1)^r

private theorem upper {t : ℚ} (h : Can A p b t)
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (zero : ∀ x, ∑ i, w i * Chain.row (A i) x = 0) :
    ∑ i, w i * b i ≤ (∑ i, w i * p i) * t := by
  obtain ⟨x,hx⟩ := h
  have h := (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)).trans_eq (zero x)
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at h
  exact sub_nonpos.mp h

private theorem represent {t u : ℚ} (h : Can A p b t) (no : ¬ Can A p b u)
    (hp : ∀ i, 0 ≤ p i) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • vec A p i = last n ∧
      u < ∑ i, w i * b i := by
  obtain ⟨w,nn,zero,strict⟩ :=
    (SLC.Paper.farkas (fun i => Chain.row (A i)) (fun i => b i - p i*u)).mp no
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at strict
  let c := ∑ i, w i * p i
  have pos : 0 < c := by
    have nonneg : 0 ≤ c := sum_nonneg fun i _ => mul_nonneg (nn i) (hp i)
    by_contra! neg
    have eq : (∑ i, w i * p i) = 0 := le_antisymm neg nonneg
    have top := upper A p b h w nn zero
    rw [eq,zero_mul] at top strict
    linarith
  refine ⟨fun i => c⁻¹ * w i,fun i => mul_nonneg (inv_pos.mpr pos).le (nn i),?_,?_⟩
  · funext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vec,last,Fin.snoc_last,
        mul_assoc,← mul_sum]
      exact inv_mul_cancel₀ pos.ne'
    · have hj : ∑ i, w i * A i l = 0 := by
        simpa [Chain.row_apply,Pi.single_apply,mul_ite] using zero (Pi.single l 1)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,vec,last,Fin.snoc_castSucc,
        mul_assoc,← mul_sum,hj,mul_zero,Pi.zero_apply]
  · simp only [mul_assoc,← mul_sum]
    exact (lt_inv_mul_iff₀ pos).mpr (sub_pos.mp strict)

private theorem minimal {t u : ℚ} (h : Can A p b t) (no : ¬ Can A p b u)
    (hp : ∀ i, 0 ≤ p i) :
    ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • vec A p i = last n ∧
      u < ∑ i, w i * b i ∧
      ∀ d : I → ℚ, (∀ i, 0 ≤ d i) → (∀ i, d i ≤ w i) →
        (∑ i, d i • vec A p i = 0) → ∑ i, d i < 1 := by
  classical
  have ex : ∃ a : ℕ, ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • vec A p i = last n ∧
      u < ∑ i, w i * b i ∧ ∑ i, w i ≤ a := by
    obtain ⟨w,nn,eq,gt⟩ := represent A p b h no hp
    exact ⟨_,w,nn,eq,gt,Nat.le_ceil _⟩
  obtain ⟨w,nn,eq,gt,le⟩ := Nat.find_spec ex
  refine ⟨w,nn,eq,gt,fun d dn sub zero => ?_⟩
  by_contra! big
  have low : 1 ≤ ∑ i, w i := big.trans (sum_le_sum fun i _ => sub i)
  have pos : 0 < Nat.find ex := by exact_mod_cast zero_lt_one.trans_le (low.trans le)
  have scalar : ∑ i, d i * p i = 0 := by
    simpa [sum_apply,vec] using congrFun zero (Fin.last n)
  have vanish (x) : ∑ i, d i * Chain.row (A i) x = 0 := by
    have coord (j : Fin n) : ∑ i, d i * A i j = 0 := by
      simpa [sum_apply,vec] using congrFun zero j.castSucc
    simp only [Chain.row_apply,mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc,← sum_mul,coord,zero_mul,sum_const_zero]
  have nonpos := upper A p b h d dn vanish
  rw [scalar,zero_mul] at nonpos
  refine Nat.find_min ex (Nat.pred_lt pos.ne') ⟨w - d,
    fun i => sub_nonneg.mpr (sub i),?_,?_,?_⟩
  · simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,eq,zero,sub_zero]
  · simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    linarith only [gt,nonpos]
  · simp only [Pi.sub_apply,sum_sub_distrib,Nat.pred_eq_sub_one,Nat.cast_sub pos,Nat.cast_one]
    linarith only [le,big]

theorem bound {t u : ℚ} (h : Can A p b t) (hp : ∀ i, 0 ≤ p i)
    (integral : ∀ i j, ∃ a : ℤ, (a : ℚ) = vec A p i j)
    (small : ∀ i j, |vec A p i j| ≤ R) (cost : ∀ i, b i ≤ R)
    (large : (limit (Fintype.card I) (n+1) R : ℚ) * R ≤ u) :
    Can A p b u := by
  by_contra no
  obtain ⟨w,nn,eq,gt,minimality⟩ := minimal A p b h no hp
  have unit (j) : |last n j| ≤ 1 := by cases j using Fin.lastCases <;> simp [last]
  have mass := Markov.Box.bounded_of_minimal (vec A p) (last n) integral small unit w nn eq minimality
  apply gt.not_ge
  calc
    _ ≤ ∑ i, w i * R := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cost i) (nn i)
    _ = (∑ i, w i) * R := (sum_mul _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg _)).trans large

end
end SLC.AffineThreshold.Level
