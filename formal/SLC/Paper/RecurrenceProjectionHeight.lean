import SLC.Paper.RecurrenceProjectionDegree
import SLC.Paper.IntegerLiftBits

/-!
# Polynomial coefficient bounds for the matrices in Lemma 66

Widths measure magnitudes. The determinant estimate is applied only to
degree-one matrices. Later products use the coefficient convolution.
-/

namespace SLC.RecurrenceProjection

open Polynomial Matrix Finset IntegerLift

variable {m n r a b d e : ℕ}

/-- Each coefficient has magnitude at most 2^a. -/
def Small (p : ℤ[X]) (d a : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ k, |p.coeff k| ≤ (2 : ℤ)^a

theorem Small.zero (d a : ℕ) : Small 0 d a := by
  simp only [Small,natDegree_zero,coeff_zero,abs_zero]
  exact ⟨Nat.zero_le _,fun _ => by positivity⟩

theorem Small.one (d a : ℕ) : Small 1 d a := by
  refine ⟨by simp,fun k => ?_⟩
  rw [coeff_one]
  split
  · rw [abs_one]
    exact one_le_pow₀ (by decide)
  · rw [abs_zero]
    positivity

theorem Small.mul {p q : ℤ[X]} (hp : Small p d a) (hq : Small q e b) :
    Small (p*q) (d+e) (a+b+(d+e)) := by
  have deg := natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1)
  refine ⟨deg,fun k => ?_⟩
  by_cases large : d+e < k
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt large),abs_zero]
    positivity
  rw [coeff_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ antidiagonal k, (2 : ℤ)^(a+b) := by
      refine sum_le_sum fun ij _ => ?_
      rw [abs_mul,pow_add]
      exact mul_le_mul (hp.2 _) (hq.2 _) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,Nat.card_antidiagonal,nsmul_eq_mul,pow_add _ (a+b),mul_comm]
      have le : k+1 ≤ 2^(d+e) := (Nat.succ_le_succ (le_of_not_gt large)).trans Nat.lt_two_pow_self
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)

def Table {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ[X]) (d a : ℕ) : Prop :=
  ∀ i j, Small (M i j) d a

theorem Table.mul {L : Matrix (Fin m) (Fin r) ℤ[X]} {W : Matrix (Fin r) (Fin n) ℤ[X]}
    (hL : Table L d a) (hW : Table W e b) :
    Table (L*W) (d+e) (a+b+(d+e)+r) := by
  intro i j
  refine ⟨degree_mul (fun i j => (hL i j).1) (fun i j => (hW i j).1) i j,fun k => ?_⟩
  rw [Matrix.mul_apply,finset_sum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin r, (2 : ℤ)^(a+b+(d+e)) :=
      sum_le_sum fun l _ => ((hL i l).mul (hW l j)).2 k
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add _ _ r,mul_comm]
      have le : r ≤ 2^r := Nat.lt_two_pow_self.le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)

def detBits (r a : ℕ) := (r + (a+1))*r

theorem Table.det {M : Matrix (Fin r) (Fin r) ℤ[X]} (h : Table M 1 a) :
    Small M.det r (detBits r a) := by
  refine ⟨by simpa using degree_det (M := M) (fun i j => (h i j).1),fun k => ?_⟩
  have bound := det_height M (fun i j => (h i j).2) (fun i j => (h i j).1) k
  rw [Fintype.card_fin] at bound
  apply bound.trans
  have fac : r.factorial ≤ (2^r)^r :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  unfold detBits
  rw [pow_mul,pow_add,pow_succ',mul_pow ((2:ℤ)^r) (2*2^a) r]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fac) (by positivity)

theorem Table.adj {M : Matrix (Fin r) (Fin r) ℤ[X]} (h : Table M 1 a) :
    Table M.adjugate r (detBits r a) := by
  intro i j
  rw [adjugate_apply]
  apply Table.det
  intro k l
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · exact Small.one _ _
    · exact Small.zero _ _
  · exact h _ _

theorem select_table (J : Fin r → Fin m) : Table (select ℤ[X] J) 0 0 := by
  intro i j
  rw [select,submatrix_apply,Matrix.one_apply]
  split
  · exact Small.one _ _
  · exact Small.zero _ _

/-- Width of the multiplier numerator. The three additions outside the
determinants account for multiplication by U, selection and scalar scaling. -/
def multiplierBits (m r a b c : ℕ) :=
  let u := c + detBits r a + (m+r) + r
  let t := u + 0 + (m+r+0) + r
  detBits r b + t + (r+(m+r+0))

theorem multiplier_table {c : ℕ} {L : Matrix (Fin m) (Fin r) ℤ[X]}
    {W : Matrix (Fin r) (Fin n) ℤ[X]} {Y : Matrix (Fin n) (Fin r) ℤ[X]}
    (hL : Table L 1 a) (hW : Table W 1 b) (hY : Table Y m c)
    (J : Fin r → Fin m) (I : Fin r → Fin n) :
    Table (multiplier L W Y J I) (r+(m+r)) (multiplierBits m r a b c) := by
  have h : Table (L.submatrix J id) 1 a := fun i j => hL (J i) j
  have g : Table (W.submatrix id I) 1 b := fun i j => hW i (I j)
  intro i j
  exact g.det.mul (((hY.mul h.adj).mul (select_table J)) i j)

end SLC.RecurrenceProjection
