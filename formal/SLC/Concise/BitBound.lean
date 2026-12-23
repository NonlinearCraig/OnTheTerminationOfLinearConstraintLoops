import SLC.Concise.BitCore

/-! # Uniform deviation bound on the entire real transition polyhedron -/

namespace SLC.Bit

open Grid Rows Finset
noncomputable section

variable {v m d k n : ℕ} (S : System v m d k)

/-- An integral reference matrix, independent of the parameter. -/
def matrix : Fin (size m d) → Vec (size m d) :=
  pack (fun i => unitVec (si i)) (fun j => pack 0 (S.G.L j) 0 0)
    (unitVec 0) (unitVec eta)

def action (M : Fin n → Vec n) (x : W n) (i : Fin n) : ℝ :=
  ∑ j, (M i j : ℝ) * x j

def CloseTo (M : Fin n → Vec n) (C : ℝ) (E : W n → W n → Prop) : Prop :=
  ∀ x y, E x y → ∀ i, |y i - action M x i| ≤ C

private theorem unit (x : W n) (i : Fin n) :
    (∑ j, (unitVec i j : ℝ) * x j) = x i := by
  simp [unitVec,ite_mul]

theorem data (x : W (size m d)) (i : Fin d) :
    action (matrix S) x (yi i) = ∑ j, (S.G.L i j : ℝ) * pos x j := by
  have e : matrix S (yi i) = pack (0 : Vec m) (S.G.L i) 0 0 := by
    simp only [matrix,yi,pack,Fin.cons_succ,Fin.append_right]
  simp only [action,e,pack,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,
    Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,Int.cast_zero,
    zero_mul,zero_add,sum_const_zero]
  rfl

private theorem simplex {x : W (size m d)} (a : Side S x) (i : Fin m) :
    |sel x i| ≤ 1 := by
  rw [abs_of_nonneg (a.1 i)]
  exact (single_le_sum (fun j _ => a.1 j) (mem_univ i)).trans_eq a.2.1

private theorem bounded_average {x : W (size m d)} (a : Side S x) (f : Fin m → ℤ) :
    |∑ j, (f j : ℝ) * sel x j| ≤ ∑ j, |(f j : ℝ)| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (simplex S a _)

def radius : ℝ :=
  2 + 2 * (∑ j, |(S.sign j : ℝ)|) + ∑ i, ∑ j, |(S.G.offset j i : ℝ)|

theorem radius_nonneg : 0 ≤ radius S := by
  unfold radius
  positivity

theorem deviation (l : Fin m → Bool) (p : ℕ) :
    CloseTo (matrix S) (radius S) (Edge S l p) := by
  rintro x y ⟨_,yl,yu,a,b,dyn,xl,xu,_⟩ j
  have posSign : 0 ≤ ∑ j, |(S.sign j : ℝ)| := by positivity
  have posOff : 0 ≤ ∑ i, ∑ j, |(S.G.offset j i : ℝ)| := by positivity
  unfold radius
  cases j using Fin.cases with
  | zero =>
    have label (u : W (size m d)) (hu : Side S u) :
        |u 0| ≤ ∑ j, |(S.sign j : ℝ)| := by
      rw [hu.2.2.2]
      exact bounded_average S hu _
    have e : action (matrix S) x 0 = x 0 := unit x 0
    rw [e]
    exact (abs_sub _ _).trans (by linarith only [label y b,label x a,posOff])
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have e : action (matrix S) x eta = x eta := unit x eta
      change |y eta - action (matrix S) x eta| ≤ _
      rw [e]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    | succ j =>
      cases j using Fin.addCases with
      | left i =>
        have h : matrix S (si i) = unitVec (si i) := by
          simp only [matrix,si,pack,Fin.cons_succ,Fin.append_left]
        have e : action (matrix S) x (si i) = sel x i := by
          rw [action,h]
          exact unit _ _
        change |sel y i - action (matrix S) x (si i)| ≤ _
        rw [e]
        exact (abs_sub _ _).trans (by linarith only [simplex S a i,simplex S b i,posSign,posOff])
      | right i =>
        change |pos y i - action (matrix S) x (yi i)| ≤ _
        rw [data,dyn.1 i,add_sub_cancel_left]
        have avg := bounded_average S a (fun j => S.G.offset j i)
        have h : (∑ j, |(S.G.offset j i : ℝ)|) ≤ ∑ q, ∑ j, |(S.G.offset j q : ℝ)| :=
          single_le_sum (f := fun q => ∑ j, |(S.G.offset j q : ℝ)|)
            (fun _ _ => by positivity) (mem_univ i)
        exact avg.trans (h.trans (le_add_of_nonneg_left (by positivity)))

end
end SLC.Bit
