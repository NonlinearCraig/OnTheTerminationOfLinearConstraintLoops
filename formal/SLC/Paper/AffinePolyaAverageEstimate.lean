import SLC.Paper.AffinePolyaAverageWeights

/-!
# The central-band estimate in Lemma 26

First replace the arguments by the common mesh point. Then compare the
two probability weights by their common subweight. Each side has excess
mass equal to the collision probability.
-/

namespace SLC.Saturated.Averaging
open Finset
noncomputable section

def node (N j : ℕ) : ℝ := (j : ℝ) / N

def beta (N D l : ℕ) (b : ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ range (D+1), urn N D l i * b i (node N (l-i))

def diagonal (D : ℕ) (b : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (D+1), bern D i x * b i x

structure Control (D : ℕ) (b : ℕ → ℝ → ℝ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  bound : ∀ i ≤ D, ∀ x ∈ Set.Icc (0 : ℝ) 1, |b i x| ≤ H
  lip : ∀ i ≤ D, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    |b i x - b i y| ≤ H*|x-y|

variable {N D l i : ℕ} {b : ℕ → ℝ → ℝ} {H : ℝ}

theorem support (h : urn N D l i ≠ 0) : i ≤ l ∧ l-i ≤ N := by
  by_cases low : i ≤ l
  · refine ⟨low,?_⟩
    by_contra! bad
    simp [urn,low,Nat.choose_eq_zero_of_lt bad] at h
  · simp [urn,low] at h

theorem distance (hN : 0 < N) (hl : l ≤ N+D) (hi : i ≤ D)
    (active : urn N D l i ≠ 0) :
    |node N (l-i) - atNode N D l| ≤ (D : ℝ)/N := by
  have xi := mesh_interval hN hl
  have il := (support active).1
  have np := Nat.cast_pos (α := ℝ) |>.mpr hN
  have mp : (0 : ℝ) < ((N+D : ℕ) : ℝ) := by positivity
  have eq : (N : ℝ) * (node N (l-i) - atNode N D l) = D*atNode N D l - i := by
    have mesh : ((N : ℝ)+D) * atNode N D l = l := by
      rw [atNode,← Nat.cast_add,mul_div_cancel₀ _ mp.ne']
    rw [mul_sub,node,mul_div_cancel₀ _ np.ne',Nat.cast_sub il]
    linarith
  rw [le_div_iff₀ np,mul_comm,← show |(N : ℝ)*(node N (l-i) - atNode N D l)| =
      (N : ℝ)*|node N (l-i) - atNode N D l| by rw [abs_mul,abs_of_pos np],eq,abs_le]
  have low := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) xi.1
  have high := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) D) xi.2
  have le : (i : ℝ) ≤ D := Nat.cast_le.mpr hi
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem mesh_cost (hN : 0 < N) (hl : l ≤ N+D) (h : Control D b H) :
    |beta N D l b - ∑ i ∈ range (D+1), urn N D l i * b i (atNode N D l)| ≤ H*D/N := by
  rw [beta,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (D+1), urn N D l i * (H*D/N) := by
      apply sum_le_sum
      intro i hi
      by_cases active : urn N D l i = 0
      · simp [active]
      have le := Nat.le_of_lt_succ (mem_range.mp hi)
      have u : node N (l-i) ∈ Set.Icc (0 : ℝ) 1 := by
        unfold node
        exact ⟨by positivity,(div_le_one (by positivity)).mpr
          (Nat.cast_le.mpr (support active).2)⟩
      rw [← mul_sub,abs_mul,abs_of_nonneg (urn_nn _ _ _ _)]
      apply mul_le_mul_of_nonneg_left _ (urn_nn _ _ _ _)
      rw [mul_div_assoc]
      exact (h.lip i le _ u _ (mesh_interval hN hl)).trans
        (mul_le_mul_of_nonneg_left (distance hN hl le active) h.nonneg)
    _ = _ := by rw [← sum_mul,urn_sum hl,one_mul]

theorem weight_cost (hN : 0 < N) (hl : l ≤ N+D) (h : Control D b H) :
    |(∑ i ∈ range (D+1), urn N D l i * b i (atNode N D l)) -
      diagonal D b (atNode N D l)| ≤ H*D*(D-1)/((N+D : ℕ) : ℝ) := by
  let x := atNode N D l
  let r := survival (N+D) D
  have c : ∀ i ∈ range (D+1),
      |urn N D l i * b i x - bern D i x * b i x| ≤
        (urn N D l i + bern D i x - 2*(r*urn N D l i))*H := by
    intro i hi
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    have f : r*urn N D l i ≤ urn N D l i :=
      mul_le_of_le_one_left (urn_nn _ _ _ _) (survival_one (by omega) D)
    have g : r*urn N D l i ≤ bern D i x := domination hN hl le
    rw [← sub_mul,abs_mul]
    have lim : |urn N D l i - bern D i x| ≤
        urn N D l i + bern D i x - 2*(r*urn N D l i) := by
      rw [abs_le]
      constructor <;> linarith
    exact (mul_le_mul_of_nonneg_left (h.bound i le _ (mesh_interval hN hl))
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right lim h.nonneg)
  rw [diagonal,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum c).trans
  rw [← sum_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,urn_sum hl,
    bern_sum,le_div_iff₀ (by positivity : (0 : ℝ) < ((N+D : ℕ) : ℝ))]
  have bound := collision (M := N+D) (D := D) (by omega) (by omega)
  unfold r
  linarith only [mul_le_mul_of_nonneg_left bound h.nonneg]

theorem estimate (hN : 0 < N) (hl : l ≤ N+D) (h : Control D b H) :
    |beta N D l b - diagonal D b (atNode N D l)| ≤
      H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) :=
  (abs_sub_le _ _ _).trans (add_le_add (mesh_cost hN hl h) (weight_cost hN hl h))

theorem positive (hN : 0 < N) (hl : l ≤ N+D) (h : Control D b H)
    (margin : H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) < diagonal D b (atNode N D l)) :
    0 < beta N D l b := by
  linarith only [margin,(abs_le.mp (estimate hN hl h)).1]

end
end SLC.Saturated.Averaging
