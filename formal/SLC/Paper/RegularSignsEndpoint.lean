import SLC.Paper.RegularSignsEigen

/-!
# Endpoint growth gives a nonnegative path starting at zero

The finite window constraints give a uniform bound on the ratio of
successive masses unless there is a length D+1 path from zero with
positive first successor. Reversing the window treats the zero-rate
endpoint by the same alternative.
-/

namespace SLC.RegularSigns.Rate
open Finset Polynomial

variable {I X : Type} [Fintype I] [AddCommGroup X] [Module ℝ X]

private theorem ratio_bound (A : I → X →ₗ[ℝ] ℝ) (s t : X →ₗ[ℝ] ℝ)
    (no : ¬ ∃ z, (∀ i, 0 ≤ A i z) ∧ s z ≤ 0 ∧ 1 ≤ t z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (∀ i, 0 ≤ A i z) → 0 ≤ s z → t z ≤ C * s z := by
  let M : Unit ⊕ Unit ⊕ I → X →ₗ[ℝ] ℝ :=
    Sum.elim (fun _ => t) (Sum.elim (fun _ => -s) A)
  let b : Unit ⊕ Unit ⊕ I → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have bad : ¬ ∃ z, ∀ i, b i ≤ M i z := by
    rintro ⟨z,hz⟩
    exact no ⟨z,fun i => hz (.inr (.inr i)),neg_nonneg.mp (hz (.inr (.inl ()))),hz (.inl ())⟩
  obtain ⟨w,nn,eq,pos⟩ := (SLC.Paper.farkas M b).mp bad
  let u := w (.inl ())
  let v := w (.inr (.inl ()))
  have hu : 0 < u := by simpa [Fintype.sum_sum_type,u,b] using pos
  have hv : 0 ≤ v := nn _
  refine ⟨v/u + 1,add_pos_of_nonneg_of_pos (div_nonneg hv hu.le) zero_lt_one,
    fun z hz hs => ?_⟩
  have sum : 0 ≤ ∑ i, w (.inr (.inr i)) * A i z :=
    sum_nonneg fun i _ => mul_nonneg (nn _) (hz i)
  have cancel : u * t z + (v * -s z + ∑ i, w (.inr (.inr i)) * A i z) = 0 := by
    simpa [u,v,M,Fintype.sum_sum_type] using eq z
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show v/u ≤ v/u+1 from le_add_of_nonneg_right zero_le_one) hs)
  apply (mul_le_mul_iff_of_pos_left hu).mp
  rw [← mul_assoc,mul_div_cancel₀ _ hu.ne']
  linarith only [cancel,sum]

variable {D : ℕ} {U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ}

def Window (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) (z : ℕ → Fin D → ℝ) :=
  (∀ t ≤ D, Feasible U V (z t) (z (t+1))) ∧ ∀ t ≤ D+1, ∀ j, 0 ≤ z t j

def FromZero (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) :=
  ∃ z : ℕ → Fin D → ℝ, Window U V z ∧ z 0 = 0 ∧ 1 ≤ mass D (z 1)

private def atTime (n : ℕ) : (ℕ → Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun z := z n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def proj (j : Fin D) : (Fin D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem window_bound (no : ¬ FromZero U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, Window U V z → mass D (z 1) ≤ C * mass D (z 0) := by
  let A : (Fin (D+1) × I) ⊕ (Fin (D+2) × Fin D) →
      (ℕ → Fin D → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun p => (U p.2).comp (atTime p.1.val) +
        (V p.2).comp (atTime (p.1.val+1)))
      (fun p => (proj p.2).comp (atTime p.1.val))
  have rows (z : ℕ → Fin D → ℝ) : (∀ i, 0 ≤ A i z) ↔ Window U V z := by
    constructor
    · intro h
      exact ⟨fun t ht i => h (.inl (⟨t,Nat.lt_succ_of_le ht⟩,i)),
        fun t ht j => h (.inr (⟨t,Nat.lt_succ_of_le ht⟩,j))⟩
    rintro ⟨e,nn⟩ (⟨t,i⟩|⟨t,j⟩)
    · exact e _ (Nat.le_of_lt_succ t.isLt) i
    exact nn _ (Nat.le_of_lt_succ t.isLt) j
  have bad : ¬ ∃ z, (∀ i, 0 ≤ A i z) ∧ mass D (z 0) ≤ 0 ∧ 1 ≤ mass D (z 1) := by
    rintro ⟨z,hz,zero,one⟩
    have w := (rows z).mp hz
    have nn := w.2 0 (Nat.zero_le _)
    exact no ⟨z,w,funext fun j => le_antisymm ((component_le nn j).trans zero) (nn j),one⟩
  obtain ⟨C,hC,b⟩ := ratio_bound A ((mass D).comp (atTime 0)) ((mass D).comp (atTime 1)) bad
  exact ⟨C,hC,fun z h => b z ((rows z).mpr h) (mass_nonneg (h.2 0 (Nat.zero_le _)))⟩

variable {x : ℕ → Fin D → ℝ}

theorem high_from_zero (run : ∀ n, Feasible U V (x n) (x (n+1))) (nn : ∀ n j, 0 ≤ x n j)
    (high : ∀ s, 0 < s → ¬ Bound (fun n => mass D (x n)) s) : FromZero U V := by
  by_contra no
  obtain ⟨C,hC,b⟩ := window_bound no
  apply high C hC
  refine ⟨mass D (x 0),mass_nonneg (nn 0),fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have w : Window U V (fun i => x (n+i)) := ⟨fun i _ => run _,fun i _ => nn _⟩
    rw [pow_succ',mul_left_comm]
    exact (b _ w).trans (mul_le_mul_of_nonneg_left ih hC.le)

theorem low_from_zero (run : ∀ n, Feasible U V (x n) (x (n+1))) (nn : ∀ n j, 0 ≤ x n j)
    (often : ∀ N, ∃ n ≥ N, 0 < mass D (x n))
    (low : ∀ s, 0 < s → Bound (fun n => mass D (x n)) s) : FromZero V U := by
  by_contra no
  obtain ⟨C,hC,b⟩ := window_bound no
  obtain ⟨N,hN,pos⟩ := often D
  have lower (n : ℕ) (hn : N ≤ n) : C⁻¹ * mass D (x n) ≤ mass D (x (n+1)) := by
    let z (i : ℕ) := x (n+1-i)
    have w : Window V U z := by
      refine ⟨fun t ht i => ?_,fun t _ => nn _⟩
      unfold z
      rw [add_comm,show n+1-(t+1) = n-t by omega,show n+1-t = n-t+1 by omega]
      exact run _ _
    apply (inv_mul_le_iff₀ hC).mpr
    simpa only [z,Nat.add_sub_cancel,Nat.sub_zero] using b z w
  have cp := inv_pos.mpr hC
  obtain ⟨δ,hδ,L,hL⟩ := ratio_margin (H := fun n => mass D (x n)) cp N pos lower
  obtain ⟨B,_,hb⟩ := low _ (half_pos cp)
  have small : Minor C⁻¹ 0 (fun n => mass D (x n)) := by
    apply Minor.of_bound (half_pos cp) (.inl (half_lt_self cp) : Earlier (C⁻¹/2) 0 C⁻¹ 0) B 0
    intro n _
    rw [abs_of_nonneg (mass_nonneg (nn n)),monomial,pow_zero,mul_one]
    exact hb _
  obtain ⟨M,hM⟩ := small _ (half_pos hδ)
  let n := L + M + 1
  have eq := (hL n (by unfold n; omega)).trans
    ((le_abs_self _).trans (hM n (by unfold n; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (monomial_pos cp 0 (by unfold n; omega : 0 < n))).not_ge eq

end SLC.RegularSigns.Rate
