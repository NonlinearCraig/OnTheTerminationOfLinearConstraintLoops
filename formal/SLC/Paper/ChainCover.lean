import SLC.Paper.Chain
import SLC.Paper.SignsComplete

/-!
# Finite covers and displacement chains

Theorem 19. A ranking of depth d covers the endpoints of all nonempty
paths with its d components. In the opposite direction, Lemma 20 reduces
a displacement chain of parameter 3^k to two displacements on which
all k gradients have the required sign pattern. A point far enough on
the resulting ray defeats all k candidate ranking functions at once.
-/

namespace SLC.Chain

open Finset SLC.Paper.Signs
open SLC.Budgets (Walk)

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]
  {A B : I → X →ₗ[K] K} {c : I → K} {a : ℕ → X →ₗ[K] K} {b : ℕ → K}
  {R : X → X → Prop} {d k : ℕ} {x : X} {y : ℕ → X}

/-- Each edge is ranked by at least one of the first k affine forms. -/
def OneStep (R : X → X → Prop) (k : ℕ) (a : ℕ → X →ₗ[K] K) (b : ℕ → K) : Prop :=
  ∀ x z, R x z → ∃ i < k, 0 ≤ a i x + b i ∧ 1 ≤ a i x - a i z

/-- An LRF-DTI. The path has an initial edge and a possibly empty suffix. -/
def AllPaths (R : X → X → Prop) (k : ℕ) (a : ℕ → X →ₗ[K] K) (b : ℕ → K) : Prop :=
  ∀ x y z, R x y → Walk R y z → ∃ i < k, 0 ≤ a i x + b i ∧ 1 ≤ a i x - a i z

omit [IsStrictOrderedRing K] in
theorem AllPaths.oneStep (h : AllPaths R k a b) : OneStep R k a b :=
  fun x z e => h x z z e (.nil z)

private def Descends (d : ℕ) (a : ℕ → X →ₗ[K] K) (b : ℕ → K) (x y : X) : Prop :=
  ∃ i < d, 0 ≤ a i x + b i ∧ ∀ j ≤ i, 1 ≤ a j x - a j y

private theorem Descends.append {u v w : X}
    (s : Descends d a b u v) (t : Descends d a b v w) : Descends d a b u w := by
  obtain ⟨i,hᵢ,p,δ⟩ := s
  obtain ⟨j,hⱼ,q,ε⟩ := t
  rcases le_total i j with hij | hji
  · exact ⟨i,hᵢ,p,fun l hl => by linarith only [δ _ hl, ε _ (hl.trans hij)]⟩
  · exact ⟨j,hⱼ,by linarith only [q, δ _ hji],
      fun l hl => by linarith only [δ _ (hl.trans hji), ε _ hl]⟩

/-- Theorem 19 (ii) implies (iii), over the component field itself. -/
theorem Rank.allPaths (h : Rank R d a b) : AllPaths R d a b := by
  have single (u v : X) (e : R u v) : Descends d a b u v := by
    obtain ⟨i,hi,on,_,drop⟩ := h u v e
    exact ⟨i,hi,on,drop⟩
  intro u v w e walk
  have extend {r s : X} (p : Descends d a b u r) (q : Walk R r s) :
      Descends d a b u s := by
    induction q with
    | nil => exact p
    | cons edge _ ih => exact ih (p.append (single _ _ edge))
  obtain ⟨i,hi,on,drop⟩ := extend (single _ _ e) walk
  exact ⟨i,hi,on,drop i le_rfl⟩

/-- Take nonnegative linear combinations of successive chain blocks.
The exceptional block has coefficient one, so the right side stays c. -/
theorem Segment.filter {m : ℕ} (hm : 2 ≤ m) (h : Segment A B c (3*m-3) x y)
    (u : Fin (2*m-1) → K) (hu : u ⟨0,by omega⟩ = 1) (nn : ∀ j, 0 ≤ u j) :
    ∃ z, Segment A B c (m-1) z (fun i => ∑ j, u j • y (i+j.val)) := by
  let src (j : ℕ) : X := Nat.casesOn j x y
  let zero : Fin (2*m-1) := ⟨0,by omega⟩
  refine ⟨∑ j, u j • src j.val, ?_, ?_⟩
  · intro i
    simp only [map_sum, map_smul, smul_eq_mul, Nat.zero_add, ← sum_add_distrib]
    have eq : c i = ∑ j : Fin (2*m-1), if j = zero then c i else 0 := by
      simp only [sum_ite_eq', mem_univ, if_true]
    refine eq.trans_le (sum_le_sum ?_)
    intro j _
    rw [← mul_add, ← mul_add]
    split
    next hzero =>
      subst j
      rw [show u zero = 1 from hu, one_mul]
      exact h.first i
    next hne =>
      obtain ⟨j,hj⟩ := j
      cases j with
      | zero => exact (hne rfl).elim
      | succ j => exact mul_nonneg (nn _) (h.later j (by omega) i)
  · intro l hl i
    simp only [map_sum, map_smul, smul_eq_mul, ← sum_add_distrib]
    refine sum_nonneg fun j _ => ?_
    rw [← mul_add, ← mul_add, show l+1+j.val = l+j.val+1 by omega]
    exact mul_nonneg (nn _) (h.later (l+j.val) (by omega) i)

private theorem reduce_all (a : ℕ → X →ₗ[K] K) (k n : ℕ)
    (h : Segment A B c (3^k) x y)
    (ok : ∀ i < n, Signed (3^k+1) (fun j => a i (y j))) :
    ∃ z v, Segment A B c 1 z v ∧ ∀ i < n+k, Signed 2 (fun j => a i (v j)) := by
  induction k generalizing n x y with
  | zero => exact ⟨x,y,h,ok⟩
  | succ k ih =>
    let m := 3^k + 1
    have hm : 2 ≤ m := Nat.succ_le_succ (Nat.pow_pos (by decide))
    have eq : 3^(k+1) = 3*m-3 := by dsimp [m]; rw [pow_succ]; omega
    have ht : 3^(k+1)+1 = 3*m-2 := by omega
    rw [eq] at h
    rw [ht] at ok
    obtain ⟨u,hu,nn,good⟩ := SLC.Paper.Signs.filter m hm (fun j => a n (y j))
    obtain ⟨z,hz⟩ := h.filter hm u hu nn
    let v := fun i => ∑ j, u j • y (i+j.val)
    have g (i : ℕ) (hi : i < n + 1) : Signed m (fun j => a i (v j)) := by
      simp only [v,map_sum,map_smul,smul_eq_mul]
      by_cases hin : i = n
      · subst i; exact good
      · exact (ok i (by omega)).filter hm u hu nn
    rw [show n+(k+1) = n+1+k by omega]
    exact ih (x := z) (y := v) (n+1) hz g

private theorem two_signs {s : ℕ → K} (h : Signed 2 s) :
    s 0 < 0 ∨ (0 ≤ s 0 ∧ 0 ≤ s 1) := by
  obtain ⟨σ,hσ,p,_,pos,zero⟩ := h
  by_cases hp : p = 0
  · exact .inr ⟨(zero 0 (by omega) (by decide)).ge,
      (zero 1 (by omega) (by decide)).ge⟩
  have h₀ := pos 0 (by omega)
  rcases hσ with rfl|rfl
  · rw [one_mul] at h₀
    refine .inr ⟨h₀.le,?_⟩
    by_cases hp1 : 1 < p
    · simpa only [one_mul] using (pos 1 hp1).le
    · exact (zero 1 (by omega) (by decide)).ge
  · rw [neg_one_mul] at h₀
    exact .inl (neg_pos.mp h₀)

/-- Theorem 19, quantitative obstruction. No restriction on the covering
coefficients other than their belonging to the same field is required. -/
theorem OneStep.no_chain (h : OneStep (Edge A B c) k a b) :
    ¬ Displacements A B c (3^k) := by
  intro hchain
  obtain ⟨u,v,chain⟩ := displacements_iff.mp hchain
  obtain ⟨x,y,s,signs⟩ := reduce_all a k 0 chain (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  rw [Nat.zero_add] at signs
  let bound (i : ℕ) := max 0 ((a i x + b i + 1) / (-a i (y 0)))
  let t := ∑ i ∈ range k, bound i
  have nn (i : ℕ) (_ : i ∈ range k) : 0 ≤ bound i := le_max_left _ _
  have ht : 0 ≤ t := sum_nonneg nn
  obtain ⟨i,hi,on,drop⟩ := h _ _ (s.ray (Nat.zero_lt_one) ht)
  simp only [map_add,map_smul,smul_eq_mul] at on drop
  rcases two_signs (signs i hi) with neg | ⟨l,r⟩
  · have est : (a i x + b i + 1) / (-a i (y 0)) ≤ t :=
      (le_max_right _ _).trans (single_le_sum nn (mem_range.mpr hi))
    have strict := (div_le_iff₀ (neg_pos.mpr neg)).mp est
    linarith only [strict,on]
  · linarith only [l,mul_nonneg ht r,drop]

end SLC.Chain
