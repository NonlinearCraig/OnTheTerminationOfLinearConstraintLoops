import SLC.Paper.DualMatrix
import SLC.Paper.ChainLattice

/-!
# Central slacks and extension of integer paths (Lemma 33)

Membership in J uses the polynomial kernel of Proposition 18, given in
coefficient form. The argument gives uniform integer bounds D and U from
any choice of one witness per supported row. The bit lengths of those
witnesses are a separate question.

For part (b) a single time-dependent right hand side can repair all
deficient rows at once. Its entries are the positive deficits outside J.
-/

namespace SLC.Slacks
open Finset Chain Dual

variable {n : ℕ} {I : Type} [Fintype I]
  (A B : I → (Fin n → ℚ) →ₗ[ℚ] ℚ) (c : I → ℚ)

/-- The union of supports over all finite degrees. -/
def Supported (i : I) : Prop :=
  ∃ (d : ℕ) (u : ℕ → I → ℚ), Kernel A B d u ∧ ∃ b ≤ d, 0 < u b i

def slack (x : ℕ → Fin n → ℚ) (t : ℕ) (i : I) : ℚ :=
  A i (x t) + B i (x (t+1)) - c i

/-- We align one positive multiplier with the edge under inspection. -/
theorem window {u : ℕ → I → ℚ} {d b : ℕ} {i : I}
    (h : Kernel A B d u) (hb : b ≤ d) (hi : 0 < u b i)
    (x : ℕ → Fin n → ℚ) (hx : ∀ j ≤ d, Edge A B c (x j) (x (j+1))) :
    slack A B c x b i ≤ (-(∑ j ∈ range (d+1), ∑ k, u j k * c k)) / u b i := by
  have nn (j : ℕ) (hj : j ∈ range (d+1)) (k : I) : 0 ≤ u j k * slack A B c x j k := by
    have le := Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_nonneg (h.1 j le k) (sub_nonneg.mpr (hx j le k))
  have hbr := mem_range.mpr (Nat.lt_succ_of_le hb)
  apply (le_div_iff₀ hi).mpr
  rw [mul_comm]
  calc
    _ ≤ ∑ k, u b k * slack A B c x b k :=
      single_le_sum (fun k _ => nn b hbr k) (mem_univ i)
    _ ≤ ∑ j ∈ range (d+1), ∑ k, u j k * slack A B c x j k :=
      single_le_sum (fun j hj => sum_nonneg (fun k _ => nn j hj k)) hbr
    _ = _ := by simp only [slack,mul_sub,sum_sub_distrib,h.cancel x,zero_sub]

private theorem one_row (i : I) :
    ∃ D U : ℕ, Supported A B i → ∀ (x : ℕ → Fin n → ℚ) (l : ℕ),
      (∀ t < l, Edge A B c (x t) (x (t+1))) →
      ∀ t, D ≤ t → t+D < l → slack A B c x t i ≤ (U : ℚ) := by
  by_cases hs : Supported A B i
  · obtain ⟨d,u,h,b,hb,hi⟩ := hs
    obtain ⟨U,hU⟩ := exists_nat_gt ((-(∑ j ∈ range (d+1), ∑ k, u j k * c k)) / u b i)
    refine ⟨d,U,fun _ x l path t lo up => ?_⟩
    have w := window A B c h hb hi (fun j => x (t-b+j))
      (fun j hj => by simpa only [← Nat.add_assoc] using path (t-b+j) (by omega))
    simpa only [slack,← Nat.add_assoc,Nat.sub_add_cancel (hb.trans lo)] using w.trans hU.le
  · exact ⟨0,0,fun h => (hs h).elim⟩

/-- The same two bounds work for all lengths and all rational paths,
in particular for the embeddings of all integer paths. -/
theorem central :
    ∃ D U : ℕ, ∀ (x : ℕ → Fin n → ℚ) (l : ℕ),
      (∀ t < l, Edge A B c (x t) (x (t+1))) →
      ∀ t, D ≤ t → t+D < l → ∀ i, Supported A B i →
        0 ≤ slack A B c x t i ∧ slack A B c x t i ≤ (U : ℚ) := by
  classical
  choose d u h using one_row A B c
  refine ⟨∑ i, d i,∑ i, u i,fun x l hx t lo up i hi => ?_⟩
  have hd : d i ≤ ∑ j, d j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hu : u i ≤ ∑ j, u j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨sub_nonneg.mpr (hx t (by omega) i),
    (h i hi x l hx t (hd.trans lo) (by omega)).trans (by exact_mod_cast hu)⟩

/-- Extend a length-l integer path on J to a length-l integer path on
all the rows. The initial state is free, as in the manuscript. -/
theorem extend_integer (l : ℕ) (x : ℕ → Vec n)
    (hx : ∀ t < l, ∀ i, Supported A B i →
      c i ≤ A i (castVec (x t)) + B i (castVec (x (t+1)))) :
    ∃ z : ℕ → Vec n, ∀ t < l, Edge A B c (castVec (z t)) (castVec (z (t+1))) := by
  cases l with
  | zero => exact ⟨x,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ d =>
    let rhs (t : ℕ) (i : I) :=
      max (0 : ℚ) (c i - (A i (castVec (x t)) + B i (castVec (x (t+1)))))
    have correct : ∃ y : ℕ → Fin n → ℚ,
        ∀ t ≤ d, ∀ i, rhs t i ≤ A i (y t) + B i (y (t+1)) := by
      by_contra bad
      obtain ⟨u,h,pos⟩ := (block_alternative A B rhs d).mp bad
      apply pos.not_ge
      refine sum_nonpos fun t ht => sum_nonpos fun i _ => ?_
      have le := Nat.le_of_lt_succ (mem_range.mp ht)
      rcases (h.1 t le i).eq_or_lt with zero|gt
      · rw [← zero,zero_mul]
      · have ok := hx t (mem_range.mp ht) i ⟨d,u,h,t,le,gt⟩
        simp only [rhs,max_eq_left (sub_nonpos.mpr ok),mul_zero,le_refl]
    obtain ⟨y,hy⟩ := correct
    obtain ⟨m,v,hm,hv⟩ := clear_path y (d+1)
    have big : (1 : ℚ) ≤ m := by exact_mod_cast hm
    refine ⟨fun t => x t + v t,fun t ht i => ?_⟩
    have a := hy t (Nat.le_of_lt_succ ht) i
    have b := (le_max_right _ _).trans a
    have nn := (le_max_left _ _).trans a
    have large := mul_le_mul_of_nonneg_right big nn
    rw [one_mul] at large
    rw [castVec_add,castVec_add,hv _ ht.le,hv _ ht,map_add,map_add,map_smul,
      map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [b,large]

end SLC.Slacks
