import SLC.Paper.Hull
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Basic

/-!
# Locally bounded layers in Proposition 63

Bound each phase at a single time and let its unit drop eliminate it on
all sufficiently late edges. This argument works directly over the
rationals as well as over the reals and on integer states.
-/
namespace SLC.Reachable

variable {X K : Type} (P : X → X → Prop) (S : Set X)

def layer : ℕ → Set X
  | 0 => S
  | k+1 => {y | ∃ x ∈ layer k, P x y}

def edges (x y : X) : Prop := (∃ t, x ∈ layer P S t) ∧ P x y

def boundedTime : Prop := ∃ N, ∀ t x, x ∈ layer P S t → t ≤ N

theorem layer_iff (t : ℕ) (x : X) :
    x ∈ layer P S t ↔ ∃ u : ℕ → X, u 0 ∈ S ∧ (∀ i < t, P (u i) (u (i+1))) ∧ u t = x := by
  induction t generalizing x with
  | zero =>
    exact ⟨fun h => ⟨fun _ => x,h,fun i hi => (Nat.not_lt_zero i hi).elim,rfl⟩,
      fun ⟨_,h,_,e⟩ => e ▸ h⟩
  | succ t ih =>
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨u,hu,run,rfl⟩ := (ih z).mp hz
      refine ⟨fun i => if i ≤ t then u i else x, by simpa using hu,?_,by simp⟩
      intro i hi
      by_cases lt : i < t
      · simp only [if_pos lt.le,if_pos (Nat.succ_le_of_lt lt)]
        exact run _ lt
      · have eq : i = t := by omega
        subst i
        simpa using e
    · rintro ⟨u,h,run,rfl⟩
      exact ⟨u t,(ih _).mpr ⟨u,h,fun i hi => run i (by omega),rfl⟩,run t (by omega)⟩

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- No compactness assumption or infinite branch extraction is required. -/
theorem uniform_bound {d : ℕ} (f : ℕ → X → K)
    (upper : ∀ j < d, ∀ t, ∃ B, ∀ x ∈ layer P S t, f j x ≤ B)
    (rank : ∀ x y, edges P S x y → ∃ i < d, 0 ≤ f i x ∧ ∀ j ≤ i, 1 ≤ f j x - f j y) :
    boundedTime P S := by
  have neg (j : ℕ) (hj : j ≤ d) :
      ∃ N, ∀ t ≥ N, ∀ x ∈ layer P S t, ∀ i < j, f i x < 0 := by
    induction j with
    | zero => exact ⟨0,fun _ _ _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ j ih =>
      obtain ⟨N,early⟩ := ih (by omega)
      obtain ⟨B,hB⟩ := upper j hj N
      have step (k : ℕ) : ∀ x ∈ layer P S (N+k), f j x + (k : K) ≤ B := by
        induction k with
        | zero => simpa using hB
        | succ k ih =>
          rintro y ⟨x,hx,e⟩
          obtain ⟨i,_,on,drop⟩ := rank x y ⟨⟨N+k,hx⟩,e⟩
          have le : j ≤ i := le_of_not_gt fun h => (early (N+k) (Nat.le_add_right _ _) x hx i h).not_ge on
          rw [Nat.cast_succ]
          linarith only [ih x hx,drop j le]
      obtain ⟨m,hm⟩ := exists_nat_gt B
      refine ⟨N+m,fun t ht x hx i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact early _ (by omega) _ hx _ lt
      · have hmt : (m : K) ≤ ((t-N : ℕ) : K) := by exact_mod_cast (show m ≤ t-N by omega)
        have u := step (t-N)
        rw [Nat.add_sub_of_le (by omega : N ≤ t)] at u
        linarith only [u x hx,hmt,hm]
  obtain ⟨N,late⟩ := neg d le_rfl
  refine ⟨N,?_⟩
  rintro (_|k) y h
  · exact Nat.zero_le _
  obtain ⟨x,hx,e⟩ := h
  obtain ⟨i,lt,on,_⟩ := rank x y ⟨⟨k,hx⟩,e⟩
  exact Nat.succ_le_of_lt (lt_of_not_ge fun le => (late k le x hx i lt).not_ge on)

theorem finite_layers (init : S.Finite) (next : ∀ x, {y | P x y}.Finite)
    (t : ℕ) : (layer P S t).Finite := by
  induction t with
  | zero => exact init
  | succ t ih =>
    apply (ih.biUnion (fun x _ => next x)).subset
    rintro y ⟨x,hx,e⟩
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,e⟩⟩

theorem finite_edges (finite : ∀ t, (layer P S t).Finite) (h : boundedTime P S) :
    {z : X × X | edges P S z.1 z.2}.Finite := by
  obtain ⟨N,ub⟩ := h
  have range : {t : ℕ | t ≤ N}.Finite :=
    (Finset.range (N+1)).finite_toSet.subset fun t ht =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
  have all := range.biUnion (fun t _ => finite t)
  apply (all.biUnion (fun x _ => all.image (fun y => (x,y)))).subset
  rintro ⟨x,y⟩ ⟨⟨t,hx⟩,e⟩
  have hy : y ∈ layer P S (t+1) := ⟨x,hx,e⟩
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
    ⟨Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ub _ _ hx,hx⟩⟩,
      y,Set.mem_iUnion.mpr ⟨t+1,Set.mem_iUnion.mpr ⟨ub _ _ hy,hy⟩⟩,rfl⟩⟩

end SLC.Reachable
