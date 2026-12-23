import SLC.Paper.RegularSignsPower
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# A common rational direction for the free perturbation

Use the direction vⱼ = ε^(L j), where L is the number of shifts. This
assigns a distinct exponent to every matrix entry. The first nonzero
coefficient of each resulting polynomial controls its sign near zero.
-/

namespace SLC.RegularSigns
open Finset

variable {I : Type} {L d : ℕ}

/-- A nonzero finite polynomial is nonzero for all sufficiently small
positive arguments, with an arbitrary injective indexing of its powers. -/
theorem avoids_zero (s : Finset I) (a : I → ℝ) (p : I → ℕ) (inj : Function.Injective p)
    (nz : ∃ i ∈ s, a i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∑ i ∈ s, a i * ε^(p i) ≠ 0 := by
  classical
  obtain ⟨k,hk,ak⟩ := nz
  obtain ⟨j,hj,minimal⟩ := exists_min_image (s.filter fun i => a i ≠ 0) p
    ⟨k,mem_filter.mpr ⟨hk,ak⟩⟩
  obtain ⟨js,aj⟩ := mem_filter.mp hj
  let C := (∑ i ∈ s.erase j, |a i|) + 1
  have cp : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  refine ⟨min 1 (|a j|/C), lt_min zero_lt_one (div_pos (abs_pos.mpr aj) cp),
    fun ε he small hzero => ?_⟩
  have one := lt_of_lt_of_le small (min_le_left _ _)
  have tiny := (lt_div_iff₀ cp).mp (lt_of_lt_of_le small (min_le_right _ _))
  have bd (i : I) (hi : i ∈ s.erase j) :
      |a i * ε^(p i)| ≤ |a i| * ε^(p j + 1) := by
    by_cases az : a i = 0
    · simp [az]
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have lt := lt_of_le_of_ne (minimal i (mem_filter.mpr ⟨mem,az⟩)) (fun eq => ne (inj eq).symm)
    rw [abs_mul,abs_of_pos (pow_pos he _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le one.le lt) (abs_nonneg _)
  have smaller : |∑ i ∈ s.erase j, a i * ε^(p i)| < |a j * ε^(p j)| := by
    calc
      _ ≤ ∑ i ∈ s.erase j, |a i * ε^(p i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s.erase j, |a i| * ε^(p j+1) := sum_le_sum bd
      _ ≤ C * ε^(p j+1) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_pos he _).le
      _ = (ε * C) * ε^(p j) := by rw [pow_succ]; ring
      _ < |a j * ε^(p j)| := by
        rw [abs_mul,abs_of_pos (pow_pos he _)]
        exact mul_lt_mul_of_pos_right tiny (pow_pos he _)
  rw [← add_sum_erase _ _ js] at hzero
  rw [eq_neg_of_add_eq_zero_right hzero,abs_neg] at smaller
  exact (lt_irrefl _ smaller)

theorem common_small (s : Finset I) (P : I → ℝ → Prop)
    (small : ∀ i ∈ s, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → P i ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ i ∈ s, P i ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ _ _ _ h => (notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨δ,hδ,h⟩ := small i (mem_insert_self _ _)
    obtain ⟨γ,hγ,g⟩ := ih fun j hj => small j (mem_insert_of_mem hj)
    refine ⟨min δ γ,lt_min hδ hγ,fun ε he ht j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact h _ he (ht.trans_le (min_le_left _ _))
    exact g _ he (ht.trans_le (min_le_right _ _)) j hj

def value (G : Fin L → Fin d → ℝ) (ε : ℝ) (v : Fin d → ℝ) :=
  ∑ i, ∑ j, G i j * ε^i.val * v j

private theorem powers_inj : Function.Injective
    (fun p : Fin L × Fin d => p.1.val + L * p.2.val) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  change i.val + L*j.val = i'.val + L*j'.val at eq
  rcases lt_trichotomy j.val j'.val with h|h|h
  · have le := Nat.mul_le_mul_left L (show j.val+1 ≤ j'.val from h)
    rw [Nat.mul_succ] at le
    omega
  · have he : j = j' := Fin.ext h
    subst j'
    have hi : i = i' := Fin.ext (Nat.add_right_cancel eq)
    rw [hi]
  have le := Nat.mul_le_mul_left L (show j'.val+1 ≤ j.val from h)
  rw [Nat.mul_succ] at le
  omega

/-- A single rational rate and a single rational vector work for every
nonzero row in the prescribed finite family. -/
theorem avoid_rows [Fintype I] (G : I → Fin L → Fin d → ℝ) (r : I → ℝ)
    (pos : ∀ i, 0 < r i) :
    ∃ ε : ℚ, ∃ v : Fin d → ℚ, 0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧
      ∀ i, (ε : ℝ) < r i ∧ (G i ≠ 0 → value (G i) ε (fun j => v j) ≠ 0) := by
  classical
  let P (i : I) (t : ℝ) := t < r i ∧
    (G i ≠ 0 → value (G i) t (fun j => t^(L*j.val)) ≠ 0)
  have small (i : I) (_ : i ∈ univ) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → P i ε := by
    by_cases gz : G i = 0
    · exact ⟨r i,pos i,fun _ _ lt => ⟨lt,fun ne => (ne gz).elim⟩⟩
    have nz : ∃ p : Fin L × Fin d, p ∈ univ ∧ G i p.1 p.2 ≠ 0 := by
      by_contra h
      exact gz (by funext k j; exact Classical.byContradiction fun e => h ⟨(k,j),mem_univ _,e⟩)
    obtain ⟨δ,hδ,h⟩ := avoids_zero univ (fun p => G i p.1 p.2) _ powers_inj nz
    refine ⟨min (r i) δ,lt_min (pos i) hδ,fun t ht lt =>
      ⟨lt.trans_le (min_le_left _ _),fun _ => ?_⟩⟩
    simpa only [value,Fintype.sum_prod_type,pow_add,mul_assoc] using h t ht
      (lt.trans_le (min_le_right _ _))
  obtain ⟨δ,hδ,h⟩ := common_small univ P small
  obtain ⟨ε,he,lt⟩ := exists_rat_btwn (lt_min zero_lt_one hδ)
  refine ⟨ε,fun j => ε^(L*j.val),he,lt.trans_le (min_le_left _ _),fun i => ?_⟩
  simpa only [P,Rat.cast_pow] using h ε he (lt.trans_le (min_le_right _ _)) i (mem_univ i)

end SLC.RegularSigns
