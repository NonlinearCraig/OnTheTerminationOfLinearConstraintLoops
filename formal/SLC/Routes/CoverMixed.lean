import SLC.Paper.RegularSignsMixed
import SLC.Paper.Farkas

/-!
# A mixed-row fixed point criterion

A divergent sum of slacks is enough in each strict row. The trajectories
need not be bounded, provided each target row has an upper bound along
the trajectory. The proof applies the field form of Farkas' lemma to
homogeneous diagonal rows with a positive scale variable.
-/

namespace SLC.OrbitCover

open Finset RegularSigns

variable {d r : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {J : Type} (A B : Fin r → (Fin d → K) →ₗ[K] K) (c : Fin r → K)
  (sel : J → Fin r)

private def sourceL : ((Fin d → K) × K) →ₗ[K] (Fin d → K) where
  toFun z := z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def scaleL : ((Fin d → K) × K) →ₗ[K] K where
  toFun z := z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def homog : Option (Fin r) → ((Fin d → K) × K) →ₗ[K] K
  | none => scaleL
  | some i => (A i + B i).comp sourceL - c i • scaleL

private noncomputable def force (K : Type) [Field K] : Option (Fin r) → K := by
  classical
  exact fun i => match i with
    | none => 1
    | some a => if a ∈ Set.range sel then 1 else 0

private theorem realize {z : (Fin d → K) × K}
    (h : ∀ i, force sel K i ≤ homog A B c i z) :
    ∃ y, Mixed A B c sel y y := by
  classical
  have hp : (0 : K) < z.2 := zero_lt_one.trans_le (h none)
  have row (i : Fin r) :
      (if i ∈ Set.range sel then (1 : K) else 0) ≤ A i z.1 + B i z.1 - c i * z.2 := h (some i)
  refine ⟨z.2⁻¹ • z.1,fun i => ?_,fun j => ?_⟩
  · rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add,
      ← div_eq_inv_mul,le_div_iff₀ hp]
    have e := row i
    split at e <;> linarith
  · rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_add,
      ← div_eq_inv_mul,lt_div_iff₀ hp]
    have e := row (sel j)
    rw [if_pos (Set.mem_range_self j)] at e
    linarith

private theorem divergent (f : Option (Fin r) → ℕ → K)
    (w : Option (Fin r) → K) (hw : ∀ i, 0 ≤ w i) (nn : ∀ i n, 0 ≤ f i n)
    (u : ℕ → K) (diff : ∀ n, ∑ i, w i * f i n = u (n+1) - u n)
    (upper : ∃ C, ∀ n, u n ≤ C) (i : Option (Fin r)) (hi : 0 < w i)
    (grow : ∀ M : K, ∃ n, M < ∑ t ∈ range n, f i t) : False := by
  obtain ⟨C,hC⟩ := upper
  obtain ⟨n,hn⟩ := grow ((C - u 0) / w i)
  have a : C - u 0 < w i * ∑ t ∈ range n, f i t := by
    rw [mul_comm]
    exact (div_lt_iff₀ hi).mp hn
  apply a.not_ge
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range n, (u (t+1) - u t) := by
      apply sum_le_sum
      intro t _
      rw [← diff]
      exact single_le_sum (f := fun j => w j * f j t)
        (fun j _ => mul_nonneg (hw j) (nn j t)) (mem_univ i)
    _ = u n - u 0 := sum_range_sub u n
    _ ≤ C - u 0 := sub_le_sub (hC n) le_rfl

/-- Farkas separation gives a telescoping identity. A positive weight
on a strict row contradicts its divergent cumulative slack. -/
theorem mixed_fixed_of_slacks [Archimedean K] (x : ℕ → Fin d → K)
    (run : ∀ n, Mixed A B c sel (x n) (x (n+1)))
    (upper : ∀ i, ∃ C, ∀ n, B i (x n) ≤ C)
    (div : ∀ j, ∀ M : K, ∃ n,
      M < ∑ t ∈ range n, slack A B c (x t) (x (t+1)) (sel j)) :
    ∃ y, Mixed A B c sel y y := by
  classical
  by_contra bad
  have infeasible : ¬∃ z, ∀ i, force sel K i ≤ homog A B c i z :=
    fun ⟨_,hz⟩ => bad (realize A B c sel hz)
  obtain ⟨w,hw,ann,pos⟩ := (Paper.farkas _ _).mp infeasible
  let f : Option (Fin r) → ℕ → K
    | none,_ => 1
    | some i,t => slack A B c (x t) (x (t+1)) i
  let b : Option (Fin r) → ℕ → K
    | none,_ => 0
    | some i,t => B i (x t)
  have nn (i) (n : ℕ) : 0 ≤ f i n := by
    cases i with
    | none => exact zero_le_one
    | some i => exact sub_nonneg.mpr ((run n).1 i)
  have ub (i) : ∃ C, ∀ n, b i n ≤ C := by
    cases i with
    | none => exact ⟨0,fun _ => le_rfl⟩
    | some i => exact upper i
  choose C cap using ub
  let u (n : ℕ) := ∑ i, w i * b i n
  have top : ∃ D, ∀ n, u n ≤ D :=
    ⟨∑ i, w i * C i, fun n => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (cap i n) (hw i)⟩
  have identity (n : ℕ) : ∑ i, w i * f i n = u (n+1) - u n := by
    have eq (i) : f i n = homog A B c i (x n,1) + (b i (n+1) - b i n) := by
      cases i with
      | none => exact (show (1 : K) = 1 + (0 - 0) by simp)
      | some i =>
        change A i (x n) + B i (x (n+1)) - c i =
          A i (x n) + B i (x n) - c i * 1 + (B i (x (n+1)) - B i (x n))
        ring
    simp only [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,ann,zero_add,u]
  have picked : ∃ i, 0 < w i * force sel K i := by
    by_contra no
    exact pos.not_ge (sum_nonpos fun i _ => le_of_not_gt fun p => no ⟨i,p⟩)
  obtain ⟨i,hi⟩ := picked
  cases i with
  | none =>
    have hw₀ : 0 < w none := by simpa [force] using hi
    apply divergent f w hw nn u identity top none hw₀
    intro M
    obtain ⟨n,hn⟩ := exists_nat_gt M
    exact ⟨n,by simpa [f] using hn⟩
  | some i =>
    by_cases hit : i ∈ Set.range sel
    · obtain ⟨j,rfl⟩ := hit
      have hz : 0 < w (some (sel j)) := by
        simpa [force,Set.mem_range_self] using hi
      exact divergent f w hw nn u identity top _ hz (div j)
    · simp [force,hit] at hi

end SLC.OrbitCover
