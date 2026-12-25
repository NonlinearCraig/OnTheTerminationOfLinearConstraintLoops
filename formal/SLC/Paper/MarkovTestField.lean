import SLC.Paper.MarkovTestRows
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators

/-!
# Scalar extension of rational deterministic thresholds

The orbit data extend coordinatewise. The forward transfer of a time
bound uses the rational Farkas coefficients, and the reverse transfer
uses a rational path.
-/

namespace SLC.Markov
open AffineThreshold Matrix

noncomputable section
variable {n m : ℕ} (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (P : Loop ℚ (Fin n → ℚ) (Fin m))

def castLoop : Loop K (Fin n → K) (Fin m) where
  G i := Chain.row (fun j => (P.G i (Pi.single j 1) : K))
  b i := P.b i
  F :=
    { toFun := fun x i => ∑ j, (P.F (Pi.single j 1) i : K) * x j
      map_add' := by
        intro x y
        funext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  u i := P.u i

private theorem unit_sum (x : Fin n → ℚ) :
    ∑ i, x i • (Pi.single i 1 : Fin n → ℚ) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

theorem castLoop_guard (i : Fin m) (x : Fin n → ℚ) :
    (castLoop K P).G i (fun j => (x j : K)) = (P.G i x : K) := by
  have e := congrArg (P.G i) (unit_sum x)
  simp only [map_sum, map_smul, smul_eq_mul] at e
  rw [← e]
  simp [castLoop, Chain.row_apply, mul_comm]

theorem castLoop_update (x : Fin n → ℚ) (i : Fin n) :
    (castLoop K P).F (fun j => (x j : K)) i = (P.F x i : K) := by
  have e := congrFun (congrArg P.F (unit_sum x)) i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  change ∑ j, (P.F (Pi.single j 1) i : K) * x j = _
  rw [← e]
  simp [mul_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem up_unit (j : Fin n) :
    (fun i => (((Pi.single j 1 : Fin n → ℚ) i : ℚ) : K)) = Pi.single j 1 := by
  funext i
  simp [Pi.single_apply, apply_ite Rat.cast]

private theorem cast_M (i j : Fin (n+1)) :
    M (castLoop K P) i j = ((M P i j : ℚ) : K) := by
  refine Fin.lastCases ?_ (fun s => ?_) i
  · cases j using Fin.lastCases <;> simp [M]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [M, castLoop]
    · simp only [M, Matrix.of_apply, Fin.snoc_castSucc]
      have e := castLoop_update K P (Pi.single l 1) s
      simpa only [up_unit] using e

private theorem cast_W (i : Fin m) (j : Fin (n+1)) :
    W (castLoop K P) i j = ((W P i j : ℚ) : K) := by
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp [W, castLoop]
  · simp only [W, Fin.snoc_castSucc]
    have e := castLoop_guard K P i (Pi.single l 1)
    simpa only [up_unit] using e

theorem cast_trows (j : ℕ) (i : Fin m) (l : Fin (n+1)) :
    trows (castLoop K P) 1 1 j i l = ((trows P 1 1 j i l : ℚ) : K) := by
  induction j generalizing l with
  | zero => simp [trows, cast_W]
  | succ j ih =>
    simp only [trows_succ, one_smul, mulVec, dotProduct, transpose_apply, cast_M, ih,
      Rat.cast_sum, Rat.cast_mul]

theorem time_castLoop (k : ℕ) : (castLoop K P).Time k ↔ P.Time k := by
  constructor
  · rintro h ⟨x, walk⟩
    refine h ⟨fun j l => (x j l : K), fun j hj => ?_⟩
    obtain ⟨g, f⟩ := (P.edge_iff _ _).mp (walk j hj)
    simp only [Loop.edge_iff, f]
    refine ⟨fun i => ?_, ?_⟩
    · rw [castLoop_guard]
      exact Rat.cast_le.mpr (g i)
    · funext i
      rw [Pi.add_apply, Pi.add_apply, castLoop_update, Rat.cast_add]
      rfl
  · rw [time_weights _ 1 1 zero_lt_one zero_lt_one, time_weights _ 1 1 zero_lt_one zero_lt_one]
    rintro ⟨w, nn, eq⟩
    refine ⟨fun i => w i, fun i => Rat.cast_nonneg.mpr (nn i), ?_⟩
    funext l
    have tar : (target n l : K) = ((target n l : ℚ) : K) := by
      cases l using Fin.lastCases <;> simp [target]
    rw [tar, ← eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cast_trows, Rat.cast_sum, Rat.cast_mul]

end
end SLC.Markov
