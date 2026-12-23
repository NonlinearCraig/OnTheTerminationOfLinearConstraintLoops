import SLC.Paper.TimedRowsCompile
import SLC.Paper.AffineThresholdScale

/-!
# Lemma 53 in the deterministic affine loop interface of Theorem 50

The conversion changes the guard convention from Lx+c ≤ 0 to c ≤ −Lx.
The very same integer matrices work over the rationals and reals.
-/

namespace SLC.TimedRows

open AffineThreshold

variable {C R : Type} [Fintype C]

def Form.linear (f : Form C) (K : Type) [Field K] : (C → K) →ₗ[K] K where
  toFun x := ∑ c, (f.coeff c : K)*x c
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Program.asLoop (P : Program C R) (K : Type) [Field K] : Loop K (C → K) R where
  G r := -(P.guard r).linear K
  b r := (P.guard r).offset
  F := {
    toFun := fun x c => (P.update c).linear K x
    map_add' := fun x y => funext fun c => map_add ((P.update c).linear K) x y
    map_smul' := fun a x => funext fun c => map_smul ((P.update c).linear K) a x }
  u c := (P.update c).offset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Program.asLoop_edge (P : Program C R) (x y : C → K) :
    (P.asLoop K).Edge x y ↔ P.Edge x y := by
  rw [Loop.edge_iff,Program.Edge,funext_iff]
  refine and_congr (forall_congr' fun r => ?_) Iff.rfl
  change ((P.guard r).offset : K) ≤ -((P.guard r).linear K x) ↔
    (P.guard r).linear K x + (P.guard r).offset ≤ 0
  constructor <;> intro h <;> linarith

namespace System

variable (S : System)

def loop (K : Type) [Field K] := S.compile.asLoop K

theorem loop_path (m : ℕ) :
    (S.loop K).Path m ↔ m ≤ S.k ∨ m = S.k+1 ∧ S.Feasible K := by
  rw [← S.compile_path]
  simp only [loop,Loop.Path,Path,Program.asLoop_edge]

theorem loop_time : (S.loop K).Time S.k ↔ ¬ S.Feasible K := by
  rw [Loop.Time,loop_path]
  simp

theorem loop_gap : (S.loop K).TimeGap S.k := by
  constructor
  · exact (S.loop_path _).mpr (Or.inl le_rfl)
  · intro p
    rcases (S.loop_path _).mp p with h|⟨h,_⟩ <;> omega

/-- Equations at prescribed times. Includes the boundary case of an
empty input or an input with no positive exponent. -/
theorem lemma53 :
    1 ≤ S.k ∧ (S.loop K).TimeGap S.k ∧
    (Runtime (S.loop K).Edge (S.k+1) ↔ S.Feasible K) ∧
    (Runtime (S.loop K).Edge S.k ↔ ¬S.Feasible K) := by
  refine ⟨S.k_pos,S.loop_gap,?_⟩
  have eq : (S.loop K).Edge = S.compile.Edge := by
    funext x y
    exact propext (S.compile.asLoop_edge x y)
  rw [eq]
  exact ⟨S.runtime_yes,S.runtime_no⟩

/-- Applying the scale construction directly suffices, since Lemma 53
already supplies the runtime promise. This adds just one variable. -/
theorem thresholds :
    ((S.loop K).Time S.k ↔ ¬ S.Feasible K) ∧ (S.loop K).TimeGap S.k ∧
    ((S.loop K).lift.Depth S.k ↔ ¬ S.Feasible K) ∧ (S.loop K).lift.DepthGap S.k := by
  have transfer := (S.loop K).lift_iff (columns K S.Col) S.k_pos
  exact ⟨S.loop_time,S.loop_gap,transfer.trans S.loop_time,
    (S.loop K).lift_gap (columns K S.Col) S.loop_gap⟩

end System

end SLC.TimedRows
