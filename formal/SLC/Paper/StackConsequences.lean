import SLC.Paper.SingleStart
import SLC.Lemma47
import SLC.Paper.IterationStack

/-!
# One signal for the fixed-horizon and reachable-edge constructions

Both reductions use one four-coordinate model. Each projected finite
family is chosen before the initial vector and the requested horizon.
-/

namespace SLC.StackConsequences

open Bellman FlowRows SignalBridge

abbrev Four := V ℚ 4

variable (M : Model ℚ 4) (μ : Four)

/-- The maximum path length is H−1 exactly at an output, over either field. -/
def Duration (T : Finset (Row M → ℚ)) (v : Four) (O : ℕ → Prop) (H : ℕ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Prop :=
  ∀ n : ℕ, (∃ z, PathFrom (PrescribedPath.System M T v μ 2 H K) z n) ↔
    n ≤ H ∧ (O H → n < H)

def Properties (T U : Finset (Row M → ℚ)) (L : ℕ) (v : Four) (O : ℕ → Prop) : Prop :=
  (∀ H, PrescribedPath.power M v μ 2 H ↔ O H) ∧
  (∀ H ≥ 2, Duration M μ T v O H ℚ ∧ Duration M μ T v O H ℝ) ∧
  SingleStart.Outcome (SingleStart.Live M U v μ 2 onZ L) O ∧
  SingleStart.Outcome (SingleStart.Live M U v μ 2 onQ L) O ∧
  SingleStart.Outcome (SingleStart.Live M U v μ 2 onR L) O

private theorem length {T : Finset (Row M → ℚ)} {v : Four} {O : ℕ → Prop}
    {H : ℕ} (hH : 2 ≤ H) (iff : PrescribedPath.power M v μ 2 H ↔ O H)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : PrescribedPath.Length M T v μ 2 H K) :
    Duration M μ T v O H K := by
  intro n
  rw [h n]
  split
  · have yes := iff.mp ‹_›
    simp only [yes,true_implies]
    omega
  · have no := mt iff.mpr ‹_›
    simp [no]

theorem combine (hμ : Prob μ) (C : ℕ) (hc : 0 < C) (δ : ℝ) (hd : 0 < δ) :
    ∃ T U : Finset (Row M → ℚ), ∀ v, Cube v →
      ∀ O, Encodes M v μ 2 O (C : ℝ) δ → Properties M μ T U (C+2) v O := by
  obtain ⟨T,time⟩ := PrescribedPath.both_fields M
  obtain ⟨U,rank⟩ := SingleStart.fourteen M
  refine ⟨T,U,fun v hv O enc => ?_⟩
  have cp : 0 < (C : ℝ) := by positivity
  have bigger : (C : ℝ) < ((C+2 : ℕ) : ℝ)^2 := by
    push_cast
    nlinarith
  have power (H : ℕ) : PrescribedPath.power M v μ 2 H ↔ O H := by
    have hp : 0 < g M v μ 2 H ↔ PrescribedPath.power M v μ 2 H := by
      rw [g,Rat.cast_pos,Signal.gap,sub_pos]
      rfl
    rw [← hp]
    exact ⟨fun h => Classical.byContradiction fun no => h.not_ge ((enc H).2 no),
      fun out => (show 0 < δ/(C : ℝ)^H by positivity).trans_le ((enc H).1 out)⟩
  refine ⟨power,fun H hH => ?_,rank v μ hv hμ _ _ _ (by omega) cp hd bigger O enc⟩
  obtain ⟨q,r⟩ := time v μ 2 H hv hμ hH
  exact ⟨length M μ hH (power H) ℚ q,length M μ hH (power H) ℝ r⟩

open StackCode

/-- Fix the transition table and output cutoff, leaving both input
stacks arbitrary. -/
theorem table {m B k : ℕ} (hb : m+1 < B) (P : Table m B) (hk : 1 ≤ k) (km : k ≤ m) :
    ∃ (N : Model ℚ 4) (a : Four) (L : ℕ) (T U : Finset (Row N → ℚ)),
      Prob a ∧ 2 ≤ L ∧ ∀ s : Stack m × Stack m,
        Cube (Iteration.start (PiecewiseMap.state B s)) ∧
        Properties N a T U L (Iteration.start (PiecewiseMap.state B s))
          (Iteration.output hb P k s) := by
  obtain ⟨N,a,C,hc,hp,hd,enc⟩ := Iteration.stack_signal hb P hk km
  obtain ⟨T,U,h⟩ := combine N a hp C hc _ (Rat.cast_pos.mpr hd)
  refine ⟨N,a,C+2,T,U,hp,by omega,fun s => ?_⟩
  obtain ⟨cube,signal⟩ := enc s
  exact ⟨cube,h _ cube _ signal⟩

end SLC.StackConsequences
