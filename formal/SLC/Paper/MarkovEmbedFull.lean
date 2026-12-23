import SLC.Paper.MarkovEmbedDepthBits
import SLC.Paper.MarkovTestReal
import SLC.Paper.MarkovTestRealDepth

/-!
# Theorem 51 for rational data over both fields

The two maps from loops produce rational matrices with a common explicit
polynomial bound on bit widths. The converse maps take any input, even if
the stochasticity or pair promises fail. The result states decision
equivalence and size bounds, without a computation-time model.
-/

namespace SLC.MarkovEmbed

open Markov AffineThreshold Transfer

variable {n m k d l N : ℕ}

/-- Interpret the same rational entries with real convex weights. -/
def Instance.realHit (L : Instance d l) (N : ℕ) : Prop :=
  Hit (realMatrix L.P) (up L.p) L.a L.c N

theorem Instance.realHit_iff (L : Instance d l) (N : ℕ) :
    L.realHit N ↔ L.hit N :=
  (hit_real L.P L.p L.a L.c N).symm

/-- Promised Markov decision instances in the two interpretations. -/
structure Corresponds (L : Instance d l) (N : ℕ) (overQ overR : Prop) : Prop where
  promises : L.valid
  positive_horizon : 1 ≤ N
  rational : overQ ↔ L.hit N
  real : overR ↔ L.realHit N

/-- The converse uses a static register and a transposed update. -/
structure Thresholds (L : Instance d l) (N : ℕ) : Prop where
  timeQ : L.hit N ↔ (loop L.P L.p L.a L.c N).Time N
  depthQ : L.hit N ↔ ((loop L.P L.p L.a L.c N).toDepth N).Depth N
  timeR : L.realHit N ↔ (loop (realMatrix L.P) (up L.p) L.a L.c N).Time N
  depthR : L.realHit N ↔ ((loop (realMatrix L.P) (up L.p) L.a L.c N).toDepth N).Depth N

/-- Each magnitude and denominator uses at most s bits. An index in
Fin d uses at most d bits. The binary horizon uses at most u bits. -/
structure OutputBounds (L : Instance d l) (N s u : ℕ) : Prop where
  entries : L.fitsBits s
  pairs : ∀ i, (L.a i).val < 2 ^ d ∧ (L.c i).val < 2 ^ d
  binary_horizon : N < 2 ^ u

theorem threshold_tests (L : Instance d l) (hN : 1 ≤ N) : Thresholds L N := by
  obtain ⟨tq,dq,_⟩ := hit_thresholds L.P L.p L.a L.c N hN
  obtain ⟨tr,dr,_⟩ := hit_thresholds (realMatrix L.P) (up L.p) L.a L.c N hN
  exact ⟨tq,dq,tr,dr⟩

variable (P : Loop ℚ (Fin n → ℚ) (Fin m))

theorem time_test (hk : 1 ≤ k) :
    Corresponds (toOrbit P) (horizon m k) (P.Time k) ((castLoop ℝ P).Time k) :=
  ⟨toOrbit_valid P,horizon_pos _ _,time_iff_hit P hk,
    (time_castLoop ℝ P k).trans ((time_iff_hit P hk).trans (Instance.realHit_iff _ _).symm)⟩

theorem depth_test (hk : 1 ≤ k) :
    Corresponds (depthOrbit P k) (horizon (m+4) k) (P.Depth k) ((castLoop ℝ P).Depth k) :=
  ⟨depthOrbit_valid P k,horizon_pos _ _,depth_iff_hit P hk,
    (depth_realLoop P hk).trans ((depth_iff_hit P hk).trans (Instance.realHit_iff _ _).symm)⟩

theorem output_bounds (s : ℕ) (hk : k < 2^s)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i)) :
    OutputBounds (toOrbit P) (horizon m k) (entryBudget m n s) (s+(m+1)) ∧
    OutputBounds (depthOrbit P k) (horizon (m+4) k)
      (entryBudget (m+4) (n+2) (s+1)) (s+(m+4+1)) :=
  ⟨⟨toOrbit_bits P s hM hW,pair_bits P,horizon_bits m hk⟩,
    ⟨depthOrbit_bits P hk hM hW,pair_bits (flatten (P.toTime k)),horizon_bits (m+4) hk⟩⟩

/-- Theorem 51. The only assumptions are positivity of the two input
horizons. The final conjunct quantifies over every possible input bit width.
See order_eq for the matrix order as a polynomial in the dimensions. -/
theorem theorem51_full (hk : 1 ≤ k) (L : Instance d l) (hN : 1 ≤ N) :
    Corresponds (toOrbit P) (horizon m k) (P.Time k) ((castLoop ℝ P).Time k) ∧
    Corresponds (depthOrbit P k) (horizon (m+4) k) (P.Depth k) ((castLoop ℝ P).Depth k) ∧
    Thresholds L N ∧
    ∀ s, k < 2^s → (∀ i, Fits s (tableM P i)) → (∀ i, Fits s (tableW P i)) →
      OutputBounds (toOrbit P) (horizon m k) (entryBudget m n s) (s+(m+1)) ∧
      OutputBounds (depthOrbit P k) (horizon (m+4) k)
        (entryBudget (m+4) (n+2) (s+1)) (s+(m+4+1)) :=
  ⟨time_test P hk,depth_test P hk,threshold_tests L hN,output_bounds P⟩

end SLC.MarkovEmbed
