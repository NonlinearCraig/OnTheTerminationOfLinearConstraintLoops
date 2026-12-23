import SLC.Paper.AffineThresholdWalk

/-!
# Coefficients and boundedness of the normalized instance

The update here is the entire affine loop update, including all three
auxiliary coordinates. Coordinates of states satisfying the guard lie
between zero and max(1,k).
-/

namespace SLC.AffineThreshold.Loop
open Sign

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]
  [LinearOrder K] [IsStrictOrderedRing K]
variable (P : Loop K X I) (e : Chart K X J)

abbrev StateIx (J : Type) := Option (Option (Option (Bits J)))

def stateChart (K J : Type) [Field K] : Chart K (State K J) (StateIx J) :=
  (Chart.vector K (Bits J)).extend.extend.extend

def updateMatrix (Q : Loop K (State K J) (Index I J)) :
    (StateIx J → K) →ₗ[K] (StateIx J → K) :=
  (stateChart K J).toLinearMap.comp (Q.F.comp (stateChart K J).symm.toLinearMap)

def Bounded (Q : Loop K (State K J) (Index I J)) (k : ℕ) : Prop :=
  ∀ z, (∀ i, Q.b i ≤ Q.G i z) → ∀ i,
    0 ≤ stateChart K J z i ∧ stateChart K J z i ≤ max 1 (k : K)

variable [Fintype J] [DecidableEq J]

def Substochastic (Q : Loop K (State K J) (Index I J)) : Prop :=
  (∀ i j, 0 ≤ coeff Q.updateMatrix i j) ∧
  (∀ i, (∑ j, coeff Q.updateMatrix i j) ≤ 1)

theorem normal_bounded (k : ℕ) (B L : K) :
    (P.normal e k B L).Bounded k := by
  intro z hg
  have d := (P.normal_guard e k B L z).mp hg
  have unit := le_max_left (1 : K) (k : K)
  rintro (_|_|_|j)
  · exact ⟨d.timeLo,d.timeHi.trans (le_max_right _ _)⟩
  · exact ⟨d.dLo,d.dHi.trans unit⟩
  · exact ⟨d.aLo,d.aHi.trans unit⟩
  · exact ⟨(d.box j).1,(d.box j).2.trans unit⟩

theorem normal_substochastic (k : ℕ) {B L : K} (hB : ScaleOK (P.matrix e) B)
    (hL : 1 ≤ L) : (P.normal e k B L).Substochastic := by
  let Q := P.normal e k B L
  have box (z : StateIx J → K) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
      ∀ j, 0 ≤ Q.updateMatrix z j ∧ Q.updateMatrix z j ≤ 1 := by
    rintro (_|_|_|j)
    · exact hz none
    · have lp := zero_lt_one.trans_le hL
      have pos := (inv_pos.mpr lp).le
      exact ⟨mul_nonneg pos (hz (some none)).1,
        (mul_le_of_le_one_right pos (hz (some none)).2).trans ((inv_le_one₀ lp).mpr hL)⟩
    · exact hz (some (some none))
    · exact act_box (P.matrix e) B hB (fun i => hz (some (some (some i)))) j
  constructor
  · intro i j
    exact (box (base K j) (by intro l; unfold base; split <;> simp) i).1
  · intro i
    have h := (box (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) i).2
    rw [by_column] at h
    simpa only [mul_one] using h

/-- Separation of size estimates from the actual normalization.
A small initial point is needed only when a full walk exists. -/
theorem normalize (k : ℕ) {B L : K} (hB : ScaleOK (P.matrix e) B) (hL : 1 ≤ L)
    (small : P.Path (k+1) → P.SmallPath e k L) :
    ((P.normal e k B L).Time k ↔ P.Time k) ∧ (P.normal e k B L).TimeGap k ∧
    (P.normal e k B L).Bounded k ∧ (P.normal e k B L).Substochastic := by
  refine ⟨?_,P.normal_gap e k B L,P.normal_bounded e k B L,
    P.normal_substochastic e k hB hL⟩
  rw [Time,Time,P.normal_path_iff e hB hL]
  exact not_congr ⟨fun ⟨x,run,_⟩ => ⟨x,run⟩,small⟩

/-- Existence over arbitrary fields, independently of any encoding bounds. -/
theorem exists_normal {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : K, 1 ≤ L ∧
    let Q := P.normal e k (scale (P.matrix e)) L
    (Q.Time k ↔ P.Time k) ∧ Q.TimeGap k ∧ Q.Bounded k ∧ Q.Substochastic := by
  by_cases h : P.Path (k+1)
  · obtain ⟨x,run⟩ := h
    let L := 1 + ∑ i, |e (x 0) i|
    have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨L,hL,P.normalize e k (scale_ok _) hL (fun _ => ⟨x,run,?_⟩)⟩
    intro i
    have h1 : |e (x 0) i| ≤ L :=
      (Finset.single_le_sum (f := fun j => |e (x 0) j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    exact h1.trans (le_self_pow₀ hL (by omega))
  · exact ⟨1,le_rfl,P.normalize e k (scale_ok _) le_rfl (fun g => (h g).elim)⟩

include e in
theorem exists_bounded_time [Fintype I] {k : ℕ} (hk : 1 ≤ k) :
    ∃ Q : Loop K (State K (Option (Option J))) (Index (I ⊕ Bool × Bool) (Option (Option J))),
    (Q.Time k ↔ P.Depth k) ∧ Q.TimeGap k ∧ Q.Bounded k ∧ Q.Substochastic := by
  obtain ⟨L,_,heq,hgap,hb,hs⟩ := (P.toTime k).exists_normal e.extend.extend hk
  let c : Coordinates K X J :=
    { read := fun j => ((columns K _).read j).comp e.toLinearMap
      eq := fun _ _ h => e.injective (funext h) }
  exact ⟨_,heq.trans (P.toTime_iff c hk),hgap,hb,hs⟩

end SLC.AffineThreshold.Loop
