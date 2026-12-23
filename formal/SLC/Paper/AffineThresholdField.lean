import SLC.Paper.AffineThresholdCompat
import SLC.Paper.MarkovTestField

/-!
# Explicit bounded normalization in any ordered extension of ℚ

The rational matrix data determine the same integer base in every
ordered field. Numbering both loops in compatible charts transfers the
full-path test to a common rational instance. The same operation on
the clock loop transfers the depth threshold.
-/

namespace SLC.AffineThreshold
open Markov Chart

noncomputable section
variable {K X Y I J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module K Y]
variable {m n k : ℕ}

namespace Loop

omit [IsStrictOrderedRing K] in
theorem path_numbered (Q : Loop K Y I) (f : Chart K Y (Fin n))
    (r : Fin m ≃ I) (l : ℕ) : (Q.numbered f r).Path l ↔ Q.Path l := by
  constructor
  · rintro ⟨z,run⟩
    refine ⟨fun j => f.symm (z j),?_⟩
    intro j hj
    rw [← Q.numbered_edge f r]
    simpa only [LinearEquiv.apply_symm_apply] using run j hj
  · rintro ⟨x,run⟩
    exact ⟨fun j => f (x j),fun j hj => (Q.numbered_edge f r _ _).mpr (run j hj)⟩

end Loop

namespace Compatible

theorem cast (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Loop ℚ (Fin n → ℚ) (Fin m)) :
    Compatible (vector ℚ _) (vector K _) P (castLoop K P) :=
  ⟨castLoop_guard K P,fun _ => rfl,fun x => funext (castLoop_update K P x),rfl⟩

theorem vector_path {P : Loop ℚ (Fin n → ℚ) (Fin m)}
    {Q : Loop K (Fin n → K) (Fin m)}
    (h : Compatible (vector ℚ _) (vector K _) P Q) (k : ℕ) :
    Q.Path (k+1) ↔ P.Path (k+1) := by
  have point_unit (j : Fin n) :
      point (vector ℚ _) (vector K _) (Pi.single j 1) = Pi.single j 1 := by
    funext i
    change (((Pi.single j 1 : Fin n → ℚ) i : ℚ) : K) = _
    simp [Pi.single_apply,apply_ite Rat.cast]
  have linear {V : Type} [AddCommGroup V] [Module K V]
      (A B : (Fin n → K) →ₗ[K] V)
      (eq : ∀ x, A (point (vector ℚ _) (vector K _) x) =
        B (point (vector ℚ _) (vector K _) x)) (x : Fin n → K) : A x = B x := by
    have units (j : Fin n) : A (Pi.single j 1) = B (Pi.single j 1) := by
      rw [← point_unit]
      exact eq _
    have expand : x = ∑ i, x i • (Pi.single i 1 : Fin n → K) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [expand]
    simp only [map_sum,map_smul,units]
  have c := cast K P
  have edges : Q.Edge = (castLoop K P).Edge := by
    funext x y
    apply propext
    rw [Loop.edge_iff,Loop.edge_iff]
    have g (i) := linear (Q.G i) ((castLoop K P).G i)
      (fun z => (h.guard i z).trans (c.guard i z).symm) x
    have u := linear Q.F (castLoop K P).F (fun z => (h.update z).trans (c.update z).symm) x
    simp only [g,u,h.offset,h.rhs,c.offset,c.rhs]
  have eq : Q.Path (k+1) ↔ (castLoop K P).Path (k+1) := by
    simp only [Loop.Path,edges]
  rw [eq]
  exact not_iff_not.mp (time_castLoop K P k)

variable {e : Chart ℚ X J} {f : Chart K Y J} {P : Loop ℚ X I} {Q : Loop K Y I}
  (h : Compatible e f P Q)

include h

theorem path (q : Fin n ≃ J) (r : Fin m ≃ I) (k : ℕ) :
    Q.Path (k+1) ↔ P.Path (k+1) := by
  rw [← Q.path_numbered (f.number q) r,← P.path_numbered (e.number q) r]
  exact (h.numbered q r).vector_path k

theorem time [Fintype J] [Fintype I] (k : ℕ) : Q.Time k ↔ P.Time k :=
  not_congr (h.path (Fintype.equivFin _).symm (Fintype.equivFin _).symm k)

theorem depth [Fintype J] [Fintype I] (hk : 1 ≤ k) : Q.Depth k ↔ P.Depth k := by
  rw [← Q.toTime_iff f.coordinates hk,← P.toTime_iff e.coordinates hk]
  exact (h.toTime k).time k

theorem small_effective (q : Fin n ≃ J) (r : Fin m ≃ I)
    (hk : 1 ≤ k) (run : Q.Path (k+1)) : Q.SmallPath f k (P.boundBase e q r) :=
  h.small (P.small_numbered e q r hk ((h.path q r k).mp run))

theorem normalize [Fintype J] [DecidableEq J] (q : Fin n ≃ J) (r : Fin m ≃ I)
    (hk : 1 ≤ k) :
    let N := Q.normal f k (Sign.scale (Q.matrix f)) (P.boundBase e q r)
    (N.Time k ↔ Q.Time k) ∧ N.TimeGap k ∧ N.Bounded k ∧ N.Substochastic :=
  Q.normalize f k (Sign.scale_ok _) (by exact_mod_cast P.boundBase_pos e q r)
    (h.small_effective q r hk)

end Compatible

namespace Loop

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Loop ℚ (Fin n → ℚ) (Fin m))

def boundedTarget (k : ℕ) :=
  let f := (vector K (Fin n)).extend.extend
  let Q := (castLoop K P).toTime k
  Q.normal f k (Sign.scale (Q.matrix f))
    ((P.toTime k).boundBase (vector ℚ _).extend.extend
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm)

theorem theorem50_field (hk : 1 ≤ k) :
    let A := castLoop K P
    let T := boundedTarget K P k
    (T.Time k ↔ A.Depth k) ∧ T.TimeGap k ∧ T.Bounded k ∧ T.Substochastic ∧
    ((A.toDepth k).Depth k ↔ A.Time k) ∧ (A.toDepth k).DepthGap k ∧
    (A.Depth k ↔ P.Depth k) ∧ (A.Time k ↔ P.Time k) := by
  have h := Compatible.cast K P
  obtain ⟨eq,gap,box,rows⟩ := (h.toTime k).normalize
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm hk
  let A := castLoop K P
  exact ⟨eq.trans (A.toTime_iff (columns K _) hk),gap,box,rows,
    A.toDepth_iff (columns K _) hk,A.toDepth_gap (columns K _) k,
    h.depth hk,h.time k⟩

end Loop
end
end SLC.AffineThreshold
