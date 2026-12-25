import SLC.Paper.OrbitDecision
import SLC.Paper.LocalFields
import SLC.Paper.MarkovTestField

/-! A single matrix-power sign query suffices also on real states. The
integral version below uses the same general trace argument. -/

namespace SLC.SingleOrbit
open AffineThreshold Reachable Markov Transfer Finset

variable {m n : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (x : Fin n → ℚ)

section Trace
variable {X : Type} (R : X → X → Prop) (u : ℕ → X)

def Follows := ∀ j y, R (u j) y ↔ pass P x j ∧ y = u (j+1)

theorem trace (h : Follows P x R u) (p q : X) :
    edges R {u 0} p q ↔ ∃ j, (∀ t ≤ j, pass P x t) ∧ u j = p ∧ u (j+1) = q := by
  constructor
  · rintro ⟨⟨j,hj⟩,e⟩
    obtain ⟨v,v0,run,rfl⟩ := (layer_iff _ _ _ _).mp hj
    have eq (t) (ht : t ≤ j) : v t = u t := by
      induction t with
      | zero => exact v0
      | succ t ih =>
        have r := run t ht
        rw [ih (by omega),h] at r
        exact r.2
    rw [eq j le_rfl,h] at e
    refine ⟨j,fun t ht => ?_,(eq j le_rfl).symm,e.2.symm⟩
    rcases ht.eq_or_lt with rfl|lt
    · exact e.1
    · have r := run t lt
      rw [eq t ht,h] at r
      exact r.1
  · rintro ⟨j,ok,rfl,rfl⟩
    refine ⟨⟨j,(layer_iff _ _ _ _).mpr ⟨u,rfl,fun t ht => ?_,rfl⟩⟩,
      (h j _).mpr ⟨ok j le_rfl,rfl⟩⟩
    exact (h t _).mpr ⟨ok t ht.le,rfl⟩

theorem run_of_positive (h : Follows P x R u) (ok : (query P x).Positive) :
    Nontermination (edges R {u 0}) :=
  ⟨u 0,u,rfl,fun j => (trace P x R u h _ _).mpr
    ⟨j,fun t _ => (positive_iff P x).mp ok t,rfl,rfl⟩⟩

theorem trace_finite (h : Follows P x R u) {J : ℕ}
    (before : ∀ j < J, pass P x j) (bad : ¬ pass P x J) (p q) :
    edges R {u 0} p q ↔ ∃ i : Fin J, u i.val = p ∧ u (i.val+1) = q := by
  rw [trace P x R u h]
  constructor
  · rintro ⟨j,ok,e,f⟩
    exact ⟨⟨j,lt_of_not_ge fun le => bad (ok J le)⟩,e,f⟩
  · rintro ⟨i,e,f⟩
    exact ⟨i.val,fun t ht => before t (ht.trans_lt i.isLt),e,f⟩
end Trace

def points (j : ℕ) := up (iter P x j)

noncomputable def realEdges := edges (castLoop ℝ P).Edge {up x}

theorem real_follow : Follows P x (castLoop ℝ P).Edge (points P x) := by
  intro j y
  rw [Loop.edge_iff]
  apply and_congr
  · apply forall_congr'
    intro i
    change ((P.b i : ℝ) ≤ (castLoop ℝ P).G i (fun l => (↑(iter P x j l) : ℝ))) ↔ _
    rw [castLoop_guard,Rat.cast_le]
  · have eq : (castLoop ℝ P).F (points P x j) + (castLoop ℝ P).u = points P x (j+1) := by
      funext i
      change (castLoop ℝ P).F (fun l => (↑(iter P x j l) : ℝ)) i + (P.u i : ℝ) =
        ((P.F (iter P x j) i + P.u i : ℚ) : ℝ)
      rw [castLoop_update,Rat.cast_add]
    rw [eq]

theorem real_trace (p q) :
    realEdges P x p q ↔ ∃ j, (∀ t ≤ j, pass P x t) ∧
      points P x j = p ∧ points P x (j+1) = q :=
  trace P x _ _ (real_follow _ _) _ _

theorem cast_edge {p q} (e : reached P x p q) : realEdges P x (up p) (up q) := by
  obtain ⟨j,h,rfl,rfl⟩ := (reached_iff _ _ _ _).mp e
  exact (real_trace _ _ _ _).mpr ⟨j,h,rfl,rfl⟩

theorem one_real (h : Ranked (reached P x)) :
    ∃ (a : Fin n → ℚ) (b : ℚ), Chain.Rank (realEdges P x) 1
      (fun _ => Chain.row (up a)) (fun _ => (b : ℝ)) := by
  obtain ⟨a,b,r⟩ := (one_iff _ _).mp h
  refine ⟨a,b,fun p q e => ?_⟩
  obtain ⟨j,hj,rfl,rfl⟩ := (real_trace _ _ _ _).mp e
  obtain ⟨i,hi,on,_,down⟩ := r _ _ ((reached_iff _ _ _ _).mpr ⟨j,hj,rfl,rfl⟩)
  refine ⟨0,by decide,?_,fun k hk => by omega,fun _ _ => ?_⟩
  · simp only [points,row_up]
    exact_mod_cast on
  · simp only [points,row_up]
    exact_mod_cast down 0 (Nat.zero_le i)

theorem rational_of_real (h : Ranked (realEdges P x)) : Ranked (reached P x) := by
  have no : ¬(query P x).Positive := by
    obtain ⟨_,_,_,_,r⟩ := h
    exact fun hp => r.terminates (run_of_positive P x _ _ (real_follow _ _) hp)
  have bad := not_forall.mp (fun w => no ((positive_iff _ _).mpr w))
  let J := Nat.find bad
  have lo : ∀ i < J, pass P x i := fun _ ih => not_not.mp (Nat.find_min bad ih)
  apply (finite_case _ _ lo (Nat.find_spec bad)).1.mp
  rw [RationalLP.misses_iff]
  rintro ⟨w,hn,sw,c⟩
  apply h.excludes
  refine ⟨Fin J,inferInstance,fun i => points P x i.val,fun i => points P x (i.val+1),
    fun i => (real_trace _ _ _ _).mpr ⟨i.val,fun t ht => lo t (ht.trans_lt i.isLt),rfl,rfl⟩,
    fun i => w i,fun i => Rat.cast_nonneg.mpr (hn i),?_,?_⟩
  · simpa only [Rat.cast_sum,Rat.cast_one] using congrArg (fun s : ℚ => (s : ℝ)) sw
  · funext j
    have z := congrFun c j
    simp only [delta,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply] at z
    simp only [points,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply,up]
    exact_mod_cast z

theorem forward_real (O : Oracle ((m+1)*(n+1))) :
    (solve P x O = true ↔ Ranked (realEdges P x)) ∧
      (solve P x O = true ↔ ∃ (a : Fin n → ℚ) (b : ℚ), Chain.Rank (realEdges P x) 1
        (fun _ => Chain.row (up a)) (fun _ => (b : ℝ))) := by
  have right := (one_real P x).comp (solve_iff P x O).mp
  have left := (solve_iff P x O).mpr.comp (rational_of_real P x)
  exact ⟨⟨fun h => by obtain ⟨_,_,r⟩ := right h; exact ⟨1,le_rfl,_,_,r⟩,left⟩,
    ⟨right,fun ⟨_,_,r⟩ => left ⟨1,le_rfl,_,_,r⟩⟩⟩

end SLC.SingleOrbit
