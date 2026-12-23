import SLC.Paper.DeterminantRows

/-!
# Arithmetic sign decisions compiled to affine thresholds

The sign row is the sole inequality. Feasibility fixes all the recurrence
variables and tests the opposite sign, so the runtime and depth upper
bounds have exactly the requested polarity.
-/

namespace SLC.Determinant

open TimedRows

variable {r : ℕ} {K : Type} [Field K] [LinearOrder K]

private theorem holds_iff (U : Matrix (Fin r) (Fin r) ℤ) (side : Bool) (x : Var r → K) :
    Holds U side x ↔
    Recurrence U (fun t => x (scalar t)) (fun t i j => x (cell t i j)) ∧
    FinalRow side (x (scalar (Fin.last r))) := by
  have init (i j : Fin r) :
      ((if i = j then (1 : ℤ) else 0 : ℤ) : K) = if i = j then 1 else 0 := by
    split <;> simp
  have val (t i j : Fin r) :
      (if i = j then Form.var (.inl (scalar t.succ) : Column r) else Form.num 0).eval
        (values U x) = if i = j then x (scalar t.succ) else 0 := by
    split <;> simp [values]
  have final :
      (((if side then 1 else -1 : ℤ) : K) * x (scalar (Fin.last r)) ≤
        ((if side then 0 else -1 : ℤ) : K)) ↔ FinalRow side (x (scalar (Fin.last r))) := by
    cases side <;> simp [FinalRow]
  unfold Holds
  simp only [Sum.forall,Prod.forall,equality,rhs,Bool.false_eq_true,if_false,if_true,
    rowForm,read,Form.eval_var,Form.eval_scale,Form.eval_add,Form.eval_sub,Form.eval_weighted,
    traceIndex,lineIndex,Fintype.sum_prod_type,values,Int.cast_one,Int.cast_zero,Int.cast_add,
    Int.cast_natCast,one_mul,sub_eq_zero,init,val,final]

  constructor
  · rintro ⟨⟨⟨z,y⟩,steps⟩,fin⟩
    exact ⟨⟨z (),y,fun t => (steps t).1 (),fun t => (steps t).2⟩,fin ()⟩
  · rintro ⟨h,fin⟩
    exact ⟨⟨⟨fun _ => h.start,h.identity⟩,fun t => ⟨fun _ => h.scalar t,h.matrix t⟩⟩,fun _ => fin⟩

private noncomputable def witness (K : Type) [Field K] (U : Matrix (Fin r) (Fin r) ℤ) :
    Var r → K
  | (t,.inl _) => scalars U K t
  | (t,.inr (i,j)) => matrices U K t i j

variable [IsStrictOrderedRing K]

theorem feasible_iff (A : Input r) (side : Bool) :
    (system A side).Feasible K ↔ ¬ Answer side (entries A).det := by
  rw [system_iff,← finalRow_cast K]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rec,sign⟩ := (holds_iff _ _ _).mp h
    rw [← rec.last]
    exact sign
  · intro h
    refine ⟨witness K (entries A),(holds_iff _ _ _).mpr ⟨recurrence _ K,?_⟩⟩
    change FinalRow side (scalars (entries A) K (Fin.last r))
    rwa [(recurrence (entries A) K).last]

/-- Both decision thresholds and the one-step promises from Lemma 53. -/
structure Realizes (K : Type) [Field K] [LinearOrder K] (S : System) (p : Prop) : Prop where
  positive : 1 ≤ S.k
  time : (S.loop K).Time S.k ↔ p
  time_gap : (S.loop K).TimeGap S.k
  depth : (S.loop K).lift.Depth S.k ↔ p
  depth_gap : (S.loop K).lift.DepthGap S.k

theorem realizes (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Input r) (side : Bool) : Realizes K (system A side) (Answer side (entries A).det) := by
  obtain ⟨t,tg,d,dg⟩ := (system A side).thresholds (K := K)
  have e := (not_congr (feasible_iff (K := K) A side)).trans not_not
  exact ⟨System.k_pos _,t.trans e,tg,d.trans e,dg⟩

/-- Theorem 52, the two many-one maps from the arithmetic problem.
Input matrices can have unrelated dimensions and binary exponents. -/
theorem theorem52_sign (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Input r) :
    Realizes K (system A true) (0 < (entries A).det) ∧
    Realizes K (system A false) ((entries A).det ≤ 0) :=
  ⟨realizes K A true,realizes K A false⟩

end SLC.Determinant
