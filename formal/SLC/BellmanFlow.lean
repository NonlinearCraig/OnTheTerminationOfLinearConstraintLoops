import SLC.BellmanCore

/-!
# The one-step mass inequality and equality at a prescribed continuation

A separate maximizer may be chosen for every row. Sending the whole
mass of each row to this action is legal and attains the upper bound,
even if a row has sum strictly less than one.
-/

namespace SLC.Bellman

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}
variable {A : Model K r} {h : K} {m m' x y : V K r}

omit [IsStrictOrderedRing K] in
theorem Scaled.lower_bound (e : Scaled A h x m y m') : F A x ≤ y := by
  intro i
  obtain ⟨a,eq⟩ := max_row A x i
  rw [eq]
  exact e.lower i a

omit [IsStrictOrderedRing K] in
private theorem collect (w : Weights A) (z : V K r)
    (e : ∀ j, m' j = ∑ i, ∑ a, w i a * A.row i a j) :
    dot m' z = ∑ i, ∑ a, w i a * dot (A.row i a) z := by
  simp only [dot,e,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum,mul_assoc]

theorem Flow.upper_bound (e : Flow A m m') (z : V K r) :
    dot m' z ≤ dot m (F A z) := by
  obtain ⟨w,pos,totals,flow⟩ := e
  rw [collect w z flow]
  refine sum_le_sum fun i _ => ?_
  rw [← totals i,sum_mul]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (row_le A z i a) (pos i a)

theorem Flow.mass (e : Flow A m m') (hm : MassAt h m) : MassAt h m' := by
  constructor
  · intro j
    obtain ⟨w,pos,_,flow⟩ := e
    rw [flow]
    exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
      mul_nonneg (pos i a) ((A.valid i a).1 j)
  · let u : V K r := fun _ => 1
    have cube : Cube u := fun _ => ⟨zero_le_one,le_rfl⟩
    have le := preserves A cube
    calc
      (∑ i, m' i) = dot m' u := by simp [dot,u]
      _ ≤ dot m (F A u) := e.upper_bound u
      _ ≤ ∑ i, m i := sum_le_sum fun i _ => mul_le_of_le_one_right (hm.1 i) (le i).2
      _ ≤ h := hm.2

theorem route (A : Model K r) (hm : MassAt h m) (z : V K r) :
    ∃ m', Flow A m m' ∧ MassAt h m' ∧ dot m' z = dot m (F A z) := by
  choose best hb using max_row A z
  let w : Weights A := fun i a => if a = best i then m i else 0
  let m' : V K r := fun j => ∑ i, ∑ a, w i a * A.row i a j
  have flow : Flow A m m' := by
    refine ⟨w,?_,?_,fun _ => rfl⟩
    · intro i a
      dsimp [w]
      split
      · exact hm.1 i
      · exact le_rfl
    · intro i
      simp [w]
  refine ⟨m',flow,flow.mass hm,?_⟩
  rw [collect (A := A) (m' := m') w z (fun _ => rfl)]
  refine sum_congr rfl fun i _ => ?_
  simp [w,ite_mul,hb]

theorem route_path (A : Model K r) (hm : MassAt h m) (v : V K r) (j : ℕ) :
    ∃ u : ℕ → V K r, u 0 = m ∧ (∀ i < j, Flow A (u i) (u (i+1))) ∧
      (∀ i ≤ j, MassAt h (u i)) ∧ dot (u j) v = dot m ((F A)^[j] v) := by
  induction j generalizing m with
  | zero => exact ⟨fun _ => m,rfl,fun i hi => by omega,fun _ _ => hm,rfl⟩
  | succ j ih =>
    obtain ⟨n,edge,valid,eq⟩ := route A hm ((F A)^[j] v)
    obtain ⟨u,start,steps,guard,last⟩ := ih valid
    refine ⟨fun i => Nat.casesOn i m u,rfl,?_,?_,?_⟩
    · rintro (_|i) hi
      · change Flow A m (u 0)
        rwa [start]
      · exact steps i (by omega)
    · rintro (_|i) hi
      · exact hm
      · exact guard i (by omega)
    · rw [Function.iterate_succ_apply']
      exact last.trans eq

theorem flow_path (A : Model K r) {u : ℕ → V K r} {j : ℕ}
    (path : ∀ i < j, Flow A (u i) (u (i+1))) (v : V K r) :
    dot (u j) v ≤ dot (u 0) ((F A)^[j] v) := by
  induction j generalizing v with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ((path j (by omega)).upper_bound v).trans
      (ih (fun i hi => path i (by omega)) (F A v))

end SLC.Bellman
