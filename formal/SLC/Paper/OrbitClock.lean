import SLC.Paper.SeparationChain
import SLC.Piecewise
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation

/-!
# The clock reduction in Corollary 64

The input is an integer matrix-power sequence. Coordinate zero of the
loop stores time. The other coordinates start at v, the update is M and
the only guard tests the scalar product with a. Reachability is defined
by paths of the guarded loop, including the length-zero path.
-/

namespace SLC.OrbitClock

open Matrix

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (a v : Fin n → ℤ)

def term (j : ℕ) : ℤ := ∑ i, a i * ((M ^ j) *ᵥ v) i

def Positive : Prop := ∀ j, 0 ≤ term M a v j

abbrev State (n : ℕ) (K : Type) := Fin (n+1) → K

section Loop

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def point (j : ℕ) : State n K :=
  Fin.cons (j : K) (fun i => (((M ^ j) *ᵥ v) i : K))

def start : State n K := Fin.cons (0 : K) (fun i => (v i : K))

def step (x y : State n K) : Prop :=
  0 ≤ ∑ i : Fin n, (a i : K) * x i.succ ∧
  y 0 = x 0 + 1 ∧ ∀ i : Fin n, y i.succ = ∑ j : Fin n, (M i j : K) * x j.succ

def reached (x : State n K) : Prop :=
  ∃ (j : ℕ) (u : ℕ → State n K), u 0 = start v ∧ u j = x ∧
    ∀ t < j, step M a (u t) (u (t+1))

def edges (x y : State n K) : Prop := reached M a v x ∧ step M a x y

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_zero : point (K := K) M v 0 = start v := by
  simp [point,start]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_time (j : ℕ) : point (K := K) M v j 0 = (j : K) := by
  simp [point]

theorem step_iff (j : ℕ) (y : State n K) :
    step M a (point M v j) y ↔ 0 ≤ term M a v j ∧ y = point M v (j+1) := by
  have guard : (0 ≤ ∑ i : Fin n, (a i : K) * point M v j i.succ) ↔ 0 ≤ term M a v j := by
    simp only [point, Fin.cons_succ, term]
    norm_cast
  have time : point (K := K) M v (j+1) 0 = point M v j 0 + (1 : K) := by
    rw [point_time,point_time,Nat.cast_succ]
  have body (i : Fin n) : point (K := K) M v (j+1) i.succ =
      ∑ l : Fin n, (M i l : K) * point M v j l.succ := by
    simp only [point,Fin.cons_succ,pow_succ',← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  rw [step,guard]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨clock,data⟩
    funext i
    cases i using Fin.cases with
    | zero => exact clock.trans time.symm
    | succ i => exact (data i).trans (body i).symm
  · rintro rfl
    exact ⟨time,body⟩

/-- Arbitrary paths from the designated start agree with the unguarded
orbit until the first guard failure, at which point there is no edge. -/
theorem edges_iff (x y : State n K) :
    edges M a v x y ↔ ∃ j, (∀ t ≤ j, 0 ≤ term M a v t) ∧
      x = point M v j ∧ y = point M v (j+1) := by
  constructor
  · rintro ⟨⟨j,u,h0,rfl,walk⟩,last⟩
    have eq (t : ℕ) (ht : t ≤ j) : u t = point M v t := by
      induction t with
      | zero => exact h0.trans (point_zero _ _).symm
      | succ t ih =>
        have e := walk t ht
        rw [ih (by omega),step_iff] at e
        exact e.2
    rw [eq j le_rfl,step_iff] at last
    refine ⟨j,?_,eq j le_rfl,last.2⟩
    intro t ht
    rcases ht.eq_or_lt with rfl | lt
    · exact last.1
    · have e := walk t lt
      rw [eq t lt.le,step_iff] at e
      exact e.1
  · rintro ⟨j,h,rfl,rfl⟩
    exact ⟨⟨j,point M v,point_zero M v,rfl,fun t ht =>
      (step_iff _ _ _ _ _).mpr ⟨h t ht.le,rfl⟩⟩,
      (step_iff _ _ _ _ _).mpr ⟨h j le_rfl,rfl⟩⟩

theorem nontermination (hp : Positive M a v) :
    Nontermination (edges (K := K) M a v) :=
  ⟨_,point M v,rfl,fun j => (edges_iff _ _ _ _ _).mpr ⟨j,fun t _ => hp t,rfl,rfl⟩⟩

theorem clock_bound {J : ℕ} (fail : term M a v J < 0) {x y : State n K}
    (e : edges M a v x y) : x 0 < J ∧ y 0 = x 0 + 1 := by
  refine ⟨?_,e.2.2.1⟩
  obtain ⟨j,h,rfl,_⟩ := (edges_iff _ _ _ _ _).mp e
  have lt : j < J := lt_of_not_ge fun le => fail.not_ge (h J le)
  rw [point_time]
  exact_mod_cast lt

end Loop

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def slope (n : ℕ) : State n K →ₗ[K] K where
  toFun x := -x 0
  map_add' x y := by simp [add_comm]
  map_smul' c x := by simp

/-- Any negative term supplies the rational affine expression J−t.
The reduction need not compute the first failing time. -/
theorem clock_rank {J : ℕ} (fail : term M a v J < 0) :
    Chain.Rank (K := K) (edges (K := K) M a v) 1 (fun _ => slope n) (fun _ => (J : K)) := by
  intro x y e
  obtain ⟨lt,eq⟩ := clock_bound _ _ _ fail e
  refine ⟨0, Nat.zero_lt_one, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
  · change 0 ≤ -x 0 + J
    linarith
  · intro j _
    change 1 ≤ -x 0 - -y 0
    linarith

theorem field_iff [Archimedean K] :
    ((∃ d a' b, 1 ≤ d ∧ Chain.Rank (K := K) (edges (K := K) M a v) d a' b) ↔ ¬ Positive M a v) ∧
    ((∃ a' b, Chain.Rank (K := K) (edges (K := K) M a v) 1 a' b) ↔ ¬ Positive M a v) := by
  have make : ¬ Positive M a v → ∃ a' b, Chain.Rank (K := K) (edges (K := K) M a v) 1 a' b := by
    intro h
    obtain ⟨J,hJ⟩ := not_forall.mp h
    exact ⟨_,_,clock_rank _ _ _ (lt_of_not_ge hJ)⟩
  exact ⟨⟨fun ⟨_,_,_,_,r⟩ hp => r.terminates (nontermination _ _ _ hp),
          fun h => by obtain ⟨f,b,r⟩ := make h; exact ⟨1,f,b,le_rfl,r⟩⟩,
    ⟨fun ⟨_,_,r⟩ hp => r.terminates (nontermination _ _ _ hp),make⟩⟩

end Field

def clock (n J : ℕ) : Ranking.Affine (n+1) :=
  ⟨fun j => if j = 0 then -1 else 0, J⟩

theorem clock_eval (J : ℕ) (x : Vec (n+1)) :
    (clock n J).eval x = (J : ℚ) - (x 0 : ℚ) := by
  simp [Ranking.Affine.eval,clock,ite_mul,sub_eq_add_neg]

theorem integer_clock_rank {J : ℕ} (fail : term M a v J < 0) :
    Ranking.Multiphase (edges (K := ℤ) M a v)
      (fun _ : Fin 1 => (clock n J).eval) := by
  intro x y e
  obtain ⟨lt,eq⟩ := clock_bound _ _ _ fail e
  have le : (x 0 : ℚ) ≤ J := by exact_mod_cast lt.le
  have tick : (y 0 : ℚ) = x 0 + 1 := by exact_mod_cast eq
  refine ⟨0,?_,fun j hj => (Fin.not_lt_zero j hj).elim,?_⟩
  · simp only [clock_eval]
    exact sub_nonneg.mpr le
  · intro j _
    simp only [clock_eval]
    linarith

theorem integer_iff :
    (Ranking.HasDepth (edges (K := ℤ) M a v) ↔ ¬ Positive M a v) ∧
    ((∃ f : Fin 1 → Ranking.Affine (n+1),
      Ranking.Multiphase (edges (K := ℤ) M a v) (fun i => (f i).eval)) ↔ ¬ Positive M a v) := by
  have sound (h : Ranking.HasDepth (edges (K := ℤ) M a v)) (hp : Positive M a v) : False :=
    (Piecewise.mp_dti h).terminates (nontermination M a v hp)
  have make (h : ¬ Positive M a v) :
      ∃ f : Fin 1 → Ranking.Affine (n+1),
        Ranking.Multiphase (edges (K := ℤ) M a v) (fun i => (f i).eval) := by
    obtain ⟨J,hJ⟩ := not_forall.mp h
    exact ⟨fun _ => clock n J, integer_clock_rank _ _ _ (lt_of_not_ge hJ)⟩
  exact ⟨⟨sound,fun h => ⟨0,make h⟩⟩,⟨fun h => sound ⟨0,h⟩,make⟩⟩

/-- Corollary 64, reverse reduction. A common integral choice of J
certifies all three state domains at depth one. -/
theorem corollary64 :
    ¬ Positive M a v ↔ ∃ J : ℕ,
      Chain.Rank (K := ℚ) (edges (K := ℚ) M a v) 1 (fun _ => slope n) (fun _ => (J : ℚ)) ∧
      Chain.Rank (K := ℝ) (edges (K := ℝ) M a v) 1 (fun _ => slope n) (fun _ => (J : ℝ)) ∧
      Ranking.Multiphase (edges (K := ℤ) M a v) (fun _ : Fin 1 => (clock n J).eval) := by
  constructor
  · intro h
    obtain ⟨J,bad⟩ := not_forall.mp h
    have fail := lt_of_not_ge bad
    exact ⟨J,clock_rank _ _ _ fail,clock_rank _ _ _ fail,integer_clock_rank _ _ _ fail⟩
  · rintro ⟨_,r,_⟩ hp
    exact r.terminates (nontermination M a v hp)

end SLC.OrbitClock
