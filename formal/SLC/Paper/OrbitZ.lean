import SLC.Paper.OrbitReal
import SLC.Paper.HullInteger

/-! The oracle algorithm on integer states, with an integral affine
update, a single integer start and rational weak guard inequalities. -/

namespace SLC.SingleOrbit
open Matrix AffineThreshold Reachable Markov Ranking

structure Integral (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℤ
  u : Vec n
  G : Fin m → Fin n → ℚ
  b : Fin m → ℚ

namespace Integral
variable {n m : ℕ} (P : Integral n m) (x : Vec n)

def loop : Loop ℚ (Fin n → ℚ) (Fin m) where
  G i := Chain.row (P.G i)
  b := P.b
  F :=
    { toFun := fun p i => ∑ j, (P.A i j : ℚ) * p j
      map_add' := by
        intro p q
        funext i
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c p
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  u := liftZ P.u

def step (p q : Vec n) : Prop :=
  (∀ i, P.b i ≤ Chain.row (P.G i) (liftZ p)) ∧ q = P.A *ᵥ p + P.u

def traj : ℕ → Vec n
  | 0 => x
  | j+1 => P.A *ᵥ traj j + P.u

theorem up_traj (j : ℕ) : liftZ (P.traj x j) = iter P.loop (liftZ x) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [traj,iter,← ih]
    funext i
    simp [loop,liftZ,Matrix.mulVec,dotProduct]

theorem follows : Follows P.loop (liftZ x) P.step (P.traj x) := by
  intro j q
  rw [step,pass,← P.up_traj x j,traj]
  rfl

theorem forward_integer (O : Oracle ((m+1)*(n+1))) :
    (solve P.loop (liftZ x) O = true ↔ HasDepth (edges P.step {x})) ∧
    (solve P.loop (liftZ x) O = true ↔ ∃ f : Affine n,
      Multiphase (edges P.step {x}) (fun _ : Fin 1 => f.eval)) := by
  by_cases ok : O.ask (query P.loop (liftZ x)) = true
  · have no : ¬ HasDepth (edges P.step {x}) := fun h =>
      (Piecewise.mp_dti h).terminates
        (run_of_positive _ _ _ _ (P.follows x) ((O.correct _).mp ok))
    have bad : solve P.loop (liftZ x) O ≠ true := by simp [solve,ok]
    exact ⟨iff_of_false bad no,iff_of_false bad (fun ⟨f,h⟩ => no ⟨0,fun _ => f,h⟩)⟩
  · have fail := fail_of_no _ _ _ ok
    let J := Nat.find fail
    have lo : ∀ j < J, pass P.loop (liftZ x) j := fun j hj => not_not.mp (Nat.find_min fail hj)
    have tab := trace_finite _ _ _ _ (P.follows x) lo (Nat.find_spec fail)
    obtain ⟨test,one⟩ := integer_test (fun i : Fin J => P.traj x i.val)
      (fun i => P.traj x (i.val+1)) (edges P.step {x}) tab
    have eq : solve P.loop (liftZ x) O = true ↔ HasDepth (edges P.step {x}) := by
      rw [solve,dif_neg ok,RationalLP.misses_iff,test]
      simp only [P.up_traj]
      rfl
    exact ⟨eq,eq.trans one⟩

end Integral
end SLC.SingleOrbit
