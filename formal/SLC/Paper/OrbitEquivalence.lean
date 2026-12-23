import SLC.Paper.OrbitZ

/-!
# A common instance for both directions of Corollary 64

For integral affine data and one integer start, the three decisions agree.
Conversely a single integral matrix with a clock and one guard turns any
supplied ranking oracle (on any one of the domains) into a Positivity oracle.
-/

namespace SLC.SingleOrbit
open Matrix AffineThreshold Reachable Ranking
variable {n m : ℕ}

theorem Integral.agree (P : Integral n m) (x : Vec n) :
    (HasDepth (edges P.step {x}) ↔ Ranked (reached P.loop (liftZ x))) ∧
    (HasDepth (edges P.step {x}) ↔ Ranked (realEdges P.loop (liftZ x))) := by
  classical
  let O : Oracle ((m+1)*(n+1)) :=
    ⟨fun q => decide q.Positive,fun _ => by simp⟩
  have z := (P.forward_integer x O).1
  exact ⟨z.symm.trans (solve_iff _ _ O),z.symm.trans (forward_real _ _ O).1⟩

namespace Query
variable (Q : Query n)

def clockLoop : Integral (n+1) 1 where
  A := Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0))
    (fun i => Fin.cons 0 (Q.M i)))
  u := Fin.cons 1 (fun _ => 0)
  G _ := Fin.cons (0 : ℚ) (fun i => Q.a i)
  b _ := 0

def initial : Vec (n+1) := OrbitClock.start Q.v

theorem guard_eq (x : Vec (n+1)) :
    (∀ i, Q.clockLoop.b i ≤ Chain.row (Q.clockLoop.G i) (liftZ x)) ↔
      0 ≤ ∑ i : Fin n, Q.a i * x i.succ := by
  simp only [clockLoop,Chain.row_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    zero_mul,zero_add,liftZ,forall_const]
  norm_cast

theorem step_eq : Q.clockLoop.step = OrbitClock.step Q.M Q.a := by
  funext x y
  apply propext
  rw [Integral.step,guard_eq,OrbitClock.step]
  apply and_congr_right
  intro _
  have zero : (Q.clockLoop.A *ᵥ x + Q.clockLoop.u) 0 = x 0 + 1 := by
    simp [clockLoop,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have more (i : Fin n) : (Q.clockLoop.A *ᵥ x + Q.clockLoop.u) i.succ =
      ∑ j : Fin n, Q.M i j * x j.succ := by
    simp [clockLoop,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  constructor
  · rintro rfl
    exact ⟨zero,more⟩
  · rintro ⟨time,iter⟩
    funext i
    cases i using Fin.cases with
    | zero => exact time.trans zero.symm
    | succ i => exact (iter i).trans (more i).symm

theorem edge_eq :
    edges Q.clockLoop.step {Q.initial} = OrbitClock.edges Q.M Q.a Q.v := by
  rw [step_eq]
  funext x y
  apply propext
  unfold edges OrbitClock.edges
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨u,init,run,last⟩ := (layer_iff _ _ _ _).mp h
    exact ⟨t,u,init,last,run⟩
  · rintro ⟨t,u,init,last,run⟩
    exact ⟨t,(layer_iff _ _ _ _).mpr ⟨u,init,run,last⟩⟩

theorem reverse64 :
    (HasDepth (edges Q.clockLoop.step {Q.initial}) ↔ ¬Q.Positive) ∧
    (Ranked (reached Q.clockLoop.loop (liftZ Q.initial)) ↔ ¬Q.Positive) ∧
    (Ranked (realEdges Q.clockLoop.loop (liftZ Q.initial)) ↔ ¬Q.Positive) := by
  have z : HasDepth (edges Q.clockLoop.step {Q.initial}) ↔ ¬Q.Positive := by
    rw [edge_eq]
    exact (OrbitClock.integer_iff _ _ _).1
  obtain ⟨a,b⟩ := Q.clockLoop.agree Q.initial
  exact ⟨z,a.symm.trans z,b.symm.trans z⟩

end Query

/-- One oracle call on a system with exactly one guard. Negate the answer. -/
def fromClock {D : Integral (n+1) 1 → Vec (n+1) → Prop}
    (ask : Integral (n+1) 1 → Vec (n+1) → Bool)
    (correct : ∀ P x, ask P x = true ↔ D P x)
    (eq : ∀ Q : Query n, D Q.clockLoop Q.initial ↔ ¬Q.Positive) : Oracle n where
  ask Q := !(ask Q.clockLoop Q.initial)
  correct Q := by rw [Bool.not_eq_true',← Bool.not_eq_true,correct,eq,not_not]

def fromInteger (ask : Integral (n+1) 1 → Vec (n+1) → Bool)
    (ok : ∀ P x, ask P x = true ↔ HasDepth (edges P.step {x})) : Oracle n :=
  fromClock ask ok (fun Q => Q.reverse64.1)

def fromRational (ask : Integral (n+1) 1 → Vec (n+1) → Bool)
    (ok : ∀ P x, ask P x = true ↔ Ranked (reached P.loop (liftZ x))) : Oracle n :=
  fromClock ask ok (fun Q => Q.reverse64.2.1)

def fromReal (ask : Integral (n+1) 1 → Vec (n+1) → Bool)
    (ok : ∀ P x, ask P x = true ↔ Ranked (realEdges P.loop (liftZ x))) : Oracle n :=
  fromClock ask ok (fun Q => Q.reverse64.2.2)

end SLC.SingleOrbit

