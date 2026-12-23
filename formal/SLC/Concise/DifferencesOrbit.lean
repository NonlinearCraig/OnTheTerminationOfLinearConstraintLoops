import SLC.Concise.Differences
import Mathlib.Algebra.Module.LinearMap.End

/-!
# The quotient and residual orbit tests of Proposition 68

The closure test works with the projected one-step map, including the
zero-dimensional quotient. Forward differences use the nilpotent and
unipotent factors of the period map. No power matrix is substituted into
the input rows of the residual test.
-/

namespace SLC.Concise.Differences

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

def Orbit (T : X →ₗ[ℚ] X) (d x : ℕ → X) : Prop := ∀ t, x (t+1) = T (x t) + d t

variable {T : X →ₗ[ℚ] X} {d x u : ℕ → X} {q : ℕ}

theorem difference (h : Orbit T d x) (g : Orbit T d u) (t : ℕ) :
    x t - u t = (T^t) (x 0 - u 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [h t,g t,add_sub_add_right_eq_sub,← map_sub,ih,pow_succ',Module.End.mul_apply]

/-- Project each individual update using R T = D R. -/
theorem project (R : X →ₗ[ℚ] Y) (D : Y →ₗ[ℚ] Y)
    (comm : ∀ z, R (T z) = D (R z)) (h : Orbit T d x) :
    Orbit D (fun t => R (d t)) (fun t => R (x t)) := by
  intro t
  dsimp only
  rw [h t,map_add,comm]

/-- Checking one period is enough to enforce equality to a specified
periodic particular solution when the period map has no fixed direction. -/
theorem closes_iff (h : Orbit T d x) (g : Orbit T d u) (cyclic : u q = u 0)
    (unique : ∀ v, (T^q) v = v → v = 0) :
    x q = x 0 ↔ x 0 = u 0 := by
  have e := difference h g q
  rw [cyclic] at e
  constructor
  · intro returnToStart
    rw [returnToStart] at e
    exact sub_eq_zero.mp (unique _ e.symm)
  · intro same
    rw [same,sub_self,map_zero] at e
    exact (sub_eq_zero.mp e).trans same.symm

theorem repeats (h : Orbit T d x) (per : ∀ t, d (t+q) = d t) (close : x q = x 0) :
    ∀ t, x (t+q) = x t := by
  intro t
  induction t with
  | zero => simpa using close
  | succ t ih => rw [Nat.succ_add,h,h t,per,ih]

/-- The forcing cancels after a shift of one whole period. -/
theorem advance (h : Orbit T d x) (per : ∀ t, d (t+q) = d t) (t : ℕ) :
    x (t+q) - x t = (T^t) (x q - x 0) := by
  have g : Orbit T d (fun n => x (n+q)) := by
    intro n
    change x (n.succ+q) = T (x (n+q)) + d n
    rw [Nat.succ_add,h,per]
  simpa using difference g h t

def residual (x : ℕ → X) (a : X →ₗ[ℚ] ℚ) (g : Seq) : Seq :=
  fun j => a (x j) - g j

/-- The order k+1 difference of a sampled residual is obtained by
applying k powers of the difference of the period map and the identity. -/
theorem formula (h : Orbit T d x) (per : ∀ t, d (t+q) = d t)
    (a : X →ₗ[ℚ] ℚ) (g : Seq) (pg : ∀ t, g (t+q) = g t) (i : Fin q) (n k j : ℕ) :
    delta^[k+1] (phase n i (residual x a g)) j =
      a (((T^q-1)^k) ((T^(i.val+q*(n+1+j))) (x q-x 0))) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,Module.End.one_apply,Function.iterate_one]
    simp only [delta,phase,residual,← Nat.add_assoc (n+1) j 1,
      Nat.mul_add q (n+1+j) 1,Nat.mul_one,← Nat.add_assoc,pg]
    rw [sub_sub_sub_cancel_right,← map_sub,advance h per]
  | succ k ih =>
    rw [Function.iterate_succ_apply',delta,ih,ih,← map_sub,← map_sub,pow_succ (T^q-1),
      Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply]
    rw [show i.val+q*(n+1+(j+1)) = q+(i.val+q*(n+1+j)) by
      rw [← Nat.add_assoc (n+1),Nat.mul_succ]; omega,pow_add,Module.End.mul_apply]

/-- Algebraic hypothesis on the non-growing summand. It is equivalent
to annihilation by the product (X−1)^n X^n on the period map. -/
def Annihilates (T : X →ₗ[ℚ] X) (q n : ℕ) : Prop :=
  ∀ y, ((T^q-1)^n) (((T^q)^n) y) = 0

theorem residual_degree (h : Orbit T d x) (per : ∀ t, d (t+q) = d t) {n : ℕ}
    (kill : Annihilates T q n) (a : X →ₗ[ℚ] ℚ) (g : Seq) (pg : ∀ t, g (t+q) = g t)
    (i : Fin q) : Degree n (phase n i (residual x a g)) := by
  funext j
  rw [formula h per a g pg i n n j,
    show i.val+q*(n+1+j) = q*n + (i.val+q*(1+j)) by
      rw [Nat.add_assoc n,Nat.mul_add]; omega,
    pow_add,Module.End.mul_apply,pow_mul,kill _,map_zero]
  rfl

theorem residual_test {I : Type} [Fintype I] (hq : 0 < q)
    (h : Orbit T d x) (per : ∀ t, d (t+q) = d t) {n : ℕ} (kill : Annihilates T q n)
    (a : I → X →ₗ[ℚ] ℚ) (g : I → Seq) (pg : ∀ i t, g i (t+q) = g i t) :
    (∃ N, ∀ t ≥ N, ∀ i, g i t ≤ a i (x t)) ↔
      ∀ i (b : Fin q), 0 ≤ last n (phase n b (residual x (a i) (g i))) := by
  simpa only [residual,sub_nonneg] using
    all_phases hq (fun i => residual x (a i) (g i))
      (fun i => residual_degree h per kill (a i) (g i) (pg i))

end SLC.Concise.Differences
