import SLC.Paper.RationalLP
import SLC.Paper.PolyReach
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Option

/-!
# Executable tests on path prefixes in Proposition 63

Use ((t+2)*n) rational scalar variables for a path with t+1 edges.
The extra observation may constrain the last source or its displacement.
No strict tests or enumeration of vertices are used by the algorithm.
-/

namespace SLC.Reachable.System
open Chain Finset
variable {n t : ℕ} {I J : Type}

abbrev Tape (n t : ℕ) := Fin ((t+2)*n) → ℚ

def decode (n t : ℕ) : Tape n t →ₗ[ℚ] (ℕ → State n ℚ) where
  toFun z j i := if h : j < t+2 then z (finProdFinEquiv (⟨j,h⟩,i)) else 0
  map_add' z w := by funext j i; by_cases h : j < t+2 <;> simp [h]
  map_smul' c z := by funext j i; by_cases h : j < t+2 <;> simp [h]

def pack (t : ℕ) (u : ℕ → State n ℚ) : Tape n t :=
  fun i => let ji : Fin (t+2) × Fin n := finProdFinEquiv.symm i
           u ji.1.val ji.2

theorem decode_pack (u : ℕ → State n ℚ) (j : ℕ) (hj : j ≤ t+1) :
    decode n t (pack t u) j = u j := by
  funext i
  simp [decode,pack,show j < t+2 by omega]

abbrev Observation (n : ℕ) := (ℕ → State n ℚ) →ₗ[ℚ] ℚ

def coefficients (t : ℕ) (f : Observation n) : Tape n t :=
  fun i => f (decode n t (Pi.single i 1))

theorem evaluate (f : Observation n) (z : Tape n t) :
    row (coefficients t f) z = f (decode n t z) := by
  have e : ∑ i, z i • (Pi.single i 1 : Tape n t) = z := by
    funext i
    simp [sum_apply,Pi.single_apply,mul_ite]
  have h := congrArg (fun w => f (decode n t w)) e
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [row_apply,coefficients,mul_comm] using h

variable (P : System n I J ℚ)
theorem pack_ok {u : ℕ → State n ℚ} (h : P.prefixAt t u) :
    P.prefixAt t (decode n t (pack t u)) := by
  obtain ⟨init,run⟩ := (P.prefix_iff _ _).mp h
  apply (P.prefix_iff _ _).mpr
  refine ⟨?_,fun j hj => ?_⟩
  · rwa [decode_pack _ _ (Nat.zero_le _)]
  · rw [decode_pack _ _ hj.le,decode_pack _ _ hj]
    exact run j hj

variable [Fintype I] [Fintype J]

def path (t : ℕ) : Bool :=
  RationalLP.check ((t+2)*n) (fun i => coefficients t (P.rows t i)) (P.rhs t)

theorem path_iff (t : ℕ) : P.path t = true ↔ ∃ u, P.prefixAt t u := by
  rw [path,RationalLP.check_iff,RationalLP.Feasible]
  simp only [evaluate]
  exact ⟨fun ⟨z,h⟩ => ⟨_,h⟩,fun ⟨u,h⟩ => ⟨pack t u,P.pack_ok h⟩⟩

def extra (t : ℕ) (L : Observation n) (b : ℚ) : Bool :=
  RationalLP.check ((t+2)*n)
    (fun i : Option (Index I J t) => coefficients t (i.elim L (P.rows t)))
    (fun i => i.elim b (P.rhs t))

theorem extra_iff (t : ℕ) (L : Observation n) (b : ℚ)
    (depends : ∀ u v, u t = v t → u (t+1) = v (t+1) → L u = L v) :
    P.extra t L b = true ↔ ∃ u, P.prefixAt t u ∧ b ≤ L u := by
  rw [extra,RationalLP.check_iff,RationalLP.Feasible]
  simp only [evaluate]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨decode n t z,fun i => h (some i),h none⟩
  · rintro ⟨u,h,ok⟩
    refine ⟨pack t u,?_⟩
    rintro (_|i)
    · change b ≤ L (decode n t (pack t u))
      rwa [depends _ u (decode_pack _ _ (by omega)) (decode_pack _ _ le_rfl)]
    · exact P.pack_ok h i

/-- No reachable prefix violates either margin. -/
def margins (t : ℕ) (a : State n ℚ) (b : ℚ) : Bool :=
  !(P.extra t (-read t a) b) && !(P.extra t (read (t+1) a - read t a) 0)

theorem margins_iff (t : ℕ) (a : State n ℚ) (b : ℚ) :
    P.margins t a b = true ↔ ∀ u, P.prefixAt t u →
      0 < row a (u t) + b ∧ 0 < row a (u t) - row a (u (t+1)) := by
  have src := P.extra_iff t (-read t a) b (by
    intro u v e _
    change -row a (u t) = -row a (v t)
    rw [e])
  have dis := P.extra_iff t (read (t+1) a - read t a) 0 (by
    intro u v e f
    change row a (u (t+1)) - row a (u t) = row a (v (t+1)) - row a (v t)
    rw [e,f])
  simp only [margins,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,src,dis]
  constructor
  · rintro ⟨p,q⟩ u hu
    constructor
    · by_contra! bad
      apply p
      refine ⟨u,hu,?_⟩
      change b ≤ -row a (u t)
      linarith only [bad]
    · by_contra! bad
      apply q
      refine ⟨u,hu,?_⟩
      change 0 ≤ row a (u (t+1)) - row a (u t)
      linarith only [bad]
  · intro h
    constructor
    · rintro ⟨u,hu,bad⟩
      change b ≤ -row a (u t) at bad
      linarith only [(h u hu).1,bad]
    · rintro ⟨u,hu,bad⟩
      change 0 ≤ row a (u (t+1)) - row a (u t) at bad
      linarith only [(h u hu).2,bad]

end SLC.Reachable.System
