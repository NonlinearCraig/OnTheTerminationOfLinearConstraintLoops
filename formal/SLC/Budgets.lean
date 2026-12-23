import Std

/-!
# Exact visits and two budgets

This module covers Lemma 2 and the budget part of Theorem 6 in
`integer-termination.tex`. The base relation already includes all guards
and updates on the simulation coordinates. Its states include control.
The map `mark` records only whether control is at P, Q or elsewhere.

A visit is exact when its weight vanishes. Uniqueness of the two exact
states is needed only for the endpoint reduction in Section 2.
-/

namespace SLC.Budgets

variable {S : Type}

/-- Only the two distinguished vertices affect the updates. -/
inductive Mark where
  | P | Q | other
  deriving DecidableEq

structure Graph (S : Type) where
  edge : S → S → Prop
  mark : S → Mark
  weight : S → Nat

/-- In the application, the clock and counter guards imply that
`weight x = 0` holds exactly when the simulation vector vanishes. -/
def Graph.Exact (G : Graph S) (j : Mark) (x : S) : Prop :=
  G.mark x = j ∧ G.weight x = 0

def Graph.delta (G : Graph S) (j : Mark) (x : S) : Int :=
  -1 + (if G.mark x = j then 3 else 0) - 3 * (G.weight x : Int)

structure State (S : Type) where
  base : S
  u : Int
  v : Int

/-- Both guards are imposed at both endpoints. -/
structure Graph.Step (G : Graph S) (x y : State S) : Prop where
  edge : G.edge x.base y.base
  u0 : 0 ≤ x.u
  v0 : 0 ≤ x.v
  u1 : 0 ≤ y.u
  v1 : 0 ≤ y.v
  du : y.u = x.u + G.delta .P x.base
  dv : y.v = x.v + G.delta .Q x.base

variable {G : Graph S}

/-- Lemma 2, the increments on waits. All outgoing edges from the same
exact state have these increments, including the return from Q to P. -/
theorem waiting_increments {p q : S} (hp : G.Exact .P p) (hq : G.Exact .Q q) :
    (G.delta .P p, G.delta .Q p) = (2, -1) ∧
    (G.delta .P q, G.delta .Q q) = (-1, 2) := by
  simp [Graph.delta, hp.1, hp.2, hq.1, hq.2]

private theorem loss {x : S} {j : Mark} (h : ¬ G.Exact j x) :
    G.delta j x ≤ -1 := by
  unfold Graph.delta
  split
  · next he =>
      have : G.weight x ≠ 0 := fun hw => h ⟨he, hw⟩
      omega
  · omega

/-- A quantitative version of the descent argument. -/
private theorem next_visit (G : Graph S) (j : Mark) (x : Nat → S) (b : Nat → Int)
    (guard : ∀ i, 0 ≤ b i) (update : ∀ i, b (i+1) = b i + G.delta j (x i))
    (t : Nat) : ∃ n, t ≤ n ∧ (n : Int) ≤ t + b t ∧ G.Exact j (x n) := by
  apply Classical.byContradiction
  intro hn
  have drop : ∀ k : Nat, (k : Int) ≤ b t + 1 → b (t+k) ≤ b t - k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hle := ih (by omega)
      have hmiss : ¬ G.Exact j (x (t+k)) :=
        fun hx => hn ⟨t+k, by omega, by omega, hx⟩
      have hdrop := loss hmiss
      rw [← Nat.add_assoc, update]
      omega
  have hd := drop ((b t).toNat + 1) (by have := guard t; omega)
  have := guard (t + ((b t).toNat + 1))
  omega

/-- Lemma 2. Starting at any time, each exact visit occurs within
the current value of its own budget, even on a run with an arbitrary start. -/
theorem exact_visits {x : Nat → State S} (run : ∀ i, G.Step (x i) (x (i+1))) (t : Nat) :
    (∃ n, t ≤ n ∧ (n : Int) ≤ t + (x t).u ∧ G.Exact .P (x n).base) ∧
    (∃ n, t ≤ n ∧ (n : Int) ≤ t + (x t).v ∧ G.Exact .Q (x n).base) :=
  ⟨next_visit G .P (fun i => (x i).base) (fun i => (x i).u)
      (fun i => (run i).u0) (fun i => (run i).du) t,
   next_visit G .Q (fun i => (x i).base) (fun i => (x i).v)
      (fun i => (run i).v0) (fun i => (run i).dv) t⟩

/-- A finite path, allowing the empty path. -/
inductive Walk (R : S → S → Prop) : S → S → Prop where
  | nil (x : S) : Walk R x x
  | cons {x y z : S} : R x y → Walk R y z → Walk R x z

/-- The first edge makes the length strictly positive. -/
def Cycle (R : S → S → Prop) : Prop :=
  ∃ x y, R x y ∧ Walk R y x

def InfiniteRun (R : S → S → Prop) : Prop :=
  ∃ x : Nat → S, ∀ i, R (x i) (x (i+1))

variable {R : S → S → Prop}

theorem Cycle.infinite (cycle : Cycle R) : InfiniteRun R := by
  obtain ⟨p, q, step, path⟩ := cycle
  let T := {s : S // Walk R s p}
  have successor (s : T) : ∃ t : T, R s.val t.val := by
    obtain ⟨s, h⟩ := s
    cases h with
    | nil => exact ⟨⟨q, path⟩, step⟩
    | cons e h => exact ⟨⟨_, h⟩, e⟩
  let next : T → T := fun s => Classical.choose (successor s)
  let run : Nat → T := Nat.rec ⟨p, .nil p⟩ (fun _ s => next s)
  exact ⟨fun i => (run i).val, fun i => Classical.choose_spec (successor (run i))⟩

private theorem segment {x : Nat → S} (run : ∀ i, R (x i) (x (i+1)))
    (n k : Nat) : Walk R (x n) (x (n+k)) := by
  induction k generalizing n with
  | zero => exact .nil _
  | succ k ih =>
    rw [show n + k.succ = (n+1)+k by omega]
    exact .cons (run n) (ih (n+1))

/-- Extract a segment in the required order without assuming any condition
on the initial state or any branching bound. -/
theorem exact_segment (run : InfiniteRun G.Step) :
    ∃ p q, G.Exact .P p ∧ G.Exact .Q q ∧ Walk G.edge p q := by
  obtain ⟨x, hx⟩ := run
  obtain ⟨n, _, _, hp⟩ := (exact_visits hx 0).1
  obtain ⟨m, hmn, _, hq⟩ := (exact_visits hx (n+1)).2
  refine ⟨_, _, hp, hq, ?_⟩
  have path := segment (x := fun i => (x i).base) (fun i => (hx i).edge) n (m-n)
  rwa [show n + (m-n) = m by omega] at path

/-- Hypotheses on the unbudgeted control graph in the direct reduction.
The two distinguished states are unique at weight zero. The absence
of a one-edge shortcut is guaranteed by the preparation steps. -/
structure Endpoints (G : Graph S) (p q : S) : Prop where
  exactP : ∀ x, G.Exact .P x ↔ x = p
  exactQ : ∀ x, G.Exact .Q x ↔ x = q
  waitP : G.edge p p
  waitQ : G.edge q q
  back : G.edge q p
  noShortcut : ¬ G.edge p q

variable {p q : S}

private theorem Walk.append {x y z : S} (h : Walk R x y) (k : Walk R y z) :
    Walk R x z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

/- Measure net budget costs in units of the two waits (2,-1) and (-1,2).
A route of cost (a,b) has net change (-2a+b,a-2b). Its reserve r works
for every prefix of the walk. This lets us compose routes without
assuming that a nonnegative final balance suffices. -/
private def Route (G : Graph S) (x y : S) (a b : Int) : Prop :=
  ∃ r : Int, 0 ≤ r ∧ ∀ u v : Int, r ≤ u → r ≤ v →
    Walk G.Step ⟨x, u, v⟩ ⟨y, u - 2*a + b, v + a - 2*b⟩

private theorem Route.nil (G : Graph S) (x : S) : Route G x x 0 0 := by
  refine ⟨0, by decide, fun u v _ _ => ?_⟩
  simpa using Walk.nil (R := G.Step) (State.mk x u v)

private theorem Route.single {x y : S} {a b : Int} (e : G.edge x y)
    (hu : G.delta .P x = -2*a + b) (hv : G.delta .Q x = a - 2*b) :
    Route G x y a b := by
  refine ⟨max 0 (max (2*a - b) (2*b - a)), by omega, ?_⟩
  intro u v u0 v0
  apply Walk.cons (y := ⟨y, u - 2*a + b, v + a - 2*b⟩)
  · constructor
    · exact e
    all_goals dsimp; omega
  · exact .nil _

private theorem Route.append {x y z : S} {a b c d : Int}
    (h : Route G x y a b) (k : Route G y z c d) :
    Route G x z (a+c) (b+d) := by
  obtain ⟨r, hr, f⟩ := h
  obtain ⟨s, _, g⟩ := k
  refine ⟨max r (max (s + 2*a - b) (s + 2*b - a)), by omega, ?_⟩
  intro u v hu hv
  have w := (f u v (by omega) (by omega)).append
    (g (u - 2*a + b) (v + a - 2*b) (by omega) (by omega))
  rwa [show u - 2*a + b - 2*c + d = u - 2*(a+c) + (b+d) by omega,
       show v + a - 2*b + c - 2*d = v + (a+c) - 2*(b+d) by omega] at w

private theorem Route.iterate {x : S} {a b : Int} (h : Route G x x a b)
    (n : Nat) : Route G x x (n*a) (n*b) := by
  induction n with
  | zero => simpa using Route.nil G x
  | succ n ih =>
    simpa only [Int.natCast_succ, Int.add_mul, Int.one_mul] using ih.append h

private theorem at_P {y : S} (h : G.Exact .P p) (e : G.edge p y) :
    Route G p y (-1) 0 := by
  apply Route.single e <;> simp [Graph.delta, h.1, h.2]

private theorem at_Q {y : S} (h : G.Exact .Q q) (e : G.edge q y) :
    Route G q y 0 (-1) := by
  apply Route.single e <;> simp [Graph.delta, h.1, h.2]

/-- Even visits to the right label with nonzero weight cost at least
one unit in each wait direction. -/
private theorem interior {x y : S} (e : G.edge x y)
    (hp : ¬ G.Exact .P x) (hq : ¬ G.Exact .Q x) :
    ∃ a b : Int, 1 ≤ a ∧ 1 ≤ b ∧ Route G x y a b := by
  let w : Int := G.weight x
  cases hm : G.mark x with
  | P =>
    have : G.weight x ≠ 0 := fun he => hp ⟨hm, he⟩
    refine ⟨3*w-1, 3*w, by omega, by omega, ?_⟩
    apply Route.single e <;> simp [Graph.delta, hm, w] <;> omega
  | Q =>
    have : G.weight x ≠ 0 := fun he => hq ⟨hm, he⟩
    refine ⟨3*w, 3*w-1, by omega, by omega, ?_⟩
    apply Route.single e <;> simp [Graph.delta, hm, w] <;> omega
  | other =>
    refine ⟨1+3*w, 1+3*w, by omega, by omega, ?_⟩
    apply Route.single e <;> simp [Graph.delta, hm, w] <;> omega

/- Search a finite path backwards. Either a P-to-Q segment is already
available, or the untrimmed suffix reaches Q without a visit to P. Stop
a suffix at an exact Q. At an exact P, use the absence of a shortcut
to show that its successor still has at least one interior step to pay. -/
private theorem trim {x y : S} (h : Endpoints G p q) (path : Walk G.edge x y) :
    y = q →
      (∃ a b : Int, 0 ≤ a ∧ 1 ≤ b ∧ Route G p q a b) ∨
      (x ≠ p ∧ ∃ a b : Int, 0 ≤ a ∧ 0 ≤ b ∧
        (x ≠ q → 1 ≤ a ∧ 1 ≤ b) ∧ Route G x q a b) := by
  have hp := (h.exactP p).mpr rfl
  have hq := (h.exactQ q).mpr rfl
  have hne : q ≠ p := by
    intro eq
    have hm := hp.1
    rw [← eq, hq.1] at hm
    contradiction
  induction path with
  | nil x =>
    intro he
    subst x
    exact .inr ⟨hne, 0, 0, by decide, by decide, fun hn => (hn rfl).elim, Route.nil G q⟩
  | @cons x y z e _ ih =>
    intro he
    rcases ih he with done | ⟨_, a, b, ha, hb, pos, tail⟩
    · exact .inl done
    by_cases xp : x = p
    · subst x
      have yq : y ≠ q := fun eq => h.noShortcut (eq ▸ e)
      have := pos yq
      exact .inl ⟨-1+a, 0+b, by omega, by omega, (at_P hp e).append tail⟩
    by_cases xq : x = q
    · subst x
      exact .inr ⟨hne, 0, 0, by decide, by decide, fun hn => (hn rfl).elim, Route.nil G q⟩
    obtain ⟨c, d, hc, hd, step⟩ := interior e
      (fun hx => xp ((h.exactP x).mp hx)) (fun hx => xq ((h.exactQ x).mp hx))
    exact .inr ⟨xp, c+a, d+b, by omega, by omega, fun _ => by omega, step.append tail⟩

/-- Lift an arbitrary finite path between the two exact endpoints to a
positive cycle. The cycle includes waits and the actual return edge.
Only one pair of finite initial balances is used. -/
theorem cycle_of_path (h : Endpoints G p q) (path : Walk G.edge p q) :
    Cycle G.Step := by
  obtain ⟨a, b, ha, hb, route⟩ := (trim h path rfl).resolve_right (fun hn => hn.1 rfl)
  have hp := (h.exactP p).mpr rfl
  have hq := (h.exactQ q).mpr rfl
  -- Use a waits at P and b-1 waits at Q. The return edge supplies the last Q unit.
  have wp := (at_P hp h.waitP).iterate a.toNat
  have wq := (at_Q hq h.waitQ).iterate (b-1).toNat
  have walk := (wp.append route).append wq
  simp only [Int.mul_neg, Int.mul_one, Int.mul_zero] at walk
  rw [show -(a.toNat : Int) + a + 0 = 0 by omega,
      show (0 : Int) + b + -((b-1).toNat : Int) = 1 by omega] at walk
  obtain ⟨r, hr, run⟩ := walk
  have back : G.Step ⟨q, r+1, r⟩ ⟨p, r, r+2⟩ := by
    constructor
    · exact h.back
    all_goals simp [Graph.delta, hq.1, hq.2] <;> omega
  refine ⟨_, _, back, ?_⟩
  simpa using run r (r+2) (by omega) (by omega)

/-- The reverse direction of the budget reduction, valid from a free start. -/
theorem path_of_infinite (h : Endpoints G p q) (run : InfiniteRun G.Step) :
    Walk G.edge p q := by
  obtain ⟨x, y, hp, hq, path⟩ := exact_segment run
  rwa [(h.exactP x).mp hp, (h.exactQ y).mp hq] at path

/-- The budget part of Theorem 6, before encoding the graph by selectors. -/
theorem budget_reduction (h : Endpoints G p q) :
    (Walk G.edge p q ↔ Cycle G.Step) ∧ (Cycle G.Step ↔ InfiniteRun G.Step) :=
  ⟨⟨cycle_of_path h, fun c => path_of_infinite h c.infinite⟩,
   ⟨Cycle.infinite, fun r => cycle_of_path h (path_of_infinite h r)⟩⟩

end SLC.Budgets
