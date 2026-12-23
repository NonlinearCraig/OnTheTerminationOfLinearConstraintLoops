import SLC.Family

/-!
# Returning from actual graph runs to the trial semantics

The verification obligations for a concrete graph are local. Extract one
completed round on the given run after an exact P visit. In the other
direction, produce a positive walk for each pair of consecutive scheduled
boundary states. This module iterates the extraction and concatenates the
walks. Acyclicity follows from the velocity formula applied to a periodic
execution of a putative cycle.
-/

namespace SLC.RoundGraph

open SLC.Budgets (Walk Cycle)
open SLC.Pulses (State run)

variable {X Y : Type} {R : X → X → Prop}

/-- The segment has at least one edge. -/
def Positive (R : X → X → Prop) (x y : X) : Prop :=
  ∃ z, R x z ∧ Walk R z y

private theorem path_of_walk {x y : X} (w : Walk R x y) :
    ∃ n, ∃ z : ℕ → X, z 0 = x ∧ z n = y ∧ ∀ i < n, R (z i) (z (i+1)) := by
  induction w with
  | nil x => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @cons x y z e _ ih =>
    obtain ⟨n,f,h0,hn,h⟩ := ih
    refine ⟨n+1, fun t => Nat.casesOn (motive := fun _ => X) t x f, rfl, hn, ?_⟩
    rintro (_|i) hi
    · change R x (f 0)
      rwa [h0]
    · exact h i (by omega)

theorem Positive.path {x y : X} (w : Positive R x y) :
    ∃ n, ∃ z : ℕ → X, 0 < n ∧ z 0 = x ∧ z n = y ∧ ∀ i < n, R (z i) (z (i+1)) := by
  obtain ⟨u,e,h⟩ := w
  obtain ⟨n,f,h0,hn,h⟩ := path_of_walk h
  refine ⟨n+1, fun t => Nat.casesOn (motive := fun _ => X) t x f, Nat.succ_pos _, rfl, hn, ?_⟩
  rintro (_|i) hi
  · change R x (f 0)
    rwa [h0]
  · exact h i (by omega)

private def start (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => start n i + n i

/-- Glue the chosen finite walks. The conclusion keeps all boundary
states at strictly increasing times on the same infinite run. -/
theorem concatenate (b : ℕ → X) (legs : ∀ i, Positive R (b i) (b (i+1))) :
    ∃ x : ℕ → X, ∃ time : ℕ → ℕ, time 0 = 0 ∧ StrictMono time ∧
      (∀ i, x (time i) = b i) ∧ ∀ t, R (x t) (x (t+1)) := by
  choose n z hpos h0 hn step using fun i => (legs i).path
  have inc : StrictMono (start n) := strictMono_nat_of_lt_succ fun i => by
    change start n i < start n i + n i
    exact Nat.lt_add_of_pos_right (hpos i)
  have segment (t : ℕ) : ∃ i, start n i ≤ t ∧ t < start n (i+1) := by
    induction t with
    | zero => exact ⟨0, le_rfl, inc (Nat.zero_lt_one)⟩
    | succ t ih =>
      obtain ⟨i,h₁,h₂⟩ := ih
      by_cases eq : t+1 = start n (i+1)
      · exact ⟨i+1, eq.ge, eq ▸ inc (Nat.lt_succ_self _)⟩
      · exact ⟨i,by omega,by omega⟩
  have seg := segment
  choose idx hleft hright using seg
  let x (t : ℕ) := z (idx t) (t - start n (idx t))
  have at_time {i t : ℕ} (a : start n i ≤ t) (b : t < start n (i+1)) :
      x t = z i (t - start n i) := by
    have l : i < idx t + 1 := inc.lt_iff_lt.mp (a.trans_lt (hright t))
    have r : idx t < i+1 := inc.lt_iff_lt.mp ((hleft t).trans_lt b)
    unfold x
    rw [show idx t = i by omega]
  have hits (i : ℕ) : x (start n i) = b i := by
    rw [at_time le_rfl (inc (Nat.lt_succ_self _)), Nat.sub_self, h0]
  refine ⟨x,start n,rfl,inc,hits,fun t => ?_⟩
  obtain ⟨i,l,r⟩ := segment t
  have len : start n (i+1) = start n i + n i := rfl
  have endpt : x (t+1) = z i (t - start n i + 1) := by
    by_cases eq : t+1 = start n (i+1)
    · rw [show t - start n i + 1 = n i by omega, hn, eq, hits]
    · rw [at_time (i := i) (by omega) (by omega), show t+1-start n i = t-start n i+1 by omega]
  rw [endpt, at_time l r]
  exact step i _ (by omega)

theorem nontermination_of_walks (b : ℕ → X)
    (legs : ∀ i, Positive R (b i) (b (i+1))) : Nontermination R := by
  obtain ⟨x,_,_,_,_,h⟩ := concatenate b legs
  exact ⟨_,x,rfl,h⟩

private theorem finite_lower (f : ℕ → ℤ) (n : ℕ) : ∃ L, ∀ i < n, L ≤ f i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨min L (f n), fun i hi => ?_⟩
    by_cases e : i = n
    · rw [e]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i (by omega))

/-- Repeating a positive cycle gives a genuinely periodic run. Any
integer observable on it has a lower bound. -/
theorem periodic (c : Cycle R) (f : X → ℤ) :
    ∃ x : ℕ → X, ∃ n : ℕ, ∃ L : ℤ, 0 < n ∧ (∀ t, x (t+n) = x t) ∧
      (∀ t, L ≤ f (x t)) ∧ ∀ t, R (x t) (x (t+1)) := by
  obtain ⟨s,w⟩ := c
  obtain ⟨n,z,hn,h0,hend,steps⟩ := Positive.path (R := R) (x := s) (y := s) w
  obtain ⟨L,lo⟩ := finite_lower (f ∘ z) n
  refine ⟨fun t => z (t % n), n, L, hn, fun t => by simp,
    fun t => lo _ (Nat.mod_lt t hn), fun t => ?_⟩
  have ht := Nat.mod_lt t hn
  have eq : z ((t+1) % n) = z (t % n + 1) := by
    rw [← Nat.mod_add_mod t n 1]
    by_cases e : t % n + 1 = n
    · rw [e, Nat.mod_self, h0, hend]
    · rw [Nat.mod_eq_of_lt (by omega : t % n + 1 < n)]
  change R (z (t % n)) (z ((t+1)%n))
  rw [eq]
  exact steps _ ht

/-! ## Observations on one round -/

structure View (X : Type) where
  P : X → Prop
  B : X → ℕ
  state : X → State

/-- e is the chosen input, t the actual number of simulated steps, and
total the sum of registers at clearing. pre and post include all waits. -/
structure Trial where
  e : ℕ
  t : ℕ
  total : ℕ
  pre : ℕ
  post : ℕ

def Trial.word (a : Trial) (p r : ℕ) : List ℤ :=
  Pulses.word a.pre (Pulses.duration (Pulses.capacity p a.e a.t a.total r)) a.post

theorem Trial.positive (a : Trial) (p r : ℕ) : 0 < (a.word p r).length := by
  rw [Trial.word, Pulses.word_length]
  omega

/-- A single completed round. The return time is determined by the
length of the acceleration word on the actual run. -/
structure Return (V : View X) (p r : ℕ) (valid : ℕ → ℕ → Prop)
    (a : Trial) (x y : X) : Prop where
  back : V.P y
  same : V.B y = V.B x
  input : a.e ≤ V.B x
  registers : a.total ≤ 2*a.e + p + a.t
  trial : valid a.e a.t
  pulse : V.state y = run (V.state x) (a.word p r)
  safe : ∀ j ≤ (a.word p r).length, 0 ≤ (run (V.state x) ((a.word p r).take j)).Z

variable {V : View X} {p r : ℕ} {valid : ℕ → ℕ → Prop}

theorem Return.velocity {a : Trial} {x y : X} (h : Return V p r valid a x y) :
    (V.state y).b = (V.state x).b - 1 := by
  rw [h.pulse]
  exact (Pulses.round_area _ _ _ _).1

/-- Derive the last two fields of Return from the two pulse coordinates
on the successive edges of a segment. -/
theorem pulse_of_steps (s : ℕ → State) (w : List ℤ)
    (guard : ∀ j ≤ w.length, 0 ≤ (s j).Z)
    (update : ∀ j, ∀ hj : j < w.length, s (j+1) = (s j).step w[j]) :
    s w.length = run (s 0) w ∧ ∀ j ≤ w.length, 0 ≤ (run (s 0) (w.take j)).Z := by
  have follow (j : ℕ) (hj : j ≤ w.length) : s j = run (s 0) (w.take j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [update j hj, List.take_succ_eq_append_getElem hj, Pulses.run_append,
        ← ih (by omega)]
      rfl
  exact ⟨by simpa using follow w.length le_rfl,
    fun j hj => by rw [← follow j hj]; exact guard j hj⟩

def Visits (R : X → X → Prop) (P : X → Prop) : Prop :=
  ∀ x : ℕ → X, (∀ t, R (x t) (x (t+1))) → ∃ t, P (x t)

/-- Exact visitation follows from a projection preserving the two guarded
budget updates. The other coordinates may be arbitrary. -/
theorem visits_of_budgets {G : Budgets.Graph Y} (π : X → Budgets.State Y)
    (step : ∀ x y, R x y → G.Step (π x) (π y))
    (atP : ∀ x, G.Exact .P (π x).base → V.P x) : Visits R V.P := by
  intro x run
  have h (i : ℕ) : G.Step ((π ∘ x) i) ((π ∘ x) (i+1)) := step _ _ (run i)
  obtain ⟨n,_,_,hp⟩ := (Budgets.exact_visits h 0).1
  exact ⟨n,atP _ hp⟩

/-- The hypothesis concerns one return on an arbitrary infinite run
starting at P. It imposes no conditions on other starting states. -/
def Next (R : X → X → Prop) (V : View X) (p r : ℕ) (valid : ℕ → ℕ → Prop) : Prop :=
  ∀ x : ℕ → X, (∀ t, R (x t) (x (t+1))) → V.P (x 0) →
    ∃ a : Trial, Return V p r valid a (x 0) (x (a.word p r).length)

structure Reads (R : X → X → Prop) (V : View X) (p r : ℕ) (valid : ℕ → ℕ → Prop) : Prop where
  visits : Visits R V.P
  next : Next R V p r valid

/-- An exact Q visit ends the forward part. The first exact P visit
after Q ends the round. Waiting at either endpoint is permitted. -/
structure Tour (P Q : X → Prop) (x : ℕ → X) (q n : ℕ) : Prop where
  startP : P (x 0)
  positive : 0 < q
  atQ : Q (x q)
  firstQ : ∀ j, 0 < j → j < q → ¬Q (x j)
  later : q < n
  endP : P (x n)
  firstP : ∀ j, q < j → j < n → ¬P (x j)

private theorem first_after {P : X → Prop} (vis : Visits R P)
    {x : ℕ → X} (hx : ∀ j, R (x j) (x (j+1))) (cut : ℕ) :
    ∃ n, cut < n ∧ P (x n) ∧ ∀ j, cut < j → j < n → ¬P (x j) := by
  classical
  obtain ⟨i,h⟩ := vis (fun t => x (cut+1+t)) fun t => hx (cut+1+t)
  have ex : ∃ n, cut < n ∧ P (x n) := ⟨_, by omega, h⟩
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2,
    fun _ hj lt hp => Nat.find_min ex lt ⟨hj,hp⟩⟩

/-- It suffices to check a finite tour when exact visits to both
endpoints are forced. No liveness theorem is required of the tour. -/
theorem Reads.of_tours {Q : X → Prop} (hp : Visits R V.P) (hq : Visits R Q)
    (read : ∀ (x : ℕ → X) (q n : ℕ), (∀ t < n, R (x t) (x (t+1))) →
      Tour V.P Q x q n → ∃ a : Trial, (a.word p r).length = n ∧
        Return V p r valid a (x 0) (x n)) : Reads R V p r valid := by
  refine ⟨hp,fun x hx h0 => ?_⟩
  obtain ⟨q,pos,aq,fq⟩ := first_after hq hx 0
  obtain ⟨n,lt,ap,fp⟩ := first_after hp hx q
  obtain ⟨a,eq,ret⟩ := read x q n (fun t _ => hx t) ⟨h0,pos,aq,fq,lt,ap,fp⟩
  exact ⟨a,by rw [eq]; exact ret⟩

/-- A projection to the two budgets discharges both visit premises. -/
theorem Reads.of_budget_tours {G : Budgets.Graph Y} (π : X → Budgets.State Y)
    (step : ∀ x y, R x y → G.Step (π x) (π y))
    (atP : ∀ x, G.Exact .P (π x).base → V.P x)
    (read : ∀ (x : ℕ → X) (q n : ℕ), (∀ t < n, R (x t) (x (t+1))) →
      Tour V.P (fun z => G.Exact .Q (π z).base) x q n →
        ∃ a : Trial, (a.word p r).length = n ∧ Return V p r valid a (x 0) (x n)) :
    Reads R V p r valid := by
  apply Reads.of_tours (visits_of_budgets π step atP) _ read
  intro x hx
  have h (i : ℕ) : G.Step ((π ∘ x) i) ((π ∘ x) (i+1)) := step _ _ (hx i)
  obtain ⟨n,_,_,hq⟩ := (Budgets.exact_visits h 0).2
  exact ⟨n,hq⟩

namespace Reads

variable (h : Reads R V p r valid)
include h

/-- Choose the successive actual return times. The initial time may be
strictly positive since nontermination allows arbitrary starts. -/
theorem returns (x : ℕ → X) (hx : ∀ j, R (x j) (x (j+1))) :
    ∃ time : ℕ → ℕ, ∃ data : ℕ → Trial, StrictMono time ∧
      (∀ i, V.P (x (time i))) ∧
      (∀ i, time (i+1) = time i + ((data i).word p r).length) ∧
      ∀ i, Return V p r valid (data i) (x (time i)) (x (time (i+1))) := by
  obtain ⟨j,hj⟩ := h.visits x hx
  let Index := {n : ℕ // V.P (x n)}
  have next (i : Index) : ∃ a : Trial,
      Return V p r valid a (x i.val) (x (i.val + (a.word p r).length)) :=
    h.next (fun t => x (i.val+t)) (fun t => hx (i.val+t)) i.property
  choose a ha using next
  let step (i : Index) : Index := ⟨_,(ha i).back⟩
  let seq : ℕ → Index := Nat.rec ⟨j,hj⟩ fun _ i => step i
  refine ⟨fun i => (seq i).val, fun i => a (seq i),
    strictMono_nat_of_lt_succ fun i => ?_, fun i => (seq i).property,
    fun _ => rfl, fun i => ha (seq i)⟩
  exact Nat.lt_add_of_pos_right ((a (seq i)).positive p r)

/-- The extracted trace retains the correspondence of its observed
states to the original run, needed to rule out cycles. -/
theorem trace (x : ℕ → X) (hx : ∀ j, R (x j) (x (j+1))) :
    ∃ time : ℕ → ℕ, ∃ tr : Trials.Trace p r valid, StrictMono time ∧
      (∀ i, V.P (x (time i))) ∧ (∀ i, V.B (x (time i)) = tr.B) ∧
      ∀ i, tr.x i = V.state (x (time i)) := by
  obtain ⟨time,a,inc,atP,_,ret⟩ := h.returns x hx
  have fixed (i : ℕ) : V.B (x (time i)) = V.B (x (time 0)) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ret i).same.trans ih
  have safe (i j : ℕ) : 0 ≤ (run (V.state (x (time i))) (((a i).word p r).take j)).Z := by
    by_cases hj : j ≤ ((a i).word p r).length
    · exact (ret i).safe _ hj
    · rw [List.take_of_length_le (le_of_not_ge hj)]
      simpa using (ret i).safe _ le_rfl
  refine ⟨time, ⟨V.B (x (time 0)), fun i => (a i).e, fun i => (a i).t,
    fun i => (a i).total, fun i => (a i).pre, fun i => (a i).post,
    fun i => V.state (x (time i)), fun i => (ret i).input.trans_eq (fixed i),
    fun i => (ret i).registers, fun i => (ret i).trial, fun i => (ret i).pulse, safe⟩,
    inc,atP,fixed,fun _ => rfl⟩

theorem one_input (trunc : ∀ e j k, j ≤ k → valid e k → valid e j)
    (nt : Nontermination R) : ∃ e, ∀ t, valid e t := by
  obtain ⟨_,x,_,hx⟩ := nt
  obtain ⟨_,a,_⟩ := h.trace x hx
  obtain ⟨e,_,hv⟩ := a.one_input trunc
  exact ⟨e,hv⟩

/-- No finite cycle can contain all the return velocities b₀ − i. -/
theorem acyclic : ¬Cycle R := by
  intro c
  obtain ⟨x,_,L,_,_,lower,hx⟩ := periodic c fun z => (V.state z).b
  obtain ⟨time,a,_,_,_,eq⟩ := h.trace x hx
  let i := ((a.x 0).b - L).toNat + 1
  have hi := lower (time i)
  change L ≤ (V.state (x (time i))).b at hi
  rw [← eq, a.rounds.velocity] at hi
  unfold i at hi
  omega

end Reads

/-! ## Building genuine walks from finite trials -/

def Builds (R : X → X → Prop) (valid : ℕ → ℕ → Prop) : Prop :=
  ∀ e, (∀ t, valid e t) → ∃ b : ℕ → X, ∀ i, Positive R (b i) (b (i+1))

open SLC.Reserves (Schedule previous budgetReserve positionReserve)

/-- For each round i ≥ 1 the finite realization may rely on the
nonnegativity of every scheduled budget and position prefix. -/
structure Plan (R : X → X → Prop) (a : Schedule) (b : ℕ → X) : Prop where
  bounds : a.Valid
  realize : ∀ i, 1 ≤ i →
    (∀ side j, j ≤ a.len i → 0 ≤ budgetReserve a.K +
      previous (fun t => a.budget side t (a.len t)) i + a.budget side i j) →
    (∀ j, j ≤ a.len i → 0 ≤ positionReserve a.K +
      previous (fun t => a.position t (a.len t)) i + a.position i j) →
    Positive R (b (i-1)) (b i)

theorem Plan.walks {a : Schedule} {b : ℕ → X} (h : Plan R a b) (i : ℕ) :
    Positive R (b i) (b (i+1)) :=
  h.realize (i+1) (Nat.succ_pos i)
    (fun side => (h.bounds.safe.1 side).2 _ (Nat.succ_pos i))
    (h.bounds.safe.2.2 _ (Nat.succ_pos i))

theorem Builds.of_plans (p r : ℕ)
    (make : ∀ e, (∀ t, valid e t) → ∃ s W b, Plan R ⟨p,e,r,s,W⟩ b) : Builds R valid := by
  intro e he
  obtain ⟨_,_,b,h⟩ := make e he
  exact ⟨b,h.walks⟩

theorem nontermination_iff (read : Reads R V p r valid) (build : Builds R valid)
    (trunc : ∀ e j k, j ≤ k → valid e k → valid e j) :
    Nontermination R ↔ ∃ e, ∀ t, valid e t := by
  refine ⟨read.one_input trunc, ?_⟩
  rintro ⟨e,he⟩
  obtain ⟨b,legs⟩ := build e he
  exact nontermination_of_walks b legs

/-! ## The signed graph interface -/

variable {v m d k : ℕ}

/-- These are finite-round obligations on the original signed system.
The predicate valid p e t may use arbitrary prefix semantics. -/
structure Implements (S : Grid.System v m d k) (r : ℕ) (valid : ℕ → ℕ → ℕ → Prop) where
  view : ℕ → View (Grid.State m d)
  binary : S.G.Binary
  read : ∀ p, Reads ((S.withCode p).Step 1) (view p) p r (valid p)
  build : ∀ p, Builds ((S.withCode p).Step 1) (valid p)

variable {S : Grid.System v m d k} {test : ℕ → ℕ → ℕ → Prop}

theorem Implements.theorem9 (h : Implements S r test)
    (trunc : ∀ p e j k, j ≤ k → test p e k → test p e j)
    (source : ∀ p e, (∀ t, test p e t) ↔ Source.Diverges p e) :
    Family.Specification (Family.rows S) := by
  apply Family.theorem9 S h.binary (fun p => (h.read p).acyclic)
  intro p
  exact (nontermination_iff (h.read p) (h.build p) (trunc p)).trans (exists_congr (source p))

end SLC.RoundGraph
