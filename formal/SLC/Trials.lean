import SLC.Reserves
import SLC.RowMatrices

/-!
# The round argument in the repeated-trial proof

The state here records the signed velocity and position after each return.
The predicate 'valid e t' is a finite prefix test. The graph must separately
be shown to implement these trials. In particular, evaluator fuel is not
identified with the instruction count of a register machine.
-/

namespace SLC.Trials

open Pulses Reserves

/-- Observations extracted from genuine completed trials. The choices of
inputs, prefix lengths and delays may change in every round. -/
structure Trace (p r : ℕ) (valid : ℕ → ℕ → Prop) where
  B : ℕ
  e : ℕ → ℕ
  t : ℕ → ℕ
  total : ℕ → ℕ
  pre : ℕ → ℕ
  post : ℕ → ℕ
  x : ℕ → State
  inputs : ∀ i, e i ≤ B
  registers : ∀ i, total i ≤ 2*e i + p + t i
  trials : ∀ i, valid (e i) (t i)
  rounds : Rounds x pre (fun i => duration (capacity p (e i) (t i) (total i) r)) post
  safe : ∀ i j, 0 ≤ (run (x i)
    ((word (pre i) (duration (capacity p (e i) (t i) (total i) r)) (post i)).take j)).Z

variable {p r : ℕ} {valid : ℕ → ℕ → Prop}

theorem Trace.one_input (a : Trace p r valid)
    (trunc : ∀ e j k, j ≤ k → valid e k → valid e j) :
    ∃ e, e ≤ a.B ∧ ∀ t, valid e t := by
  have hz (i : ℕ) : 0 ≤ (a.x i).Z := by simpa [run] using a.safe i 0
  exact a.rounds.all_depths hz p r a.B a.e a.t a.total a.inputs a.registers
    (fun _ => rfl) valid a.trials trunc

private theorem shift_run (z : ℤ) (s : State) (w : List ℤ) :
    run ⟨z+s.Z,s.b⟩ w = ⟨z+(run s w).Z, (run s w).b⟩ := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change run ⟨z+s.Z+s.b,s.b+a⟩ w =
      ⟨z+(run (s.step a) w).Z, (run (s.step a) w).b⟩
    rw [add_assoc]
    exact ih (s.step a)

def start (a : Schedule) (i : ℕ) : State :=
  ⟨positionReserve a.K + previous (fun j => a.position j (a.len j)) (i+1), -(i : ℤ)⟩

private theorem observe (a : Schedule) (i j : ℕ) :
    (run (start a i) ((a.pulse (i+1)).take j)).Z =
      (start a i).Z + a.position (i+1) j := by
  have hs := shift_run (start a i).Z ⟨0,1-((i+1:ℕ):ℤ)⟩ ((a.pulse (i+1)).take j)
  simp only [add_zero, Nat.cast_add, Nat.cast_one,
    show 1-((i:ℤ)+1) = -(i:ℤ) by omega] at hs
  unfold Schedule.position
  simp only [Nat.cast_add, Nat.cast_one, show 1-((i:ℤ)+1) = -(i:ℤ) by omega]
  exact congrArg State.Z hs

private theorem follow (a : Schedule) (i : ℕ) :
    start a (i+1) = run (start a i) (a.pulse (i+1)) := by
  have hz := observe a i (a.len (i+1))
  rw [show a.len (i+1) = (a.pulse (i+1)).length from rfl, List.take_length] at hz
  have hb := (round_area (start a i) (a.pre (i+1)) (duration (a.n (i+1))) (a.post (i+1))).1
  change (run (start a i) (a.pulse (i+1))).b = _ at hb
  have hnext : (start a (i+1)).Z = (run (start a i) (a.pulse (i+1))).Z := by
    rw [hz]
    simp only [start]
    rw [previous_succ _ (show 1 ≤ i+1 by omega), add_assoc]
    rfl
  have hv : (start a (i+1)).b = (run (start a i) (a.pulse (i+1))).b := by
    rw [hb]
    simp only [start, Nat.cast_add, Nat.cast_one]
    omega
  exact congrArg₂ State.mk hnext hv

/-- For any admissible register totals and weights, one successful input
supports an infinite trace with a single finite choice of initial reserves. -/
theorem sustain (a : Schedule) (ha : a.Valid) (hv : ∀ j, valid a.e j) :
    (∃ b, ∀ side, Safe b a.len (a.budget side)) ∧
    ∃ tr : Trace a.p a.r valid, tr.x = start a ∧ ∀ i, tr.t i = i+1 := by
  refine ⟨⟨_, ha.safe.1⟩, ?_⟩
  have hs (i j : ℕ) : 0 ≤ (run (start a i) ((a.pulse (i+1)).take j)).Z := by
    by_cases hj : j ≤ a.len (i+1)
    · rw [observe]
      exact ha.safe.2.2 _ (Nat.succ_pos i) _ hj
    · have hlen : (a.pulse (i+1)).length ≤ j := le_of_not_ge hj
      rw [List.take_of_length_le hlen, ← follow]
      have pos := ha.safe.2.2 (i+1+1) (by omega) 0 (Nat.zero_le _)
      simpa only [start, Schedule.position, List.take_zero, run, List.foldl_nil, add_zero] using pos
  refine ⟨⟨a.e, fun _ => a.e, fun i => i+1, fun i => a.s (i+1),
    fun i => a.pre (i+1), fun i => a.post (i+1), start a, fun _ => le_rfl,
    fun i => ha.clearing _ (Nat.succ_pos i), fun i => hv _, follow a, hs⟩, rfl, fun _ => rfl⟩

/-- An exact classification at the level of round observations. This
equivalence does not construct a finite graph realizing the observations. -/
theorem trace_iff (p r : ℕ) (valid : ℕ → ℕ → Prop)
    (trunc : ∀ e j k, j ≤ k → valid e k → valid e j) :
    Nonempty (Trace p r valid) ↔ ∃ e, ∀ t, valid e t := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨e, _, h⟩ := a.one_input trunc
    exact ⟨e,h⟩
  rintro ⟨e, he⟩
  let a : Schedule := ⟨p,e,r, fun i => 2*e+p+i, fun _ _ => 0⟩
  have h : a.Valid := ⟨fun _ _ => le_rfl, fun _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨tr, _⟩ := (sustain (valid := valid) a h he).2
  exact ⟨tr⟩

open Nat.Partrec (Code)
open Denumerable

def survivesFuel (p e t : ℕ) :=
  ∀ j ≤ t, ¬ (Code.evaln j (ofNat Code p) e).isSome = true

theorem source_iff (p r : ℕ) :
    Nonempty (Trace p r (survivesFuel p)) ↔ Source.SomeDivergence p := by
  rw [trace_iff p r _ (fun _ _ _ h hv j hj => hv j (hj.trans h))]
  apply exists_congr
  intro e
  unfold Source.Diverges
  rw [Source.halts_iff, not_exists]
  exact ⟨fun h j => h j j le_rfl, fun h _ j _ => h j⟩

theorem round_classification (r : ℕ) {α : Type} [Primcodable α] {P : α → Prop} :
    Source.Sigma2 P ↔ P ≤₀ (fun p => Nonempty (Trace p r (survivesFuel p))) := by
  have eq : (fun p => Nonempty (Trace p r (survivesFuel p))) = Source.SomeDivergence :=
    funext fun p => propext (source_iff p r)
  rw [eq, Source.complete]

end SLC.Trials
