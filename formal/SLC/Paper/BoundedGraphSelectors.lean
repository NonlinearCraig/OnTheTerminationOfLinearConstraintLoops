import SLC.Paper.BoundedGraphTape
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Unique integer selectors for the source and destination tape data

Eliminate q, the scanned symbol and the two remainder digits by their
selector sums. Eliminate the full left and right sides by bL₀+ℓ and
bR₀+r. Thus only three additional coordinates are needed, the two
quotients and the countdown.
-/

namespace SLC.BoundedGraph.Tape

open Finset

variable {Q b s : ℕ}

inductive Col (Q b : ℕ)
  | sel (k : Key Q b)
  | left | right | time
  deriving Fintype, DecidableEq

abbrev Vector (Q b : ℕ) := Col Q b → ℤ

def top (s : ℕ) : Col Q b → ℤ
  | .sel _ => 1
  | .left | .right => ((b^s : ℕ) : ℤ)-1
  | .time => H Q b s

def total (x : Vector Q b) : ℤ := ∑ i, x (.sel i)

def Guard (s : ℕ) (x : Vector Q b) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ top s i) ∧ total x = 1

def pack (x : State Q b s) : Vector Q b
  | .sel k => if k = x.1.1 then 1 else 0
  | .left => x.1.2.1.val
  | .right => x.1.2.2.val
  | .time => x.2.val

theorem packed (x : State Q b s) : Guard s (pack x) := by
  refine ⟨?_,by simp [total,pack]⟩
  intro i
  cases i with
  | sel k => simp only [pack,top]; split <;> omega
  | left => have := x.1.2.1.isLt; simp only [pack,top]; omega
  | right => have := x.1.2.2.isLt; simp only [pack,top]; omega
  | time => have := x.2.isLt; simp only [pack,top]; omega

theorem one_hot {x : Vector Q b} (h : Guard s x) :
    ∃ k, ∀ i, x (.sel i) = if i = k then 1 else 0 := by
  have sum : ∑ i, x (.sel i) = 1 := h.2
  obtain ⟨k,hk,ne⟩ := exists_ne_zero_of_sum_ne_zero (sum.trans_ne (by decide))
  have hot : x (.sel k) = 1 := by
    have le := h.1 (.sel k)
    rw [top] at le
    omega
  have rest : ∑ i ∈ univ.erase k, x (.sel i) = 0 := by
    have e := sum_erase_add univ (fun i => x (.sel i)) hk
    dsimp only at e
    rw [hot,sum] at e
    omega
  refine ⟨k,fun i => ?_⟩
  split
  · next eq => exact eq ▸ hot
  · next ne =>
    have le : x (.sel i) ≤ ∑ j ∈ univ.erase k, x (.sel j) :=
      single_le_sum (f := fun j => x (.sel j)) (fun j _ => (h.1 _).1)
        (mem_erase.mpr ⟨ne,mem_univ _⟩)
    exact le_antisymm (le.trans rest.le) (h.1 _).1

theorem guard_iff (x : Vector Q b) : Guard s x ↔ ∃ u : State Q b s, pack u = x := by
  refine ⟨fun h => ?_,fun ⟨u,e⟩ => e ▸ packed u⟩
  obtain ⟨k,hk⟩ := one_hot h
  have hl := h.1 .left
  have hr := h.1 .right
  have ht := h.1 .time
  simp only [top] at hl hr ht
  refine ⟨((k,⟨(x .left).toNat,by omega⟩,⟨(x .right).toNat,by omega⟩),
    ⟨(x .time).toNat,by omega⟩),?_⟩
  funext i
  cases i with
  | sel j => exact (hk j).symm
  | left | right | time => simp only [pack]; omega

def value (f : Key Q b → ℕ) (x : Vector Q b) : ℤ :=
  ∑ i, (f i : ℤ) * x (.sel i)

def observe (x : Vector Q b) : Option Field → ℤ
  | none => x .time
  | some .control => value (fun k => k.1.val) x
  | some .head => value (fun k => k.2.1.val) x
  | some .left => value (fun k => k.2.2.1.val) x + (b : ℤ)*x .left
  | some .right => value (fun k => k.2.2.2.val) x + (b : ℤ)*x .right

def record (u : State Q b s) : Option Field → ℤ
  | none => u.2.val
  | some i => data u.1 i

theorem observe_pack (u : State Q b s) : observe (pack u) = record u := by
  funext i
  rcases i with _|(_|_|_|_) <;> simp [observe,value,pack,record,data,mul_ite]

theorem record_injective : Function.Injective (record (Q := Q) (b := b) (s := s)) := by
  intro x y h
  apply Prod.ext
  · exact data_injective (funext fun i => congrFun h (some i))
  · apply Fin.ext
    simpa [record] using congrFun h none

theorem pack_injective : Function.Injective (pack (Q := Q) (b := b) (s := s)) := by
  intro x y h
  apply record_injective
  rw [← observe_pack,← observe_pack,h]

variable (M : Machine Q b) (init : Config Q b s)

/-- The selected move demands exactly these values. A rejecting clock
of -1 is impossible under the target guard. -/
def target (k : Key Q b) (x : Vector Q b) : Option Field → ℤ :=
  match action M k with
  | .reject => fun _ => -1
  | .accept => record (Reset.start init (H Q b s))
  | .move q c d => fun i => match i with
    | none => x .time-1
    | some f => write k q c d (x .left) (x .right) f

theorem update_iff (x y : State Q b s) :
    observe (pack y) = target M init x.1.1 (pack x) ↔ Edge M init x y := by
  rw [observe_pack]
  unfold Edge Reset.Edge End Next target
  cases e : action M x.1.1 with
  | accept =>
    simp only [true_and,reduceCtorEq,false_and,exists_false,or_false]
    exact record_injective.eq_iff
  | reject =>
    constructor
    · intro h
      have eq : (y.2.val : ℤ) = -1 := congrFun h none
      omega
    · simp
  | move q c d =>
    simp only [reduceCtorEq,false_and,false_or,Action.move.injEq]
    constructor
    · intro h
      refine ⟨⟨q,c,d,⟨rfl,rfl,rfl⟩,funext fun i => congrFun h (some i)⟩,?_⟩
      have eq : (y.2.val : ℤ) = (x.2.val : ℤ)-1 := congrFun h none
      omega
    · rintro ⟨⟨q',c',d',⟨rfl,rfl,rfl⟩,eq⟩,dec⟩
      funext i
      cases i with
      | none => change (y.2.val : ℤ) = (x.2.val : ℤ)-1; omega
      | some i => exact congrFun eq i

end SLC.BoundedGraph.Tape
