import SLC.Routes.OutputTransfer
import SLC.Paper.RegisterCells
import SLC.Paper.IterationTape

/-! # A fixed finite tape program for Theorem 56

The input p occupies p identical columns and a final zero column.
A halt emits once and restarts the computation on the next input.
Thus the first output detects convergence on input zero, and eventual
silence detects the existence of a divergent input.
-/

namespace SLC.OutputMachine
open Restarts Sweep

variable {R L : Type} [DecidableEq R]
  (M : L → Register.Instr R L) (pc : L) (i j : R)

abbrev Ton (R : Type) : Cell R := fun _ => true
abbrev Zeroes (R : Type) : Cell R := fun _ => false

def high (i : R) : Cell R
  | .inl s => decide (s = i)
  | .inr false => true
  | .inr true => false

def beginTape (p : ℕ) : Board (Cell R) L :=
  showWord [] (.inl pc) (List.replicate p (high i) ++ [Zeroes R])

theorem columns (p k n : ℕ) (eq : k+n=p) :
    word (bits (initial pc i j p)) k (n+1) =
      List.replicate n (high i) ++ [Zeroes R] := by
  induction n generalizing k with
  | zero => simp [word,blank_init pc i j p k (by omega)]
  | succ n ih =>
    have hk : k < p := by omega
    have e : bits (initial pc i j p) k = high i := by
      funext b
      rcases b with s|(_|_)
      · by_cases h : s = i <;> simp [bits,initial,Universal.pairInput,h,high,hk]
      · simp [bits,initial,high,hk]
      · simp [bits,initial,high]
    rw [word,e,ih (k+1) (by omega),List.replicate_succ,List.cons_append]

def prog := machine (Zeroes R) (Ton R) (rule M pc i j)

def signal (q : Control (Cell R) L) := light (fun a => M a = .halt) q

def event (p : ℕ) := Iteration.emitted none (prog M pc i j) (signal M) (beginTape pc i p)

theorem simulation :
    OutputTransfer.Simulates (tick M pc i j) (StackCode.advance none (prog M pc i j))
      (fun x => M x.1 = .halt) (fun y => signal M y.state)
      (Represents (Zeroes R) Prod.fst bits) := by
  have h : Implements (Zeroes R) (Ton R) (rule M pc i j) (tick M pc i j) Prod.fst bits :=
    ⟨rule_pc M pc i j,rule_bits M pc i j,rule_blank M pc i j⟩
  exact fun x y e => h.block (fun a => M a = .halt) x y e

theorem starts (p : ℕ) :
    Represents (Zeroes R) Prod.fst bits (initial pc i j p) (beginTape pc i p) := by
  refine ⟨p,[],fun k h => blank_init pc i j p k (by omega),?_⟩
  rw [columns pc i j p 0 p (by omega)]
  rfl

variable (ok : ∀ p e, Register.Halts M pc (Universal.pairInput i j p e) ↔ ¬ Source.Diverges p e)
include ok

theorem never (p : ℕ) : (∀ t, ¬ event M pc i j p t) ↔ Source.Diverges p 0 :=
  (OutputTransfer.never (simulation M pc i j) (starts pc i j p)).trans (never_halt ok p)

theorem finite (p : ℕ) :
    (∃ b, ∀ t ≥ b, ¬ event M pc i j p t) ↔ Source.SomeDivergence p :=
  (OutputTransfer.eventually (simulation M pc i j) (starts pc i j p)).trans
    (eventually_no_halt ok p)

end SLC.OutputMachine
