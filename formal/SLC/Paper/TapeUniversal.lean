import SLC.Paper.TapeColumns
import SLC.Paper.RegisterCells
import SLC.Paper.SilentRuns
import SLC.Paper.IterationTape

/-!
# A single finite machine for both hardness sources of Theorem 56

The initial tape has p identical nonzero columns followed by an explicit
zero column. Only p varies. The halt instruction is observed for exactly
one tape step before restarting at the next input.
-/

namespace SLC.Sweep
open Restarts StackCode

def unary {A L : Type} (q : L) (a b : A) : ℕ → Tape A L
  | 0 => ⟨[],q,b,[]⟩
  | p+1 => ⟨[],q,a,List.replicate p a ++ [b]⟩

private theorem run_word {A : Type} (a b : A) (u : ℕ → A) (j t : ℕ)
    (before : ∀ k < t, u (j+k) = a) (atEnd : u (j+t) = b) :
    word u j (t+1) = List.replicate t a ++ [b] := by
  induction t generalizing j with
  | zero => simpa [word] using atEnd
  | succ t ih =>
    have a0 := before 0 (by omega)
    have next := ih (j+1) (fun k hk => by
      rw [show j+1+k = j+(k+1) by omega]
      exact before _ (by omega)) (by rw [show j+1+t = j+(t+1) by omega,atEnd])
    rw [word,next,List.replicate_succ,List.cons_append]
    exact congrArg (fun v => v :: (List.replicate t a ++ [b])) a0

variable {R L : Type} [DecidableEq R] (M : L → Register.Instr R L) (pc : L) (i j : R)

def mark (i : R) : Cell R
  | .inl r => decide (r = i)
  | .inr false => true
  | .inr true => false

def input (p : ℕ) : Board (Cell R) L :=
  unary (.inl pc) (some (mark i)) (some (fun _ => false)) p

theorem init_represented (p : ℕ) :
    Represents (fun _ => false) Prod.fst (bits (R := R) (L := L))
      (initial pc i j p) (input pc i p) := by
  have before (k : ℕ) (h : k < p) : bits (initial pc i j p) (0+k) = mark i := by
    funext s
    rcases s with r|(_|_)
    · by_cases hr : r = i <;> simp [bits,initial,Universal.pairInput,mark,hr,h]
    · simp [bits,initial,h,mark]
    · simp [bits,initial,mark]
  refine ⟨p,[],fun k hk => blank_init pc i j p k (by omega),?_⟩
  rw [run_word (mark i) (fun _ => false) _ 0 p before (blank_init pc i j p _ (by omega))]
  cases p with
  | zero => rfl
  | succ p => simp [input,unary,showWord,initial,List.replicate_succ]

abbrev prog : Program (Option (Cell R)) (Control (Cell R) L) :=
  machine (fun _ => false) (fun _ => true) (rule M pc i j)

abbrev out : Control (Cell R) L → Prop := light (fun q => M q = .halt)

theorem simulation
    (ok : ∀ p e, Register.Halts M pc (Universal.pairInput i j p e) ↔ ¬ Source.Diverges p e)
    (p : ℕ) :
    let O := Iteration.emitted none (prog M pc i j) (out M) (input pc i p)
    ((∃ N, ∀ k ≥ N, ¬ O k) ↔ Source.SomeDivergence p) ∧
      ((∀ k, ¬ O k) ↔ Source.Diverges p 0) := by
  have h : Implements (fun _ => false) (fun _ => true) (rule M pc i j)
      (tick M pc i j) Prod.fst bits :=
    ⟨rule_pc M pc i j,rule_bits M pc i j,rule_blank M pc i j⟩
  have u := simulate (tick M pc i j) (move (fun _ => false) (fun _ => true) (rule M pc i j))
    (fun x => M x.1 = .halt) (fun y => out M y.state)
    (Represents (fun _ => false) Prod.fst bits)
    (h.block (fun q => M q = .halt)) _ _ (init_represented pc i j p)
  exact ⟨u.1.symm.trans (eventually_no_halt ok p),u.2.symm.trans (never_halt ok p)⟩

theorem universal_tape :
    ∃ (A S : Type) (_ : Fintype A) (_ : Fintype S) (_ : Nonempty S)
      (blank a b : A) (q : S) (m : Program A S) (signal : S → Prop),
      ∀ p, let O := Iteration.emitted blank m signal (unary q a b p)
           ((∃ N, ∀ k ≥ N, ¬ O k) ↔ Source.SomeDivergence p) ∧
           ((∀ k, ¬ O k) ↔ Source.Diverges p 0) := by
  classical
  obtain ⟨R,L,fr,fl,de,M,pc,i,j,_,ok⟩ := Universal.exists_pair
  letI : Fintype (Cell R) := by unfold Cell; infer_instance
  letI : DecidableEq (Cell R) := Classical.typeDecidableEq _
  letI : Fintype (Cell R → Cell R) := inferInstance
  letI : Fintype (Cell R → Cell R → Cell R) := inferInstance
  letI : Fintype (Local (Cell R)) := by unfold Local; infer_instance
  letI : Fintype (Control (Cell R) L) := by unfold Control; infer_instance
  exact ⟨Option (Cell R),Control (Cell R) L,inferInstance,inferInstance,⟨.inl pc⟩,
    none,some (mark i),some (fun _ => false),.inl pc,prog M pc i j,out M,simulation M pc i j ok⟩

end SLC.Sweep
