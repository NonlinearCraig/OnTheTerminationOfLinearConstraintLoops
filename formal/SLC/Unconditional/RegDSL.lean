import SLC.Unconditional.PolyTimeKit
import Complexity.Machine
import Complexity.Classes
import Complexity.PolynomialBound
import Complexity.Composition
import Complexity.TapeToStacks
import Complexity.StackProgram
import Complexity.StackWords
import Complexity.StackCompile
import Complexity.Binary.Basic
import Complexity.Binary.StackTools
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import Lean.Elab.Tactic.Omega

/-!
# Register / Stack Machine DSL, `regDSL_kit`, and Binary-Counter Loops

This module constructs:
1. `regDSL_kit : SLC.Unconditional.PolyTimeKit` realizing all 17 polynomial-time combinators
   on single-tape Turing machines `_root_.Complexity.Machine` via compiled finite-control
   Boolean-stack programs (`_root_.Complexity.StackProgram` / `StackCompile`).
2. `StackTraceBounded` and `binaryCounter_stackLoop`, compiling any `2 ^ expBits x` bounded
   iteration of polynomial-time steps into a fixed stack machine running in exponential time
   with a per-step polynomial register-width bound, together with `exptime_of_binaryLoop` and
   `pspace_stack_of_binaryLoop`.
-/

namespace SLC.Unconditional.RegDSL

open SLC.Complexity
open SLC.Unconditional
open _root_.Complexity.StackMachine (Registers branch set_same set_other)
open _root_.Complexity.StackProgram
open _root_.Complexity.StackWords
open _root_.Complexity.Binary

local notation "regSet" => _root_.Complexity.StackMachine.set

set_option backward.isDefEq.respectTransparency false

/-! ## 1. Polynomial bounds and stack-program infrastructure -/

/-- Canonical initial stack registers holding `input` in register `0`. -/
def initRegs (k : ℕ) (input : Word) : Registers k :=
  fun j => if j = 0 then input else []

@[simp] theorem initRegs_zero (k : ℕ) (input : Word) : initRegs k input 0 = input := by
  simp [initRegs]

@[simp] theorem initRegs_ne {k : ℕ} {j : Fin (k + 1)} (hj : j ≠ 0) (input : Word) :
    initRegs k input j = [] := by
  simp [initRegs, hj]

theorem initRegs_length_le (k : ℕ) (input : Word) (j : Fin (k + 1)) :
    (initRegs k input j).length ≤ input.length := by
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

/-- Compile a `StackProgram.Program` with an `Encoding` to `_root_.Complexity.PolyTime`. -/
theorem polyTime_of_program {k : ℕ} {L : Type} (p : Program k L) (e : Encoding L)
    (bound : ℕ → ℕ) (hbound : TMPolyBound bound) {f : Word → Word}
    (hp : ∀ input : Word, ∃ t r, t ≤ bound input.length ∧
      Exec p p.start (initRegs k input) t (true, r) ∧ r 0 = f input) :
    TMPolyTime f := by
  refine _root_.Complexity.StackCompile.polyTime_of_stack (compile p e) bound hbound ?_
  intro input
  obtain ⟨t, r, ht, hex, hr0⟩ := hp input
  have hrun : _root_.Complexity.StackMachine.runInput (compile p e) t input = some (true, r) :=
    compile_exec e hex
  exact ⟨t, r, ht, hrun, hr0⟩

/-- Every `_root_.Complexity.PolynomialBound` is bounded by evaluating a `Polynomial ℕ`. -/
theorem exists_polynomial_of_bound {B : ℕ → ℕ} (hB : TMPolyBound B) :
    ∃ p : Polynomial ℕ, ∀ n, B n ≤ p.eval n := by
  obtain ⟨c, k, hck⟩ := hB
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, fun n => ?_⟩
  have h := hck n
  rw [_root_.Complexity.powerBound_eq] at h
  simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

private theorem le_two_pow_self (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

private theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  omega

/-- Embedding a 3-register normalized TM simulation into `k + 1 ≥ 3` registers. -/
theorem exec_embedded_normalized {k : ℕ} (hk : 2 ≤ k) (M : _root_.Complexity.Machine)
    (fuel : ℕ) (x : Word) (out : _root_.Complexity.Tape)
    (hrun : _root_.Complexity.runInput M fuel x = some (true, out))
    (R : Registers k)
    (h0 : R ⟨0, by omega⟩ = x) (h1 : R ⟨1, by omega⟩ = []) (h2 : R ⟨2, by omega⟩ = []) :
    ∃ time, time ≤ 18 * (x.length + fuel + 2) ∧
      Exec (embed hk (_root_.Complexity.TapeToStacks.normalized M))
        (_root_.Complexity.TapeToStacks.normalized M).start R time
        (true, extend hk R (_root_.Complexity.TapeToStacks.regs out.output [] [])) := by
  obtain ⟨time, htime, hex⟩ := _root_.Complexity.TapeToStacks.exec_normalized M fuel x out hrun
  have hres : restrict hk R = _root_.Complexity.TapeToStacks.regs x [] [] := by
    funext i
    rcases fin_three_cases i with rfl | rfl | rfl
    · simpa [restrict, liftReg] using h0
    · simpa [restrict, liftReg] using h1
    · simpa [restrict, liftReg] using h2
  rw [← hres] at hex
  exact ⟨time, htime, exec_embedded hk (_root_.Complexity.TapeToStacks.normalized M) hex⟩

@[simp] theorem extend_regs_zero {k : ℕ} (hk : 2 ≤ k) (R : Registers k) (a b c : Word) :
    extend hk R (_root_.Complexity.TapeToStacks.regs a b c) (0 : Fin (k + 1)) = a := by
  have hlt : ((0 : Fin (k + 1)) : ℕ) < 2 + 1 := by
    change 0 % (k + 1) < 3; rw [Nat.zero_mod]; omega
  simp only [extend, dif_pos hlt]
  have hfin : (⟨((0 : Fin (k + 1)) : ℕ), hlt⟩ : Fin 3) = 0 :=
    Fin.ext (by change 0 % (k + 1) = 0; rw [Nat.zero_mod])
  rw [hfin]; rfl

@[simp] theorem extend_regs_one {k : ℕ} (hk : 2 ≤ k) (R : Registers k) (a b c : Word) :
    extend hk R (_root_.Complexity.TapeToStacks.regs a b c) (1 : Fin (k + 1)) = b := by
  have hlt : ((1 : Fin (k + 1)) : ℕ) < 2 + 1 := by
    change 1 % (k + 1) < 3; rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [extend, dif_pos hlt]
  have hfin : (⟨((1 : Fin (k + 1)) : ℕ), hlt⟩ : Fin 3) = 1 :=
    Fin.ext (by change 1 % (k + 1) = 1; exact Nat.mod_eq_of_lt (by omega))
  rw [hfin]; rfl

@[simp] theorem extend_regs_two {k : ℕ} (hk : 2 ≤ k) (R : Registers k) (a b c : Word) :
    extend hk R (_root_.Complexity.TapeToStacks.regs a b c) (2 : Fin (k + 1)) = c := by
  have hlt : ((2 : Fin (k + 1)) : ℕ) < 2 + 1 := by
    change 2 % (k + 1) < 3; rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [extend, dif_pos hlt]
  have hfin : (⟨((2 : Fin (k + 1)) : ℕ), hlt⟩ : Fin 3) = 2 :=
    Fin.ext (by change 2 % (k + 1) = 2; exact Nat.mod_eq_of_lt (by omega))
  rw [hfin]; rfl

@[simp] theorem extend_regs_ge {k : ℕ} (hk : 2 ≤ k) (R : Registers k) (a b c : Word)
    {j : Fin (k + 1)} (hj : 3 ≤ j.val) :
    extend hk R (_root_.Complexity.TapeToStacks.regs a b c) j = R j := by
  have hlt : ¬ j.val < 2 + 1 := by omega
  simp [extend, hlt]

/-- Branching combinator: run `p`, then dispatch to `onTrue` on `true` or `onFalse` on `false`. -/
def ifProg {k : ℕ} {A B C : Type} (p : Program k A) (onTrue : Program k B)
    (onFalse : Program k C) : Program k (Sum A (Sum B C)) where
  start := .inl p.start
  code := fun q => match q with
    | .inl a => mapOp Sum.inl
        (fun b => if b then .goto (.inr (.inl onTrue.start)) else .goto (.inr (.inr onFalse.start)))
        (p.code a)
    | .inr (.inl b) => mapOp (fun x => .inr (.inl x)) Op.halt (onTrue.code b)
    | .inr (.inr c) => mapOp (fun x => .inr (.inr x)) Op.halt (onFalse.code c)

def ifEncoding {A B C : Type} (eA : Encoding A) (eB : Encoding B) (eC : Encoding C) :
    Encoding (Sum A (Sum B C)) :=
  Encoding.sum eA (Encoding.sum eB eC)

theorem step_ifProg_left {k : ℕ} {A B C : Type} (p : Program k A) (onTrue : Program k B)
    (onFalse : Program k C) (a : A) (r : Registers k) :
    step (ifProg p onTrue onFalse) (.inl a) r = match step p a r with
      | .inl (true, out) => .inr (.inr (.inl onTrue.start), out)
      | .inl (false, out) => .inr (.inr (.inr onFalse.start), out)
      | .inr (a', out) => .inr (.inl a', out) := by
  cases hc : p.code a with
  | halt b => cases b <;> simp [step, ifProg, hc, mapOp]
  | goto a' => simp [step, ifProg, hc, mapOp]
  | push j b a' => simp [step, ifProg, hc, mapOp]
  | pop j e z o => simp [step, ifProg, hc, mapOp, branch_map]
  | peek j e z o => simp [step, ifProg, hc, mapOp, branch_map]

theorem exec_ifProg_true {k : ℕ} {A B C : Type} (p : Program k A) (onTrue : Program k B)
    (onFalse : Program k C) {a r t mid s result}
    (hp : Exec p a r t (true, mid)) (hq : Exec onTrue onTrue.start mid s result) :
    Exec (ifProg p onTrue onFalse) (.inl a) r (t + s) result := by
  apply exec_link p (ifProg p onTrue onFalse) Sum.inl hp
  · intro a' r' a'' r'' hs
    rw [step_ifProg_left, hs]
  · intro a' r' hs
    apply Exec.next (q' := .inr (.inl onTrue.start)) (r' := mid)
    · rw [step_ifProg_left, hs]
    · exact exec_embed onTrue (ifProg p onTrue onFalse) (fun x => .inr (.inl x))
        (by intro b; rfl) hq

theorem exec_ifProg_false {k : ℕ} {A B C : Type} (p : Program k A) (onTrue : Program k B)
    (onFalse : Program k C) {a r t mid s result}
    (hp : Exec p a r t (false, mid)) (hq : Exec onFalse onFalse.start mid s result) :
    Exec (ifProg p onTrue onFalse) (.inl a) r (t + s) result := by
  apply exec_link p (ifProg p onTrue onFalse) Sum.inl hp
  · intro a' r' a'' r'' hs
    rw [step_ifProg_left, hs]
  · intro a' r' hs
    apply Exec.next (q' := .inr (.inr onFalse.start)) (r' := mid)
    · rw [step_ifProg_left, hs]
    · exact exec_embed onFalse (ifProg p onTrue onFalse) (fun x => .inr (.inr x))
        (by intro c; rfl) hq

/-! ## 2. Per-step trace capacity bounds (`StackTraceBounded`) -/

/-- Every intermediate stack configuration during `fuel` steps of `S` from `c`
has all register lengths bounded by `cap`. -/
def StackTraceBounded (S : _root_.Complexity.StackMachine.Machine) :
    ℕ → _root_.Complexity.StackMachine.Config S → ℕ → Prop
  | 0, c, cap => ∀ k, (c.registers k).length ≤ cap
  | fuel + 1, c, cap =>
    (∀ k, (c.registers k).length ≤ cap) ∧
    match S.code c.state with
    | .halt _ => True
    | .goto q => StackTraceBounded S fuel ⟨q, c.registers⟩ cap
    | .push j b q => StackTraceBounded S fuel
        ⟨q, _root_.Complexity.StackMachine.set c.registers j (b :: c.registers j)⟩ cap
    | .pop j e z o => StackTraceBounded S fuel
        ⟨_root_.Complexity.StackMachine.branch (c.registers j) e z o,
          _root_.Complexity.StackMachine.set c.registers j (c.registers j).tail⟩ cap
    | .peek j e z o => StackTraceBounded S fuel
        ⟨_root_.Complexity.StackMachine.branch (c.registers j) e z o, c.registers⟩ cap

/-- Program-level counterpart of `StackTraceBounded` for `Program k L`. -/
def ProgramTraceBounded {k : ℕ} {L : Type} (p : Program k L) :
    ℕ → L → Registers k → ℕ → Prop
  | 0, _, r, cap => ∀ j, (r j).length ≤ cap
  | fuel + 1, q, r, cap =>
    (∀ j, (r j).length ≤ cap) ∧
    match p.code q with
    | .halt _ => True
    | .goto q' => ProgramTraceBounded p fuel q' r cap
    | .push j b q' => ProgramTraceBounded p fuel q' (regSet r j (b :: r j)) cap
    | .pop j e z o => ProgramTraceBounded p fuel
        (branch (r j) e z o) (regSet r j (r j).tail) cap
    | .peek j e z o => ProgramTraceBounded p fuel (branch (r j) e z o) r cap

theorem StackTraceBounded.mono {S : _root_.Complexity.StackMachine.Machine}
    {fuel : ℕ} {c : _root_.Complexity.StackMachine.Config S} {cap cap' : ℕ}
    (h : StackTraceBounded S fuel c cap) (hle : cap ≤ cap') :
    StackTraceBounded S fuel c cap' := by
  induction fuel generalizing c with
  | zero => exact fun k => (h k).trans hle
  | succ fuel ih =>
    refine ⟨fun k => (h.1 k).trans hle, ?_⟩
    cases hc : S.code c.state with
    | halt _ => trivial
    | goto q => exact ih (by simpa [StackTraceBounded, hc] using h.2)
    | push j b q => exact ih (by simpa [StackTraceBounded, hc] using h.2)
    | pop j e z o => exact ih (by simpa [StackTraceBounded, hc] using h.2)
    | peek j e z o => exact ih (by simpa [StackTraceBounded, hc] using h.2)

theorem ProgramTraceBounded.mono {k : ℕ} {L : Type} {p : Program k L}
    {fuel : ℕ} {q : L} {r : Registers k} {cap cap' : ℕ}
    (h : ProgramTraceBounded p fuel q r cap) (hle : cap ≤ cap') :
    ProgramTraceBounded p fuel q r cap' := by
  induction fuel generalizing q r with
  | zero => exact fun j => (h j).trans hle
  | succ fuel ih =>
    refine ⟨fun j => (h.1 j).trans hle, ?_⟩
    cases hc : p.code q with
    | halt _ => trivial
    | goto q' => exact ih (by simpa [ProgramTraceBounded, hc] using h.2)
    | push j b q' => exact ih (by simpa [ProgramTraceBounded, hc] using h.2)
    | pop j e z o => exact ih (by simpa [ProgramTraceBounded, hc] using h.2)
    | peek j e z o => exact ih (by simpa [ProgramTraceBounded, hc] using h.2)

theorem stackTraceBounded_compile_iff {k : ℕ} {L : Type} (p : Program k L) (e : Encoding L)
    (fuel : ℕ) (q : L) (r : Registers k) (cap : ℕ) :
    StackTraceBounded (compile p e) fuel ⟨e.encode q, r⟩ cap ↔
      ProgramTraceBounded p fuel q r cap := by
  induction fuel generalizing q r with
  | zero => rfl
  | succ fuel ih =>
    cases hc : p.code q with
    | halt b =>
      simp [StackTraceBounded, ProgramTraceBounded, compile, e.decode_encode, compileOp, hc]
    | goto q' =>
      simp only [StackTraceBounded, ProgramTraceBounded, compile, e.decode_encode, compileOp, hc]
      exact and_congr_right fun _ => ih q' r
    | push j b q' =>
      simp only [StackTraceBounded, ProgramTraceBounded, compile, e.decode_encode, compileOp, hc]
      exact and_congr_right fun _ => ih q' _
    | pop j e' z o =>
      simp only [StackTraceBounded, ProgramTraceBounded, compile, e.decode_encode, compileOp, hc,
        branch_map]
      exact and_congr_right fun _ => ih _ _
    | peek j e' z o =>
      simp only [StackTraceBounded, ProgramTraceBounded, compile, e.decode_encode, compileOp, hc,
        branch_map]
      exact and_congr_right fun _ => ih _ _

/-- If `t`-step execution finishes at `out` with trace bound `cap`, then `out` also satisfies `cap`. -/
theorem programTraceBounded_final_le {k : ℕ} {L : Type} {p : Program k L}
    {q : L} {r : Registers k} {t : ℕ} {b : Bool} {out : Registers k} {cap : ℕ}
    (hex : Exec p q r t (b, out))
    (htr : ProgramTraceBounded p t q r cap) :
    ∀ j, (out j).length ≤ cap := by
  generalize hres : (b, out) = res at hex
  induction hex generalizing b out with
  | @halt q r res hs =>
    subst hres
    cases hc : p.code q with
    | halt _ =>
      simp [step, hc] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact htr.1
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next q r q' r' t' res hs _ ih =>
    apply ih (b := b) (out := out) _ hres
    cases hc : p.code q <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using htr.2
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using htr.2
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using htr.2
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using htr.2

private theorem step_length_le {k : ℕ} {L : Type} {p : Program k L} {q q' : L}
    {r r' : Registers k} {B : ℕ} (hB : ∀ j, (r j).length ≤ B)
    (hs : step p q r = .inr (q', r')) : ∀ j, (r' j).length ≤ B + 1 := by
  cases hc : p.code q with
  | halt _ => simp [step, hc] at hs
  | goto _ =>
    simp [step, hc] at hs
    rcases hs with ⟨_, rfl⟩
    exact fun j => (hB j).trans (Nat.le_succ B)
  | push i b _ =>
    simp [step, hc] at hs
    rcases hs with ⟨_, rfl⟩
    intro j
    by_cases hj : j = i
    · subst hj; simpa [set_same] using Nat.add_le_add_right (hB j) 1
    · simp [set_other _ hj]; exact (hB j).trans (Nat.le_succ B)
  | pop i _ _ _ =>
    simp [step, hc] at hs
    rcases hs with ⟨_, rfl⟩
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [set_same, List.length_tail]
      have := hB j
      omega
    · simp [set_other _ hj]; exact (hB j).trans (Nat.le_succ B)
  | peek i _ _ _ =>
    simp [step, hc] at hs
    rcases hs with ⟨_, rfl⟩
    exact fun j => (hB j).trans (Nat.le_succ B)

/-- Any `t`-step execution starting with register lengths `≤ B₀` stays bounded by `B₀ + t`. -/
theorem programTraceBounded_of_exec {k : ℕ} {L : Type} {p : Program k L}
    {q : L} {r : Registers k} {t : ℕ} {res : Bool × Registers k}
    (hex : Exec p q r t res) {B₀ : ℕ} (hB : ∀ j, (r j).length ≤ B₀) :
    ProgramTraceBounded p t q r (B₀ + t) := by
  induction hex generalizing B₀ with
  | @halt q r res hs =>
    cases hc : p.code q with
    | halt b =>
      refine ⟨fun j => (hB j).trans (Nat.le_add_right _ _), ?_⟩
      simp [ProgramTraceBounded, hc]
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next q r q' r' t res hs _ ih =>
    have hB' : ∀ j, (r' j).length ≤ B₀ + 1 := step_length_le hB hs
    have hrec := ih hB'
    have hrec' : ProgramTraceBounded p t q' r' (B₀ + (t + 1)) :=
      hrec.mono (by omega)
    refine ⟨fun j => (hB j).trans (Nat.le_add_right _ _), ?_⟩
    cases hc : p.code q <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hrec'
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hrec'
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hrec'
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hrec'

private theorem programTraceBounded_seq_right {k : ℕ} {A B : Type} (p : Program k A)
    (q : Program k B) {fuel : ℕ} {b : B} {r : Registers k} {cap : ℕ}
    (hq : ProgramTraceBounded q fuel b r cap) :
    ProgramTraceBounded (seq p q) fuel (.inr b) r cap := by
  induction fuel generalizing b r with
  | zero => exact hq
  | succ fuel ih =>
    refine ⟨hq.1, ?_⟩
    cases hc : q.code b with
    | halt res => simp [ProgramTraceBounded, seq, hc, mapOp]
    | goto b' =>
      simp only [ProgramTraceBounded, seq, hc, mapOp]
      exact ih (by simpa [ProgramTraceBounded, hc] using hq.2)
    | push j v b' =>
      simp only [ProgramTraceBounded, seq, hc, mapOp]
      exact ih (by simpa [ProgramTraceBounded, hc] using hq.2)
    | pop j e z o =>
      simp only [ProgramTraceBounded, seq, hc, mapOp, branch_map]
      exact ih (by simpa [ProgramTraceBounded, hc] using hq.2)
    | peek j e z o =>
      simp only [ProgramTraceBounded, seq, hc, mapOp, branch_map]
      exact ih (by simpa [ProgramTraceBounded, hc] using hq.2)

theorem programTraceBounded_seq {k : ℕ} {A B : Type} (p : Program k A) (q : Program k B)
    {a : A} {r : Registers k} {t s : ℕ} {mid : Registers k} {cap : ℕ}
    (hp_exec : Exec p a r t (true, mid))
    (hp_trace : ProgramTraceBounded p t a r cap)
    (hq_trace : ProgramTraceBounded q s q.start mid cap) :
    ProgramTraceBounded (seq p q) (t + s) (.inl a) r cap := by
  generalize hres : (true, mid) = res at hp_exec
  induction hp_exec with
  | @halt a r res hs =>
    subst hres
    cases hc : p.code a with
    | halt b =>
      simp [step, hc] at hs
      rcases hs with ⟨rfl, rfl⟩
      simp only [Nat.add_comm 1 s]
      refine ⟨hp_trace.1, ?_⟩
      simp only [seq, hc, mapOp, ↓reduceIte]
      exact programTraceBounded_seq_right p q hq_trace
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next a r a' r' t' res hs _ ih =>
    have hp_trace' : ProgramTraceBounded p t' a' r' cap := by
      cases hc : p.code a <;> simp [step, hc] at hs
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
    have hrec := ih hp_trace' hres
    have hadd : t' + 1 + s = (t' + s) + 1 := by omega
    rw [hadd]
    refine ⟨hp_trace.1, ?_⟩
    cases hc : p.code a <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp, branch_map] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp, branch_map] using hrec

theorem programTraceBounded_seq_failure {k : ℕ} {A B : Type} (p : Program k A) (q : Program k B)
    {a : A} {r : Registers k} {t : ℕ} {out : Registers k} {cap : ℕ}
    (hp_exec : Exec p a r t (false, out))
    (hp_trace : ProgramTraceBounded p t a r cap) :
    ProgramTraceBounded (seq p q) t (.inl a) r cap := by
  generalize hres : (false, out) = res at hp_exec
  induction hp_exec with
  | @halt a r res hs =>
    subst hres
    cases hc : p.code a with
    | halt b =>
      simp [step, hc] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨hp_trace.1, ?_⟩
      simp [ProgramTraceBounded, seq, hc, mapOp]
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next a r a' r' t' res hs _ ih =>
    have hp_trace' : ProgramTraceBounded p t' a' r' cap := by
      cases hc : p.code a <;> simp [step, hc] at hs
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
    have hrec := ih hp_trace' hres
    refine ⟨hp_trace.1, ?_⟩
    cases hc : p.code a <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp, branch_map] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, seq, hc, mapOp, branch_map] using hrec

theorem programTraceBounded_loop_exit {k : ℕ} {L : Type} (p : Program k L)
    {a : L} {r : Registers k} {t : ℕ} {out : Registers k} {cap : ℕ}
    (hp_exec : Exec p a r t (false, out))
    (hp_trace : ProgramTraceBounded p t a r cap) :
    ProgramTraceBounded (loop p) t a r cap := by
  generalize hres : (false, out) = res at hp_exec
  induction hp_exec with
  | @halt a r res hs =>
    subst hres
    cases hc : p.code a with
    | halt b =>
      simp [step, hc] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨hp_trace.1, ?_⟩
      simp [ProgramTraceBounded, loop, hc, mapOp]
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next a r a' r' t' res hs _ ih =>
    have hp_trace' : ProgramTraceBounded p t' a' r' cap := by
      cases hc : p.code a <;> simp [step, hc] at hs
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
    have hrec := ih hp_trace' hres
    refine ⟨hp_trace.1, ?_⟩
    cases hc : p.code a <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec

theorem programTraceBounded_loop_next {k : ℕ} {L : Type} (p : Program k L)
    {a : L} {r : Registers k} {t s : ℕ} {mid : Registers k} {cap : ℕ}
    (hp_exec : Exec p a r t (true, mid))
    (hp_trace : ProgramTraceBounded p t a r cap)
    (hloop_trace : ProgramTraceBounded (loop p) s p.start mid cap) :
    ProgramTraceBounded (loop p) (t + s) a r cap := by
  generalize hres : (true, mid) = res at hp_exec
  induction hp_exec with
  | @halt a r res hs =>
    subst hres
    cases hc : p.code a with
    | halt b =>
      simp [step, hc] at hs
      rcases hs with ⟨rfl, rfl⟩
      simp only [Nat.add_comm 1 s]
      refine ⟨hp_trace.1, ?_⟩
      simpa [ProgramTraceBounded, loop, hc, mapOp] using hloop_trace
    | goto _ | push _ _ _ | pop _ _ _ _ | peek _ _ _ _ => simp [step, hc] at hs
  | @next a r a' r' t' res hs _ ih =>
    have hp_trace' : ProgramTraceBounded p t' a' r' cap := by
      cases hc : p.code a <;> simp [step, hc] at hs
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
      · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, hc] using hp_trace.2
    have hrec := ih hp_trace' hres
    have hadd : t' + 1 + s = (t' + s) + 1 := by omega
    rw [hadd]
    refine ⟨hp_trace.1, ?_⟩
    cases hc : p.code a <;> simp [step, hc] at hs
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec
    · rcases hs with ⟨rfl, rfl⟩; simpa [ProgramTraceBounded, loop, hc, mapOp] using hrec

/-! ## 3. Polynomial-time combinators and `regDSL_kit` -/

theorem polyTime_const_nil : TMPolyTime (fun _ : Word => ([] : Word)) := by
  refine polyTime_of_program (clear (k := 0) 0) Encoding.bool
    (fun n => n + 2) ((_root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 2)) ?_
  intro x
  refine ⟨x.length + 2, regSet (initRegs 0 x) 0 [], le_rfl, ?_, by simp⟩
  exact exec_clear (0 : Fin 1) (initRegs 0 x)

theorem polyTime_cons (b : Bool) : TMPolyTime (fun x : Word => b :: x) := by
  refine polyTime_of_program (push (k := 0) 0 b) Encoding.bool
    (fun _ => 2) (_root_.Complexity.PolynomialBound.constant 2) ?_
  intro x
  refine ⟨2, regSet (initRegs 0 x) 0 (b :: x), le_rfl, ?_, by simp⟩
  exact exec_push (0 : Fin 1) b (initRegs 0 x)

theorem polyTime_const (c : Word) : TMPolyTime (fun _ => c) := by
  induction c with
  | nil => exact polyTime_const_nil
  | cons b c ih => exact _root_.Complexity.polyTime_comp (polyTime_cons b) ih

theorem polyTime_tail : TMPolyTime (List.tail (α := Bool)) := by
  refine polyTime_of_program (pop (k := 0) 0) Encoding.bool
    (fun _ => 2) (_root_.Complexity.PolynomialBound.constant 2) ?_
  intro x
  refine ⟨2, regSet (initRegs 0 x) 0 x.tail, le_rfl, ?_, by simp⟩
  exact exec_pop (0 : Fin 1) (initRegs 0 x)

private def headBoolProg : Program 0 (Sum Unit (Sum Unit (Sum (Sum Bool Bool) (Sum Bool Bool)))) :=
  peekCase (0 : Fin 1)
    (stop 0 true)
    (seq (clear (0 : Fin 1)) (push (0 : Fin 1) false))
    (seq (clear (0 : Fin 1)) (push (0 : Fin 1) true))

private def headBoolEnc :
    Encoding (Sum Unit (Sum Unit (Sum (Sum Bool Bool) (Sum Bool Bool)))) :=
  Encoding.sum Encoding.unit
    (Encoding.sum Encoding.unit
      (Encoding.sum (Encoding.sum Encoding.bool Encoding.bool)
        (Encoding.sum Encoding.bool Encoding.bool)))

theorem polyTime_headBool :
    TMPolyTime (fun x => match x with | b :: _ => [b] | [] => []) := by
  refine polyTime_of_program headBoolProg headBoolEnc (fun n => n + 5)
    (_root_.Complexity.PolynomialBound.identity.add (_root_.Complexity.PolynomialBound.constant 5)) ?_
  intro x
  cases x with
  | nil =>
    refine ⟨2, initRegs 0 [], by omega, ?_, rfl⟩
    exact exec_peekCase_empty (0 : Fin 1) _ _ _ (by simp) (exec_stop 0 true (initRegs 0 []))
  | cons b xs =>
    cases b with
    | false =>
      have hex := exec_peekCase_zero (0 : Fin 1) (stop 0 true)
        (seq (clear (0 : Fin 1)) (push (0 : Fin 1) false))
        (seq (clear (0 : Fin 1)) (push (0 : Fin 1) true))
        (r := initRegs 0 (false :: xs)) (tail := xs) (by simp)
        (exec_seq (clear (0 : Fin 1)) (push (0 : Fin 1) false)
          (exec_clear (0 : Fin 1) (initRegs 0 (false :: xs)))
          (exec_push (0 : Fin 1) false _))
      refine ⟨(false :: xs).length + 2 + 2 + 1, _, by simp, hex, rfl⟩
    | true =>
      have hex := exec_peekCase_one (0 : Fin 1) (stop 0 true)
        (seq (clear (0 : Fin 1)) (push (0 : Fin 1) false))
        (seq (clear (0 : Fin 1)) (push (0 : Fin 1) true))
        (r := initRegs 0 (true :: xs)) (tail := xs) (by simp)
        (exec_seq (clear (0 : Fin 1)) (push (0 : Fin 1) true)
          (exec_clear (0 : Fin 1) (initRegs 0 (true :: xs)))
          (exec_push (0 : Fin 1) true _))
      refine ⟨(true :: xs).length + 2 + 2 + 1, _, by simp, hex, rfl⟩

private def isEmptyProg : Program 0 (Sum Unit (Sum Bool (Sum Bool Bool))) :=
  peekCase (0 : Fin 1) (push (0 : Fin 1) true) (clear (0 : Fin 1)) (clear (0 : Fin 1))

private def isEmptyEnc : Encoding (Sum Unit (Sum Bool (Sum Bool Bool))) :=
  Encoding.sum Encoding.unit (Encoding.sum Encoding.bool (Encoding.sum Encoding.bool Encoding.bool))

theorem polyTime_isEmpty :
    TMPolyTime (fun x => if x.isEmpty then [true] else []) := by
  refine polyTime_of_program isEmptyProg isEmptyEnc (fun n => n + 3)
    (_root_.Complexity.PolynomialBound.identity.add (_root_.Complexity.PolynomialBound.constant 3)) ?_
  intro x
  cases x with
  | nil =>
    have hex := exec_peekCase_empty (0 : Fin 1) (push (0 : Fin 1) true)
      (clear (0 : Fin 1)) (clear (0 : Fin 1)) (r := initRegs 0 []) (by simp)
      (exec_push (0 : Fin 1) true (initRegs 0 []))
    exact ⟨3, _, by simp, hex, by simp⟩
  | cons b xs =>
    cases b with
    | false =>
      have hex := exec_peekCase_zero (0 : Fin 1) (push (0 : Fin 1) true)
        (clear (0 : Fin 1)) (clear (0 : Fin 1)) (r := initRegs 0 (false :: xs))
        (tail := xs) (by simp) (exec_clear (0 : Fin 1) (initRegs 0 (false :: xs)))
      exact ⟨(false :: xs).length + 2 + 1, _, by simp, hex, rfl⟩
    | true =>
      have hex := exec_peekCase_one (0 : Fin 1) (push (0 : Fin 1) true)
        (clear (0 : Fin 1)) (clear (0 : Fin 1)) (r := initRegs 0 (true :: xs))
        (tail := xs) (by simp) (exec_clear (0 : Fin 1) (initRegs 0 (true :: xs)))
      exact ⟨(true :: xs).length + 2 + 1, _, by simp, hex, rfl⟩

private def reverseProg : Program 2 (Sum (Fin 4) (Sum (Fin 4) (Fin 4))) :=
  seq (transfer (0 : Fin 3) 1) (seq (transfer 1 2) (transfer 2 0))

private def reverseEnc : Encoding (Sum (Fin 4) (Sum (Fin 4) (Fin 4))) :=
  Encoding.sum (Encoding.fin 3) (Encoding.sum (Encoding.fin 3) (Encoding.fin 3))

theorem polyTime_reverse : TMPolyTime (List.reverse (α := Bool)) := by
  refine polyTime_of_program reverseProg reverseEnc (fun n => 6 * n + 6)
    (((_root_.Complexity.PolynomialBound.constant 6).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 6)) ?_
  intro x
  let r0 : Registers 2 := initRegs 2 x
  let r1 := regSet (regSet r0 0 []) 1 x.reverse
  let r2 := regSet (regSet r1 1 []) 2 x
  let r3 := regSet (regSet r2 2 []) 0 x.reverse
  have h1 : Exec (transfer (0 : Fin 3) 1) 0 r0 (2 * x.length + 2) (true, r1) := by
    simpa [r0, r1] using exec_transfer (0 : Fin 3) 1 (by decide) r0
  have hr1_1 : r1 1 = x.reverse := by simp [r1]
  have hr1_2 : r1 2 = [] := by simp [r1, r0]
  have hr1_0 : r1 0 = [] := by simp [r1]
  have h2 : Exec (transfer (1 : Fin 3) 2) 0 r1 (2 * x.length + 2) (true, r2) := by
    have := exec_transfer (1 : Fin 3) 2 (by decide) r1
    simpa [hr1_1, hr1_2, r2] using this
  have hr2_2 : r2 2 = x := by simp [r2]
  have hr2_0 : r2 0 = [] := by simp [r2, hr1_0]
  have h3 : Exec (transfer (2 : Fin 3) 0) 0 r2 (2 * x.length + 2) (true, r3) := by
    have := exec_transfer (2 : Fin 3) 0 (by decide) r2
    simpa [hr2_2, hr2_0, r3] using this
  refine ⟨2 * x.length + 2 + (2 * x.length + 2 + (2 * x.length + 2)), r3, by omega,
    exec_seq _ _ h1 (exec_seq _ _ h2 h3), ?_⟩
  simp [r3]

theorem polyTime_append {f g : Word → Word} (hf : TMPolyTime f) (hg : TMPolyTime g) :
    TMPolyTime (fun x => f x ++ g x) := by
  obtain ⟨Mf, cf, kf, hMf⟩ := hf
  obtain ⟨Mg, cg, kg, hMg⟩ := hg
  let hk : 2 ≤ 4 := by decide
  let nf := _root_.Complexity.TapeToStacks.normalized Mf
  let ng := _root_.Complexity.TapeToStacks.normalized Mg
  let p := seq (copy (0 : Fin 5) 3 1)
    (seq (embed hk nf)
      (seq (transfer (0 : Fin 5) 4)
        (seq (copy (3 : Fin 5) 0 1)
          (seq (embed hk ng) (transfer (4 : Fin 5) 0)))))
  let e := Encoding.sum copyMapEncoding
    (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mf)
      (Encoding.sum (Encoding.fin 3)
        (Encoding.sum copyMapEncoding
          (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mg) (Encoding.fin 3)))))
  let bound : ℕ → ℕ := fun n =>
    5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound cf kf n + 2) +
    (2 * (n + 2 * _root_.Complexity.powerBound cf kf n) + 2 +
    (n + 2 * _root_.Complexity.powerBound cf kf n + 5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound cg kg n + 2) +
    (2 * (n + 2 * _root_.Complexity.powerBound cf kf n) + 2)))))
  have hbound : TMPolyBound bound := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hpf := _root_.Complexity.PolynomialBound.power cf kf
    have hpg := _root_.Complexity.PolynomialBound.power cg kg
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have hfx := hid.add ((hc 2).mul hpf)
    have ht1 := (hc 5).mul hid |>.add (hc 6)
    have ht2 := (hc 18).mul ((hid.add hpf).add (hc 2))
    have ht3 := ((hc 2).mul hfx).add (hc 2)
    have ht4 := ((hfx.add ((hc 5).mul hid)).add (hc 6))
    have ht5 := (hc 18).mul ((hid.add hpg).add (hc 2))
    have ht6 := ((hc 2).mul hfx).add (hc 2)
    exact ht1.add (ht2.add (ht3.add (ht4.add (ht5.add ht6))))
  refine polyTime_of_program p e bound hbound ?_
  intro x
  obtain ⟨tf, outf, htf, hrunf, houtf⟩ := hMf x
  obtain ⟨tg, outg, htg, hrung, houtg⟩ := hMg x
  have hlenf : outf.output.length ≤ x.length + 2 * tf :=
    _root_.Complexity.runInput_output_length_le Mf tf x (true, outf) hrunf
  let r0 : Registers 4 := initRegs 4 x
  let r1 := regSet r0 (3 : Fin 5) x
  have hstep1 : Exec (copy (0 : Fin 5) 3 1) (.inl false) r0 (5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_copy (0 : Fin 5) 3 1 (by decide) (by decide) (by decide) r0 (by simp [r0])
  obtain ⟨t2, ht2, hstep2⟩ := exec_embedded_normalized hk Mf tf x outf hrunf r1
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
  let r2 := extend hk r1 (_root_.Complexity.TapeToStacks.regs outf.output [] [])
  let r3 := regSet (regSet r2 (0 : Fin 5) []) 4 (outf.output.reverse ++ r1 4)
  have hstep3 : Exec (transfer (0 : Fin 5) 4) 0 r2 (2 * outf.output.length + 2) (true, r3) := by
    have := exec_transfer (0 : Fin 5) 4 (by decide) r2
    simpa [r2, r3] using this
  have hr3_0 : r3 0 = [] := by simp [r3]
  have hr3_1 : r3 1 = [] := by simp [r3, r2]
  have hr3_2 : r3 2 = [] := by simp [r3, r2]
  have hr3_3 : r3 3 = x := by simp [r3, r2, r1]
  have hr3_4 : r3 4 = outf.output.reverse := by simp [r3, r1, r0]
  let r4 := regSet r3 (0 : Fin 5) x
  have hstep4 : Exec (copy (3 : Fin 5) 0 1) (.inl false) r3 (5 * x.length + 6) (true, r4) := by
    have := exec_copy (3 : Fin 5) 0 1 (by decide) (by decide) (by decide) r3 hr3_1
    simpa [hr3_0, hr3_3, r4] using this
  obtain ⟨t5, ht5, hstep5⟩ := exec_embedded_normalized hk Mg tg x outg hrung r4
    (by simp [r4]) (by simp [r4, hr3_1]) (by simp [r4, hr3_2])
  let r5 := extend hk r4 (_root_.Complexity.TapeToStacks.regs outg.output [] [])
  let r6 := regSet (regSet r5 (4 : Fin 5) []) 0 (outf.output ++ outg.output)
  have hr5_4 : r5 4 = outf.output.reverse := by simp [r5, r4, hr3_4]
  have hr5_0 : r5 0 = outg.output := by simp [r5]
  have hstep6 : Exec (transfer (4 : Fin 5) 0) 0 r5 (2 * outf.output.length + 2) (true, r6) := by
    have := exec_transfer (4 : Fin 5) 0 (by decide) r5
    simpa [hr5_4, hr5_0, r6] using this
  have hfull := exec_seq _ _ hstep1 (exec_seq _ _ hstep2
    (exec_seq _ _ hstep3 (exec_seq _ _ hstep4 (exec_seq _ _ hstep5 hstep6))))
  refine ⟨_, r6, ?_, hfull, ?_⟩
  · simp only [bound]
    have hf_le : outf.output.length ≤ x.length + 2 * _root_.Complexity.powerBound cf kf x.length := by
      omega
    have h2 : t2 ≤ 18 * (x.length + _root_.Complexity.powerBound cf kf x.length + 2) := by omega
    have h5 : t5 ≤ 18 * (x.length + _root_.Complexity.powerBound cg kg x.length + 2) := by omega
    omega
  · simp [r6, hr5_4, hr5_0, houtf, houtg]

/-- Pop bits from register `1`, pushing each bit twice onto register `0`. -/
private def dblPop : Program 1 (Fin 6) where
  start := 0
  code := fun q =>
    if q = 0 then .pop 1 1 2 4
    else if q = 1 then .halt true
    else if q = 2 then .push 0 false 3
    else if q = 3 then .push 0 false 0
    else if q = 4 then .push 0 true 5
    else .push 0 true 0

private theorem dbl_append (u v : Word) : dbl (u ++ v) = dbl u ++ dbl v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [dbl, ih]

private theorem exec_dblPop (xs : Word) (r : Registers 1) (hr : r 1 = xs) :
    Exec dblPop 0 r (3 * xs.length + 2)
      (true, regSet (regSet r 1 []) 0 (dbl xs.reverse ++ r 0)) := by
  induction xs generalizing r with
  | nil =>
    have hset : regSet (regSet r 1 []) 0 (r 0) = regSet r 1 [] := by
      funext a
      by_cases ha : a = 0
      · subst ha; simp
      · simp [set_other _ ha]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, dbl_nil,
      List.nil_append, hset]
    apply Exec.next (q' := 1) (r' := regSet r 1 [])
    · simp [step, dblPop, hr, branch]
    · exact .halt (by simp [step, dblPop])
  | cons b xs ih =>
    let r₁ := regSet r 1 xs
    let r₂ := regSet r₁ 0 (b :: r₁ 0)
    let r₃ := regSet r₂ 0 (b :: r₂ 0)
    have hpop : step dblPop 0 r = .inr ((if b then 4 else 2), r₁) := by
      cases b <;> simp [step, dblPop, hr, branch, r₁]
    have hp1 : step dblPop (if b then 4 else 2) r₁ = .inr ((if b then 5 else 3), r₂) := by
      cases b <;> simp [step, dblPop, r₂]
    have hp2 : step dblPop (if b then 5 else 3) r₂ = .inr (0, r₃) := by
      cases b <;> simp [step, dblPop, r₃]
    have hr3_1 : r₃ 1 = xs := by simp [r₃, r₂, r₁]
    have hrec := ih r₃ hr3_1
    have hout : regSet (regSet r₃ 1 []) 0 (dbl xs.reverse ++ r₃ 0) =
        regSet (regSet r 1 []) 0 (dbl (b :: xs).reverse ++ r 0) := by
      funext a
      by_cases ha0 : a = 0
      · subst ha0
        simp [r₃, r₂, r₁, List.reverse_cons, dbl_append, dbl, List.append_assoc]
      · by_cases ha1 : a = 1
        · subst ha1; simp [ha0]
        · simp [r₃, r₂, r₁, set_other _ ha0, set_other _ ha1]
    rw [hout] at hrec
    have hh := Exec.next hpop (Exec.next hp1 (Exec.next hp2 hrec))
    simpa [Nat.mul_add, Nat.add_assoc] using hh

theorem polyTime_dbl : TMPolyTime dbl := by
  let p := seq (transfer (0 : Fin 2) 1) dblPop
  let e := Encoding.sum (Encoding.fin 3) (Encoding.fin 5)
  refine polyTime_of_program p e (fun n => 5 * n + 4)
    (((_root_.Complexity.PolynomialBound.constant 5).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 4)) ?_
  intro x
  let r0 : Registers 1 := initRegs 1 x
  let r1 := regSet (regSet r0 0 []) 1 x.reverse
  have h1 : Exec (transfer (0 : Fin 2) 1) 0 r0 (2 * x.length + 2) (true, r1) := by
    simpa [r0, r1] using exec_transfer (0 : Fin 2) 1 (by decide) r0
  have hr1_1 : r1 1 = x.reverse := by simp [r1]
  have h2 := exec_dblPop x.reverse r1 hr1_1
  refine ⟨2 * x.length + 2 + (3 * x.reverse.length + 2), _, by simp; omega,
    exec_seq _ _ h1 h2, ?_⟩
  simp [r1, r0]

theorem polyTime_pair_fun {f g : Word → Word} (hf : TMPolyTime f) (hg : TMPolyTime g) :
    TMPolyTime (fun x => pair (f x) (g x)) := by
  have h1 : TMPolyTime (fun x => dbl (f x)) := _root_.Complexity.polyTime_comp polyTime_dbl hf
  have h2 : TMPolyTime (fun x => false :: g x) := _root_.Complexity.polyTime_comp (polyTime_cons false) hg
  have h3 : TMPolyTime (fun x => true :: false :: g x) :=
    _root_.Complexity.polyTime_comp (polyTime_cons true) h2
  have h4 := polyTime_append h1 h3
  exact _root_.Complexity.polyTime_congr (fun x => by simp [pair, sep]) h4

/-- Unpair `reg 0`: if `unpair z = some (x, y)`, halts `true` with `reg 0 = y`,
`reg 1 = x.reverse ++ r 1`; otherwise halts `false`. -/
private def unpairProg : Program 2 (Fin 7) where
  start := 0
  code := fun q =>
    if q = 0 then .pop 0 1 2 3
    else if q = 1 then .halt false
    else if q = 2 then .pop 0 1 4 1
    else if q = 3 then .pop 0 1 6 5
    else if q = 4 then .push 1 false 0
    else if q = 5 then .push 1 true 0
    else .halt true

private theorem exec_unpair_some (x y : Word) (r : Registers 2) (hr : r 0 = pair x y) :
    Exec unpairProg 0 r (3 * x.length + 3)
      (true, regSet (regSet r 0 y) 1 (x.reverse ++ r 1)) := by
  induction x generalizing r with
  | nil =>
    have hr' : r 0 = true :: false :: y := by simpa using hr
    let r₁ := regSet r 0 (false :: y)
    let r₂ := regSet r₁ 0 y
    have h1 : step unpairProg 0 r = .inr (3, r₁) := by
      simp [step, unpairProg, hr', branch, r₁]
    have h2 : step unpairProg 3 r₁ = .inr (6, r₂) := by
      simp [step, unpairProg, r₁, branch, r₂]
    have h3 : step unpairProg 6 r₂ = .inl (true, r₂) := by
      simp [step, unpairProg]
    have hr2 : r₂ = regSet (regSet r 0 y) 1 (([] : Word).reverse ++ r 1) := by
      funext a
      by_cases ha0 : a = 0
      · subst ha0; simp [r₂, r₁]
      · by_cases ha1 : a = 1
        · subst ha1; simp [r₂, r₁, ha0]
        · simp [r₂, r₁, set_other _ ha0, set_other _ ha1]
    rw [← hr2]
    exact Exec.next h1 (Exec.next h2 (.halt h3))
  | cons b bs ih =>
    have hr' : r 0 = b :: b :: pair bs y := by simpa [pair_cons] using hr
    let r₁ := regSet r 0 (b :: pair bs y)
    let r₂ := regSet r₁ 0 (pair bs y)
    let r₃ := regSet r₂ 1 (b :: r₂ 1)
    have h1 : step unpairProg 0 r = .inr ((if b then 3 else 2), r₁) := by
      cases b <;> simp [step, unpairProg, hr', branch, r₁]
    have h2 : step unpairProg (if b then 3 else 2) r₁ =
        .inr ((if b then 5 else 4), r₂) := by
      cases b <;> simp [step, unpairProg, r₁, branch, r₂]
    have h3 : step unpairProg (if b then 5 else 4) r₂ = .inr (0, r₃) := by
      cases b <;> simp [step, unpairProg, r₃]
    have hrec := ih r₃ (by simp [r₃, r₂])
    have hout : regSet (regSet r₃ 0 y) 1 (bs.reverse ++ r₃ 1) =
        regSet (regSet r 0 y) 1 ((b :: bs).reverse ++ r 1) := by
      funext a
      by_cases ha1 : a = 1
      · subst ha1; simp [r₃, r₂, r₁, List.reverse_cons, List.append_assoc]
      · by_cases ha0 : a = 0
        · subst ha0; simp [ha1]
        · simp [r₃, r₂, r₁, set_other _ ha0, set_other _ ha1]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 (Exec.next h3 hrec))
    simpa [Nat.mul_add, Nat.add_assoc] using hh

private theorem exec_unpair_none (z : Word) (hz : unpair z = none) (r : Registers 2) (hr : r 0 = z) :
    ∃ t, t ≤ 3 * z.length + 3 ∧ ∃ r', Exec unpairProg 0 r t (false, r') := by
  induction hn : z.length using Nat.strong_induction_on generalizing z r with
  | _ n ih =>
    rcases z with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
    · refine ⟨2, by simp, regSet r 0 [], ?_⟩
      apply Exec.next (q' := 1) (r' := regSet r 0 [])
      · simp [step, unpairProg, hr, branch]
      · exact .halt (by simp [step, unpairProg])
    · refine ⟨3, by simp, regSet (regSet r 0 []) 0 [], ?_⟩
      apply Exec.next (q' := if b₁ then 3 else 2) (r' := regSet r 0 [])
      · cases b₁ <;> simp [step, unpairProg, hr, branch]
      · apply Exec.next (q' := 1) (r' := regSet (regSet r 0 []) 0 [])
        · cases b₁ <;> simp [step, unpairProg, branch]
        · exact .halt (by simp [step, unpairProg])
    · cases b₁ <;> cases b₂
      · have hrest : unpair rest = none := by
          cases hu : unpair rest with
          | none => rfl
          | some p => simp [unpair, hu] at hz
        let r₁ := regSet r 0 (false :: rest)
        let r₂ := regSet r₁ 0 rest
        let r₃ := regSet r₂ 1 (false :: r₂ 1)
        obtain ⟨t, ht, r', hrec⟩ := ih rest.length (by simp [← hn]) rest hrest r₃ rfl (by simp [r₃, r₂])
        refine ⟨t + 3, by simp [← hn]; omega, r', ?_⟩
        apply Exec.next (q' := 2) (r' := r₁)
        · simp [step, unpairProg, hr, branch, r₁]
        · apply Exec.next (q' := 4) (r' := r₂)
          · simp [step, unpairProg, r₁, branch, r₂]
          · apply Exec.next (q' := 0) (r' := r₃)
            · simp [step, unpairProg, r₃]
            · exact hrec
      · refine ⟨3, by simp, regSet (regSet r 0 (true :: rest)) 0 rest, ?_⟩
        apply Exec.next (q' := 2) (r' := regSet r 0 (true :: rest))
        · simp [step, unpairProg, hr, branch]
        · apply Exec.next (q' := 1) (r' := regSet (regSet r 0 (true :: rest)) 0 rest)
          · simp [step, unpairProg, branch]
          · exact .halt (by simp [step, unpairProg])
      · simp [unpair] at hz
      · have hrest : unpair rest = none := by
          cases hu : unpair rest with
          | none => rfl
          | some p => simp [unpair, hu] at hz
        let r₁ := regSet r 0 (true :: rest)
        let r₂ := regSet r₁ 0 rest
        let r₃ := regSet r₂ 1 (true :: r₂ 1)
        have hlen_lt : rest.length < n := by rw [← hn]; simp
        obtain ⟨t, ht, r', hrec⟩ := ih rest.length hlen_lt rest hrest r₃ rfl (by simp [r₃, r₂])
        refine ⟨t + 3, by rw [← hn]; simp; omega, r', ?_⟩
        apply Exec.next (q' := 3) (r' := r₁)
        · simp [step, unpairProg, hr, branch, r₁]
        · apply Exec.next (q' := 5) (r' := r₂)
          · simp [step, unpairProg, r₁, branch, r₂]
          · apply Exec.next (q' := 0) (r' := r₃)
            · simp [step, unpairProg, r₃]
            · exact hrec

theorem polyTime_fst : TMPolyTime SLC.Complexity.fst := by
  let onT := seq (clear (0 : Fin 3)) (transfer (1 : Fin 3) 0)
  let p := ifProg unpairProg onT (clear (0 : Fin 3))
  let e := ifEncoding (Encoding.fin 6) (Encoding.sum Encoding.bool (Encoding.fin 3)) Encoding.bool
  refine polyTime_of_program p e (fun n => 7 * n + 8)
    (((_root_.Complexity.PolynomialBound.constant 7).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 8)) ?_
  intro z
  let r0 := initRegs 2 z
  cases hz : unpair z with
  | none =>
    obtain ⟨t, ht, r', hex⟩ := exec_unpair_none z hz r0 (by simp [r0])
    have hclr := exec_clear (0 : Fin 3) r'
    have hlen : (r' 0).length ≤ z.length + t := by
      have hlen0 : ∀ k, (r0 k).length ≤ z.length := initRegs_length_le 2 z
      have hrun := compile_exec (Encoding.fin 6) hex
      exact _root_.Complexity.StackMachine.run_length_le (compile unpairProg (Encoding.fin 6))
        t ⟨(Encoding.fin 6).encode 0, r0⟩ (false, r') hrun z.length hlen0 0
    have hfull := exec_ifProg_false unpairProg onT (clear (0 : Fin 3)) hex hclr
    refine ⟨t + ((r' 0).length + 2), _, by omega, hfull, ?_⟩
    simp [SLC.Complexity.fst, hz]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hz_eq := pair_of_unpair hz
    have hx_le : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hy_le : y.length ≤ z.length := by rw [hz_eq]; simp
    have hex := exec_unpair_some x y r0 (by simp [r0, hz_eq])
    let mid := regSet (regSet r0 0 y) 1 (x.reverse ++ r0 1)
    let mid1 := regSet mid 0 []
    have hclr := exec_clear (0 : Fin 3) mid
    have htr := exec_transfer (1 : Fin 3) 0 (by decide) mid1
    have hfull := exec_ifProg_true unpairProg onT (clear (0 : Fin 3)) hex (exec_seq _ _ hclr htr)
    have hmid0 : (mid 0).length = y.length := by simp [mid]
    have hmid1 : (mid1 1).length = x.length := by simp [mid1, mid, r0]
    refine ⟨3 * x.length + 3 + ((mid 0).length + 2 + (2 * (mid1 1).length + 2)), _,
      by omega, hfull, ?_⟩
    simp [mid1, mid, r0, SLC.Complexity.fst, hz]

theorem polyTime_snd : TMPolyTime sndWord := by
  let onT := stop 2 true
  let p := ifProg unpairProg onT (clear (0 : Fin 3))
  let e := ifEncoding (Encoding.fin 6) Encoding.unit Encoding.bool
  refine polyTime_of_program p e (fun n => 7 * n + 8)
    (((_root_.Complexity.PolynomialBound.constant 7).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 8)) ?_
  intro z
  let r0 := initRegs 2 z
  cases hz : unpair z with
  | none =>
    obtain ⟨t, ht, r', hex⟩ := exec_unpair_none z hz r0 (by simp [r0])
    have hlen : (r' 0).length ≤ z.length + t := by
      have hlen0 : ∀ k, (r0 k).length ≤ z.length := initRegs_length_le 2 z
      have hrun := compile_exec (Encoding.fin 6) hex
      exact _root_.Complexity.StackMachine.run_length_le (compile unpairProg (Encoding.fin 6))
        t ⟨(Encoding.fin 6).encode 0, r0⟩ (false, r') hrun z.length hlen0 0
    have hfull := exec_ifProg_false unpairProg onT (clear (0 : Fin 3)) hex (exec_clear (0 : Fin 3) r')
    refine ⟨t + ((r' 0).length + 2), _, by omega, hfull, ?_⟩
    simp [sndWord, hz]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hz_eq := pair_of_unpair hz
    have hx_le : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hex := exec_unpair_some x y r0 (by simp [r0, hz_eq])
    let mid := regSet (regSet r0 0 y) 1 (x.reverse ++ r0 1)
    have hfull := exec_ifProg_true unpairProg onT (clear (0 : Fin 3)) hex (exec_stop 2 true mid)
    refine ⟨3 * x.length + 3 + 1, _, by omega, hfull, ?_⟩
    simp [mid, sndWord, hz]

theorem polyTime_isPair : TMPolyTime (fun z => if (unpair z).isSome then [true] else []) := by
  let onT := seq (clear (0 : Fin 3)) (push (0 : Fin 3) true)
  let p := ifProg unpairProg onT (clear (0 : Fin 3))
  let e := ifEncoding (Encoding.fin 6) (Encoding.sum Encoding.bool Encoding.bool) Encoding.bool
  refine polyTime_of_program p e (fun n => 7 * n + 8)
    (((_root_.Complexity.PolynomialBound.constant 7).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 8)) ?_
  intro z
  let r0 := initRegs 2 z
  cases hz : unpair z with
  | none =>
    obtain ⟨t, ht, r', hex⟩ := exec_unpair_none z hz r0 (by simp [r0])
    have hlen : (r' 0).length ≤ z.length + t := by
      have hlen0 : ∀ k, (r0 k).length ≤ z.length := initRegs_length_le 2 z
      have hrun := compile_exec (Encoding.fin 6) hex
      exact _root_.Complexity.StackMachine.run_length_le (compile unpairProg (Encoding.fin 6))
        t ⟨(Encoding.fin 6).encode 0, r0⟩ (false, r') hrun z.length hlen0 0
    have hfull := exec_ifProg_false unpairProg onT (clear (0 : Fin 3)) hex (exec_clear (0 : Fin 3) r')
    refine ⟨t + ((r' 0).length + 2), _, by omega, hfull, ?_⟩
    simp [hz]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    have hz_eq := pair_of_unpair hz
    have hx_le : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hy_le : y.length ≤ z.length := by rw [hz_eq]; simp
    have hex := exec_unpair_some x y r0 (by simp [r0, hz_eq])
    let mid := regSet (regSet r0 0 y) 1 (x.reverse ++ r0 1)
    have hclr := exec_clear (0 : Fin 3) mid
    have hpsh := exec_push (0 : Fin 3) true (regSet mid 0 [])
    have hfull := exec_ifProg_true unpairProg onT (clear (0 : Fin 3)) hex (exec_seq _ _ hclr hpsh)
    have hmid0 : (mid 0).length = y.length := by simp [mid]
    refine ⟨3 * x.length + 3 + ((mid 0).length + 2 + 2), _, by omega, hfull, ?_⟩
    simp [mid, hz]

theorem polyTime_ite {c t e : Word → Word}
    (hc : TMPolyTime c) (ht : TMPolyTime t) (he : TMPolyTime e) :
    TMPolyTime (fun x => if !(c x).isEmpty then t x else e x) := by
  obtain ⟨Mc, cc, kc, hMc⟩ := hc
  obtain ⟨Mt, ct, kt, hMt⟩ := ht
  obtain ⟨Me, ce, ke, hMe⟩ := he
  let hk : 2 ≤ 3 := by decide
  let nc := _root_.Complexity.TapeToStacks.normalized Mc
  let nt := _root_.Complexity.TapeToStacks.normalized Mt
  let ne := _root_.Complexity.TapeToStacks.normalized Me
  let branch_t := seq (copy (3 : Fin 4) 0 1) (embed hk nt)
  let branch_e := seq (copy (3 : Fin 4) 0 1) (embed hk ne)
  let p := seq (copy (0 : Fin 4) 3 1) (seq (embed hk nc) (peekCase (0 : Fin 4) branch_e branch_t branch_t))
  let enc := Encoding.sum copyMapEncoding
    (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mc)
      (Encoding.sum Encoding.unit
        (Encoding.sum (Encoding.sum copyMapEncoding (_root_.Complexity.TapeToStacks.normalEncoding Me))
          (Encoding.sum (Encoding.sum copyMapEncoding (_root_.Complexity.TapeToStacks.normalEncoding Mt))
            (Encoding.sum copyMapEncoding (_root_.Complexity.TapeToStacks.normalEncoding Mt))))))
  let bound : ℕ → ℕ := fun n =>
    5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound cc kc n + 2) +
    ((n + 2 * _root_.Complexity.powerBound cc kc n + 5 * n + 6 +
      max (18 * (n + _root_.Complexity.powerBound ct kt n + 2))
          (18 * (n + _root_.Complexity.powerBound ce ke n + 2))) + 1))
  have hbound : TMPolyBound bound := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hpc := _root_.Complexity.PolynomialBound.power cc kc
    have hpt := _root_.Complexity.PolynomialBound.power ct kt
    have hpe := _root_.Complexity.PolynomialBound.power ce ke
    have hcst (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have hcx := hid.add ((hcst 2).mul hpc)
    have ht1 := ((hcst 5).mul hid).add (hcst 6)
    have ht2 := (hcst 18).mul ((hid.add hpc).add (hcst 2))
    have hbt := (hcst 18).mul ((hid.add hpt).add (hcst 2))
    have hbe := (hcst 18).mul ((hid.add hpe).add (hcst 2))
    have hmax : TMPolyBound (fun n => max (18 * (n + _root_.Complexity.powerBound ct kt n + 2))
        (18 * (n + _root_.Complexity.powerBound ce ke n + 2))) :=
      (hbt.add hbe).weaken (fun n => by omega)
    exact ht1.add (ht2.add (((hcx.add ((hcst 5).mul hid)).add (hcst 6)).add hmax |>.add (hcst 1)))
  refine polyTime_of_program p enc bound hbound ?_
  intro x
  obtain ⟨fc, outc, hfc, hrunc, houtc⟩ := hMc x
  have hlenc : outc.output.length ≤ x.length + 2 * fc :=
    _root_.Complexity.runInput_output_length_le Mc fc x (true, outc) hrunc
  let r0 : Registers 3 := initRegs 3 x
  let r1 := regSet r0 (3 : Fin 4) x
  have h1 : Exec (copy (0 : Fin 4) 3 1) (.inl false) r0 (5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_copy (0 : Fin 4) 3 1 (by decide) (by decide) (by decide) r0 (by simp [r0])
  obtain ⟨tc, htc, h2⟩ := exec_embedded_normalized hk Mc fc x outc hrunc r1
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
  let r2 := extend hk r1 (_root_.Complexity.TapeToStacks.regs outc.output [] [])
  have hr2_0 : r2 0 = outc.output := by simp [r2]
  have hr2_1 : r2 1 = [] := by simp [r2]
  have hr2_2 : r2 2 = [] := by simp [r2]
  have hr2_3 : r2 3 = x := by simp [r2, r1, r0]
  cases hcword : outc.output with
  | nil =>
    obtain ⟨fe, oute, hfe, hrune, houte⟩ := hMe x
    let r3 := regSet r2 (0 : Fin 4) x
    have h3 : Exec (copy (3 : Fin 4) 0 1) (.inl false) r2
        (outc.output.length + 5 * x.length + 6) (true, r3) := by
      have := exec_copy (3 : Fin 4) 0 1 (by decide) (by decide) (by decide) r2 hr2_1
      simpa [hr2_0, hr2_3, r3] using this
    obtain ⟨te, hte, h4⟩ := exec_embedded_normalized hk Me fe x oute hrune r3
      (by simp [r3]) (by simp [r3, hr2_1]) (by simp [r3, hr2_2])
    have hbranch := exec_peekCase_empty (0 : Fin 4) branch_e branch_t branch_t
      (by rw [hr2_0, hcword]) (exec_seq _ _ h3 h4)
    have hfull := exec_seq _ _ h1 (exec_seq _ _ h2 hbranch)
    refine ⟨_, _, ?_, hfull, ?_⟩
    · simp only [bound]
      have hle : outc.output.length ≤ x.length + 2 * _root_.Complexity.powerBound cc kc x.length := by
        omega
      have htc' : tc ≤ 18 * (x.length + _root_.Complexity.powerBound cc kc x.length + 2) := by omega
      have hte' : te ≤ 18 * (x.length + _root_.Complexity.powerBound ce ke x.length + 2) := by omega
      omega
    · simp [← houtc, hcword, houte]
  | cons b bs =>
    obtain ⟨ft, outt, hft, hrunt, houtt⟩ := hMt x
    let r3 := regSet r2 (0 : Fin 4) x
    have h3 : Exec (copy (3 : Fin 4) 0 1) (.inl false) r2
        (outc.output.length + 5 * x.length + 6) (true, r3) := by
      have := exec_copy (3 : Fin 4) 0 1 (by decide) (by decide) (by decide) r2 hr2_1
      simpa [hr2_0, hr2_3, r3] using this
    obtain ⟨tt, htt, h4⟩ := exec_embedded_normalized hk Mt ft x outt hrunt r3
      (by simp [r3]) (by simp [r3, hr2_1]) (by simp [r3, hr2_2])
    have hbranch : Exec (peekCase (0 : Fin 4) branch_e branch_t branch_t) (.inl ()) r2
        (outc.output.length + 5 * x.length + 6 + tt + 1)
        (true, extend hk r3 (_root_.Complexity.TapeToStacks.regs outt.output [] [])) := by
      cases b with
      | false =>
        exact exec_peekCase_zero (0 : Fin 4) branch_e branch_t branch_t
          (tail := bs) (by rw [hr2_0, hcword]) (exec_seq _ _ h3 h4)
      | true =>
        exact exec_peekCase_one (0 : Fin 4) branch_e branch_t branch_t
          (tail := bs) (by rw [hr2_0, hcword]) (exec_seq _ _ h3 h4)
    have hfull := exec_seq _ _ h1 (exec_seq _ _ h2 hbranch)
    refine ⟨_, _, ?_, hfull, ?_⟩
    · simp only [bound]
      have hle : outc.output.length ≤ x.length + 2 * _root_.Complexity.powerBound cc kc x.length := by
        omega
      have htc' : tc ≤ 18 * (x.length + _root_.Complexity.powerBound cc kc x.length + 2) := by omega
      have htt' : tt ≤ 18 * (x.length + _root_.Complexity.powerBound ct kt x.length + 2) := by omega
      omega
    · simp [← houtc, hcword, houtt]

/-- Compare registers `0` and `2` for equality, halting `true` (with `reg 0 = []`) iff equal. -/
private def eqRegsProg : Program 2 (Fin 6) where
  start := 0
  code := fun q =>
    if q = 0 then .pop 0 1 2 3
    else if q = 1 then .peek 2 4 5 5
    else if q = 2 then .pop 2 5 0 5
    else if q = 3 then .pop 2 5 5 0
    else if q = 4 then .halt true
    else .halt false

private theorem exec_eqRegs (v u : Word) (r : Registers 2) (hv : r 0 = v) (hu : r 2 = u) :
    ∃ t r', t ≤ 2 * v.length + 3 ∧
      Exec eqRegsProg 0 r t (decide (v = u), r') ∧
      (v = u → r' 0 = []) := by
  induction v generalizing u r with
  | nil =>
    cases u with
    | nil =>
      refine ⟨3, regSet r 0 [], by simp, ?_, fun _ => by simp⟩
      apply Exec.next (q' := 1) (r' := regSet r 0 [])
      · simp [step, eqRegsProg, hv, branch]
      · apply Exec.next (q' := 4) (r' := regSet r 0 [])
        · simp [step, eqRegsProg, hu, branch]
        · exact .halt (by simp [step, eqRegsProg])
    | cons b us =>
      refine ⟨3, regSet r 0 [], by simp, ?_, fun h => by cases h⟩
      apply Exec.next (q' := 1) (r' := regSet r 0 [])
      · simp [step, eqRegsProg, hv, branch]
      · apply Exec.next (q' := 5) (r' := regSet r 0 [])
        · cases b <;> simp [step, eqRegsProg, hu, branch]
        · exact .halt (by simp [step, eqRegsProg])
  | cons b vs ih =>
    cases u with
    | nil =>
      refine ⟨3, regSet (regSet r 0 vs) 2 [], by simp, ?_, fun h => by cases h⟩
      apply Exec.next (q' := if b then 3 else 2) (r' := regSet r 0 vs)
      · cases b <;> simp [step, eqRegsProg, hv, branch]
      · apply Exec.next (q' := 5) (r' := regSet (regSet r 0 vs) 2 [])
        · cases b <;> simp [step, eqRegsProg, hu, branch]
        · exact .halt (by simp [step, eqRegsProg])
    | cons b' us =>
      let r₁ := regSet r 0 vs
      let r₂ := regSet r₁ 2 us
      by_cases hbb : b = b'
      · subst hbb
        obtain ⟨t, r', ht, hex, heq⟩ := ih us r₂ (by simp [r₂, r₁]) (by simp [r₂])
        refine ⟨t + 2, r', by simp; omega, ?_, fun h => heq (List.cons.inj h).2⟩
        apply Exec.next (q' := if b then 3 else 2) (r' := r₁)
        · cases b <;> simp [step, eqRegsProg, hv, branch, r₁]
        · apply Exec.next (q' := 0) (r' := r₂)
          · cases b <;> simp [step, eqRegsProg, r₁, hu, branch, r₂]
          · simpa using hex
      · refine ⟨3, r₂, by simp, ?_, fun h => absurd (List.cons.inj h).1 hbb⟩
        apply Exec.next (q' := if b then 3 else 2) (r' := r₁)
        · cases b <;> simp [step, eqRegsProg, hv, branch, r₁]
        · apply Exec.next (q' := 5) (r' := r₂)
          · cases b <;> cases b' <;> simp_all [step, eqRegsProg, r₁, branch, r₂]
          · have hst : step eqRegsProg 5 r₂ = .inl (decide (b :: vs = b' :: us), r₂) := by
              simp [step, eqRegsProg, hbb]
            exact .halt hst

private theorem polyTime_eqPair :
    TMPolyTime (fun z => match unpair z with | some (u, v) => if u == v then [true] else [] | none => []) := by
  let cmpProg := seq (transfer (1 : Fin 3) 2)
    (ifProg eqRegsProg (push (0 : Fin 3) true) (clear (0 : Fin 3)))
  let p := ifProg unpairProg cmpProg (clear (0 : Fin 3))
  let e := ifEncoding (Encoding.fin 6)
    (Encoding.sum (Encoding.fin 3) (ifEncoding (Encoding.fin 5) Encoding.bool Encoding.bool))
    Encoding.bool
  refine polyTime_of_program p e (fun n => 12 * n + 14)
    (((_root_.Complexity.PolynomialBound.constant 12).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 14)) ?_
  intro z
  let r0 := initRegs 2 z
  cases hz : unpair z with
  | none =>
    obtain ⟨t, ht, r', hex⟩ := exec_unpair_none z hz r0 (by simp [r0])
    have hlen : (r' 0).length ≤ z.length + t := by
      have hlen0 : ∀ k, (r0 k).length ≤ z.length := initRegs_length_le 2 z
      have hrun := compile_exec (Encoding.fin 6) hex
      exact _root_.Complexity.StackMachine.run_length_le (compile unpairProg (Encoding.fin 6))
        t ⟨(Encoding.fin 6).encode 0, r0⟩ (false, r') hrun z.length hlen0 0
    have hfull := exec_ifProg_false unpairProg cmpProg (clear (0 : Fin 3)) hex (exec_clear (0 : Fin 3) r')
    refine ⟨t + ((r' 0).length + 2), _, by omega, hfull, ?_⟩
    simp [hz]
  | some uv =>
    obtain ⟨u, v⟩ := uv
    have hz_eq := pair_of_unpair hz
    have hu_le : u.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hv_le : v.length ≤ z.length := by rw [hz_eq]; simp
    have hex1 := exec_unpair_some u v r0 (by simp [r0, hz_eq])
    let mid1 := regSet (regSet r0 0 v) 1 u.reverse
    have hex1' : Exec unpairProg 0 r0 (3 * u.length + 3) (true, mid1) := by
      simpa [mid1, r0] using hex1
    let mid2 := regSet (regSet mid1 1 []) 2 u
    have hex2 : Exec (transfer (1 : Fin 3) 2) 0 mid1 (2 * u.length + 2) (true, mid2) := by
      have h1 : mid1 1 = u.reverse := by simp [mid1]
      have h2 : mid1 2 = [] := by simp [mid1, r0]
      have := exec_transfer (1 : Fin 3) 2 (by decide) mid1
      simpa [h1, h2, mid2] using this
    have hmid2_0 : mid2 0 = v := by simp [mid2, mid1]
    have hmid2_2 : mid2 2 = u := by simp [mid2]
    obtain ⟨teq, r', hteq, hex3, hr'0⟩ := exec_eqRegs v u mid2 hmid2_0 hmid2_2
    by_cases huv : v = u
    · subst huv
      have hex3' : Exec eqRegsProg 0 mid2 teq (true, r') := by simpa using hex3
      have hpsh := exec_push (0 : Fin 3) true r'
      have hcmp := exec_seq _ _ hex2 (exec_ifProg_true eqRegsProg (push (0 : Fin 3) true) (clear (0 : Fin 3)) hex3' hpsh)
      have hfull := exec_ifProg_true unpairProg cmpProg (clear (0 : Fin 3)) hex1' hcmp
      refine ⟨3 * v.length + 3 + (2 * v.length + 2 + (teq + 2)), _, by omega, hfull, ?_⟩
      simp [hz, hr'0 rfl]
    · have hex3' : Exec eqRegsProg 0 mid2 teq (false, r') := by simpa [huv] using hex3
      have hlen_r' : (r' 0).length ≤ z.length + teq := by
        have hlen_mid2 : ∀ k, (mid2 k).length ≤ z.length := by
          intro k
          rcases fin_three_cases k with rfl | rfl | rfl
          · simpa [hmid2_0] using hv_le
          · simp [mid2]
          · simpa [hmid2_2] using hu_le
        have hrun := compile_exec (Encoding.fin 5) hex3'
        exact _root_.Complexity.StackMachine.run_length_le (compile eqRegsProg (Encoding.fin 5))
          teq ⟨(Encoding.fin 5).encode 0, mid2⟩ (false, r') hrun z.length hlen_mid2 0
      have hclr := exec_clear (0 : Fin 3) r'
      have hcmp := exec_seq _ _ hex2 (exec_ifProg_false eqRegsProg (push (0 : Fin 3) true) (clear (0 : Fin 3)) hex3' hclr)
      have hfull := exec_ifProg_true unpairProg cmpProg (clear (0 : Fin 3)) hex1' hcmp
      refine ⟨3 * u.length + 3 + (2 * u.length + 2 + (teq + ((r' 0).length + 2))), _,
        by omega, hfull, ?_⟩
      have hne : (u == v) = false := by simp [Ne.symm huv]
      simp [hz, hne]

theorem polyTime_wordEq {f g : Word → Word} (hf : TMPolyTime f) (hg : TMPolyTime g) :
    TMPolyTime (fun x => if f x == g x then [true] else []) := by
  have hcomp := _root_.Complexity.polyTime_comp polyTime_eqPair (polyTime_pair_fun hf hg)
  exact _root_.Complexity.polyTime_congr (fun x => by simp) hcomp

private def unaryLenProg : Program 2 (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum Bool (Fin 4))) :=
  seq (_root_.Complexity.StackWords.length (0 : Fin 3) 1 2)
    (seq (clear (0 : Fin 3)) (transfer (1 : Fin 3) 0))

private def unaryLenEnc :
    Encoding (Sum (Sum Bool (Sum (Fin 4) (Fin 6))) (Sum Bool (Fin 4))) :=
  Encoding.sum copyMapEncoding (Encoding.sum Encoding.bool (Encoding.fin 3))

theorem polyTime_unaryLen : TMPolyTime (fun x => unary x.length) := by
  refine polyTime_of_program unaryLenProg unaryLenEnc (fun n => 8 * n + 10)
    (((_root_.Complexity.PolynomialBound.constant 8).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 10)) ?_
  intro x
  let r0 : Registers 2 := initRegs 2 x
  let r1 := regSet r0 1 (List.replicate x.length true)
  let r2 := regSet r1 0 []
  let r3 := regSet (regSet r2 1 []) 0 (List.replicate x.length true)
  have h1 : Exec (_root_.Complexity.StackWords.length (0 : Fin 3) 1 2) (.inl false) r0
      (0 + 5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_length (0 : Fin 3) 1 2 (by decide) (by decide) (by decide) r0 (by simp [r0])
  have h2 : Exec (clear (0 : Fin 3)) false r1 (x.length + 2) (true, r2) := by
    simpa [r1, r0, r2] using exec_clear (0 : Fin 3) r1
  have hr2_1 : r2 1 = List.replicate x.length true := by simp [r2, r1]
  have hr2_0 : r2 0 = [] := by simp [r2]
  have h3 : Exec (transfer (1 : Fin 3) 0) 0 r2 (2 * x.length + 2) (true, r3) := by
    have := exec_transfer (1 : Fin 3) 0 (by decide) r2
    simpa [hr2_1, hr2_0, r3] using this
  refine ⟨0 + 5 * x.length + 6 + (x.length + 2 + (2 * x.length + 2)), r3, by omega,
    exec_seq _ _ h1 (exec_seq _ _ h2 h3), ?_⟩
  simp [r3, unary]

private theorem exec_boundedLoop_while {M_step : _root_.Complexity.Machine}
    {step : Word → Word} {c_s k_s : ℕ}
    (hstep_M : ∀ w : Word, ∃ fuel out, fuel ≤ _root_.Complexity.powerBound c_s k_s w.length ∧
      _root_.Complexity.runInput M_step fuel w = some (true, out) ∧ out.output = step w)
    {count_x B_x : ℕ} {init_x : Word}
    (hlen : ∀ i ≤ count_x, ((step^[i]) init_x).length ≤ B_x) :
    ∀ (m i : ℕ) (r : Registers 4),
      i + m = count_x →
      r 0 = (step^[i]) init_x →
      r 1 = [] → r 2 = [] → r 3 = List.replicate m true → r 4 = [] →
      ∃ t out, t ≤ m * (18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) + 1) + 2 ∧
        Exec (whileCounter (3 : Fin 5) (embed (by decide : 2 ≤ 4)
          (_root_.Complexity.TapeToStacks.normalized M_step))) (.inl false) r t (true, out) ∧
        out 0 = (step^[count_x]) init_x := by
  intro m
  induction m with
  | zero =>
    intro i r him hr0 hr1 hr2 hr3 hr4
    have hic : i = count_x := by omega
    subst hic
    refine ⟨2, r, by simp, exec_whileCounter_done (3 : Fin 5) _ r (by simpa using hr3), hr0⟩
  | succ m ih =>
    intro i r him hr0 hr1 hr2 hr3 hr4
    have hi_le : i ≤ count_x := by omega
    have hw_le : ((step^[i]) init_x).length ≤ B_x := hlen i hi_le
    obtain ⟨fuel, out_t, hfuel, hrun, hout⟩ := hstep_M ((step^[i]) init_x)
    let r' := regSet r (3 : Fin 5) (List.replicate m true)
    have hr'_0 : r' 0 = (step^[i]) init_x := by simp [r', hr0]
    have hr'_1 : r' 1 = [] := by simp [r', hr1]
    have hr'_2 : r' 2 = [] := by simp [r', hr2]
    obtain ⟨tb, htb, hbody⟩ := exec_embedded_normalized (k := 4) (by decide) M_step fuel
      ((step^[i]) init_x) out_t hrun r' hr'_0 hr'_1 hr'_2
    let mid := extend (by decide : 2 ≤ 4) r' (_root_.Complexity.TapeToStacks.regs out_t.output [] [])
    have hmid_0 : mid 0 = (step^[i + 1]) init_x := by
      rw [Function.iterate_succ_apply']
      simp [mid, hout]
    have hmid_1 : mid 1 = [] := by simp [mid]
    have hmid_2 : mid 2 = [] := by simp [mid]
    have hmid_3 : mid 3 = List.replicate m true := by simp [mid, r']
    have hmid_4 : mid 4 = [] := by simp [mid, r', hr4]
    obtain ⟨ts, out, hts, hrest, hout0⟩ := ih (i + 1) mid (by omega) hmid_0 hmid_1 hmid_2 hmid_3 hmid_4
    have hiter := exec_whileCounter_next (3 : Fin 5)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step))
      (by simpa [List.replicate_succ] using hr3) hbody hrest
    refine ⟨tb + ts + 1, out, ?_, hiter, hout0⟩
    have hpb_mono : _root_.Complexity.powerBound c_s k_s ((step^[i]) init_x).length ≤
        _root_.Complexity.powerBound c_s k_s B_x :=
      _root_.Complexity.powerBound_mono c_s k_s hw_le
    have htb' : tb ≤ 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) := by omega
    let C := 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) + 1
    calc tb + ts + 1
        ≤ 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) + (m * C + 2) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add htb' hts) 1
      _ = (m + 1) * C + 2 := by simp only [C]; ring

theorem polyTime_boundedLoop {init step : Word → Word} {count : Word → ℕ} {B : ℕ → ℕ}
    (hinit : TMPolyTime init) (hstep : TMPolyTime step)
    (hcount : TMPolyTime (fun x => unary (count x)))
    (hB : TMPolyBound B)
    (hlen : ∀ x i, i ≤ count x → ((step^[i]) (init x)).length ≤ B x.length) :
    TMPolyTime (fun x => (step^[count x]) (init x)) := by
  obtain ⟨Mi, ci, ki, hMi⟩ := hinit
  obtain ⟨Ms, cs, ks, hMs⟩ := hstep
  obtain ⟨Mc, cc, kc, hMc⟩ := hcount
  let hk : 2 ≤ 4 := by decide
  let ni := _root_.Complexity.TapeToStacks.normalized Mi
  let ns := _root_.Complexity.TapeToStacks.normalized Ms
  let nc := _root_.Complexity.TapeToStacks.normalized Mc
  let p := seq (copy (0 : Fin 5) 4 1)
    (seq (embed hk nc)
      (seq (transfer (0 : Fin 5) 3)
        (seq (copy (4 : Fin 5) 0 1)
          (seq (clear (4 : Fin 5))
            (seq (embed hk ni)
              (whileCounter (3 : Fin 5) (embed hk ns)))))))
  let e := Encoding.sum copyMapEncoding
    (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mc)
      (Encoding.sum (Encoding.fin 3)
        (Encoding.sum copyMapEncoding
          (Encoding.sum Encoding.bool
            (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mi)
              (Encoding.sum Encoding.bool (_root_.Complexity.TapeToStacks.normalEncoding Ms)))))))
  let cntBound : ℕ → ℕ := fun n => n + 2 * _root_.Complexity.powerBound cc kc n
  let iterCost : ℕ → ℕ := fun n => 18 * (B n + _root_.Complexity.powerBound cs ks (B n) + 2) + 1
  let bound : ℕ → ℕ := fun n =>
    5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound cc kc n + 2) +
    (2 * cntBound n + 2 +
    (cntBound n + 5 * n + 6 +
    (n + 2 +
    (18 * (n + _root_.Complexity.powerBound ci ki n + 2) +
    (cntBound n * iterCost n + 2))))))
  have hbound : TMPolyBound bound := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hpc := _root_.Complexity.PolynomialBound.power cc kc
    have hpi := _root_.Complexity.PolynomialBound.power ci ki
    have hps := _root_.Complexity.PolynomialBound.power cs ks
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have hcnt : TMPolyBound cntBound := hid.add ((hc 2).mul hpc)
    have hit : TMPolyBound iterCost :=
      ((hc 18).mul ((hB.add (hps.comp hB)).add (hc 2))).add (hc 1)
    have ht1 := ((hc 5).mul hid).add (hc 6)
    have ht2 := (hc 18).mul ((hid.add hpc).add (hc 2))
    have ht3 := ((hc 2).mul hcnt).add (hc 2)
    have ht4 := ((hcnt.add ((hc 5).mul hid)).add (hc 6))
    have ht5 := hid.add (hc 2)
    have ht6 := (hc 18).mul ((hid.add hpi).add (hc 2))
    have ht7 := (hcnt.mul hit).add (hc 2)
    exact ht1.add (ht2.add (ht3.add (ht4.add (ht5.add (ht6.add ht7)))))
  refine polyTime_of_program p e bound hbound ?_
  intro x
  obtain ⟨fc, outc, hfc, hrunc, houtc⟩ := hMc x
  obtain ⟨fi, outi, hfi, hruni, houti⟩ := hMi x
  have hc_len : count x ≤ cntBound x.length := by
    have hlen_c := _root_.Complexity.runInput_output_length_le Mc fc x (true, outc) hrunc
    dsimp at hlen_c
    have hce : outc.output.length = count x := by simp [houtc, unary]
    have hp := _root_.Complexity.powerBound cc kc x.length
    simp only [cntBound]
    omega
  let r0 : Registers 4 := initRegs 4 x
  let r1 := regSet r0 (4 : Fin 5) x
  have h1 : Exec (copy (0 : Fin 5) 4 1) (.inl false) r0 (5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_copy (0 : Fin 5) 4 1 (by decide) (by decide) (by decide) r0 (by simp [r0])
  obtain ⟨t2, ht2, h2⟩ := exec_embedded_normalized hk Mc fc x outc hrunc r1
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
  let r2 := extend hk r1 (_root_.Complexity.TapeToStacks.regs outc.output [] [])
  let r3 := regSet (regSet r2 (0 : Fin 5) []) 3 (List.replicate (count x) true)
  have hr2_0 : r2 0 = List.replicate (count x) true := by simp [r2, houtc, unary]
  have hr2_3 : r2 3 = [] := by simp [r2, r1, r0]
  have h3 : Exec (transfer (0 : Fin 5) 3) 0 r2 (2 * count x + 2) (true, r3) := by
    have := exec_transfer (0 : Fin 5) 3 (by decide) r2
    simpa [hr2_0, hr2_3, r3] using this
  have hr3_0 : r3 0 = [] := by simp [r3]
  have hr3_1 : r3 1 = [] := by simp [r3, r2]
  have hr3_2 : r3 2 = [] := by simp [r3, r2]
  have hr3_3 : r3 3 = List.replicate (count x) true := by simp [r3]
  have hr3_4 : r3 4 = x := by simp [r3, r2, r1]
  let r4 := regSet r3 (0 : Fin 5) x
  have h4 : Exec (copy (4 : Fin 5) 0 1) (.inl false) r3 (0 + 5 * x.length + 6) (true, r4) := by
    have := exec_copy (4 : Fin 5) 0 1 (by decide) (by decide) (by decide) r3 hr3_1
    simpa [hr3_0, hr3_4, r4] using this
  let r5 := regSet r4 (4 : Fin 5) []
  have h5 : Exec (clear (4 : Fin 5)) false r4 (x.length + 2) (true, r5) := by
    have := exec_clear (4 : Fin 5) r4
    simpa [r4, hr3_4, r5] using this
  obtain ⟨t6, ht6, h6⟩ := exec_embedded_normalized hk Mi fi x outi hruni r5
    (by simp [r5, r4]) (by simp [r5, r4, hr3_1]) (by simp [r5, r4, hr3_2])
  let r6 := extend hk r5 (_root_.Complexity.TapeToStacks.regs outi.output [] [])
  have hr6_0 : r6 0 = (step^[0]) (init x) := by simp [r6, houti]
  have hr6_1 : r6 1 = [] := by simp [r6]
  have hr6_2 : r6 2 = [] := by simp [r6]
  have hr6_3 : r6 3 = List.replicate (count x) true := by simp [r6, r5, r4, hr3_3]
  have hr6_4 : r6 4 = [] := by simp [r6, r5]
  obtain ⟨t7, out, ht7, h7, hout0⟩ := exec_boundedLoop_while hMs (hlen x) (count x) 0 r6
    (by omega) hr6_0 hr6_1 hr6_2 hr6_3 hr6_4
  have hfull := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3
    (exec_seq _ _ h4 (exec_seq _ _ h5 (exec_seq _ _ h6 h7)))))
  refine ⟨_, out, ?_, hfull, hout0⟩
  simp only [bound]
  have h2' : t2 ≤ 18 * (x.length + _root_.Complexity.powerBound cc kc x.length + 2) := by omega
  have h6' : t6 ≤ 18 * (x.length + _root_.Complexity.powerBound ci ki x.length + 2) := by omega
  have hmul : count x * iterCost x.length ≤ cntBound x.length * iterCost x.length :=
    Nat.mul_le_mul_right _ hc_len
  have ht7' : t7 ≤ cntBound x.length * iterCost x.length + 2 := by
    simpa [iterCost] using ht7.trans (Nat.add_le_add_right hmul 2)
  omega

/-- Constructive `PolyTimeKit` instance proved from compiled Boolean-stack machines. -/
theorem regDSL_kit : PolyTimeKit where
  id := _root_.Complexity.polyTime_id
  comp := _root_.Complexity.polyTime_comp
  const := polyTime_const
  cons := polyTime_cons
  tail := polyTime_tail
  headBool := polyTime_headBool
  isEmpty := polyTime_isEmpty
  reverse := polyTime_reverse
  append := polyTime_append
  pair_fun := polyTime_pair_fun
  fst := polyTime_fst
  snd := polyTime_snd
  isPair := polyTime_isPair
  ite := polyTime_ite
  wordEq := polyTime_wordEq
  unaryLen := polyTime_unaryLen
  boundedLoop := polyTime_boundedLoop

/-! ## 4. Exponential binary-counter loops with polynomial stack capacity -/

/-- Fixed-width little-endian binary decrement-or-zero test on register `D` using scratch `C`.
Halts `false` restoring `D` and clearing `C` when `D` is all `false`; halts `true` with `D`
decremented in place and `C = []` otherwise. -/
private def decOrZeroProg {k : ℕ} (D C : Fin (k + 1)) : Program k (Fin 9) where
  start := 0
  code := fun q =>
    if q = 0 then .pop D 1 2 3
    else if q = 1 then .pop C 6 5 5
    else if q = 2 then .push C false 0
    else if q = 3 then .push D false 4
    else if q = 4 then .pop C 7 8 8
    else if q = 5 then .push D false 1
    else if q = 6 then .halt false
    else if q = 7 then .halt true
    else .push D true 4

private theorem exec_decOrZero_restore {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (m : ℕ) (r : Registers k) (hC : r C = List.replicate m false) :
    Exec (decOrZeroProg D C) 1 r (2 * m + 2)
      (false, regSet (regSet r C []) D (List.replicate m false ++ r D)) := by
  induction m generalizing r with
  | zero =>
    have hset : regSet (regSet r C []) D ([] ++ r D) = r := by
      funext a
      by_cases hd : a = D
      · subst hd; simp
      · by_cases hc : a = C
        · subst hc; simp [set_other _ hd, hC]
        · simp [set_other _ hd, set_other _ hc]
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add, hset]
    apply Exec.next (q' := 6) (r' := regSet r C [])
    · simp [step, decOrZeroProg, hC, branch]
    · have hrc : regSet r C [] = r := by
        funext a; by_cases hc : a = C
        · subst hc; simp [hC]
        · simp [set_other _ hc]
      rw [hrc]
      exact .halt (by simp [step, decOrZeroProg])
  | succ m ih =>
    let r₁ := regSet r C (List.replicate m false)
    let r₂ := regSet r₁ D (false :: r₁ D)
    have h1 : step (decOrZeroProg D C) 1 r = .inr (5, r₁) := by
      simp [step, decOrZeroProg, hC, branch, List.replicate_succ, r₁]
    have h2 : step (decOrZeroProg D C) 5 r₁ = .inr (1, r₂) := by
      simp [step, decOrZeroProg, r₂]
    have hrec := ih r₂ (by simp [r₂, r₁, Ne.symm hDC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m false ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (m + 1) false ++ r D) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂, r₁, hDC, List.replicate_succ']
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    simpa [Nat.mul_add, Nat.add_assoc] using hh

private theorem exec_decOrZero_drain {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (m : ℕ) (r : Registers k) (hC : r C = List.replicate m false) :
    Exec (decOrZeroProg D C) 4 r (2 * m + 2)
      (true, regSet (regSet r C []) D (List.replicate m true ++ r D)) := by
  induction m generalizing r with
  | zero =>
    have hset : regSet (regSet r C []) D ([] ++ r D) = r := by
      funext a
      by_cases hd : a = D
      · subst hd; simp
      · by_cases hc : a = C
        · subst hc; simp [set_other _ hd, hC]
        · simp [set_other _ hd, set_other _ hc]
    simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add, hset]
    apply Exec.next (q' := 7) (r' := regSet r C [])
    · simp [step, decOrZeroProg, hC, branch]
    · have hrc : regSet r C [] = r := by
        funext a; by_cases hc : a = C
        · subst hc; simp [hC]
        · simp [set_other _ hc]
      rw [hrc]
      exact .halt (by simp [step, decOrZeroProg])
  | succ m ih =>
    let r₁ := regSet r C (List.replicate m false)
    let r₂ := regSet r₁ D (true :: r₁ D)
    have h1 : step (decOrZeroProg D C) 4 r = .inr (8, r₁) := by
      simp [step, decOrZeroProg, hC, branch, List.replicate_succ, r₁]
    have h2 : step (decOrZeroProg D C) 8 r₁ = .inr (4, r₂) := by
      simp [step, decOrZeroProg, r₂]
    have hrec := ih r₂ (by simp [r₂, r₁, Ne.symm hDC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m true ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (m + 1) true ++ r D) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂, r₁, hDC, List.replicate_succ']
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    simpa [Nat.mul_add, Nat.add_assoc] using hh

private theorem exec_decOrZero_zero_aux {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (n m : ℕ) (r : Registers k)
    (hD : r D = List.replicate n false) (hC : r C = List.replicate m false) :
    Exec (decOrZeroProg D C) 0 r (4 * n + 2 * m + 3)
      (false, regSet (regSet r C []) D (List.replicate (n + m) false)) := by
  induction n generalizing m r with
  | zero =>
    let r₁ := regSet r D []
    have h1 : step (decOrZeroProg D C) 0 r = .inr (1, r₁) := by
      simp [step, decOrZeroProg, hD, branch, r₁]
    have hrec := exec_decOrZero_restore D C hDC m r₁ (by simp [r₁, Ne.symm hDC, hC])
    have hout : regSet (regSet r₁ C []) D (List.replicate m false ++ r₁ D) =
        regSet (regSet r C []) D (List.replicate (0 + m) false) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₁, hDC]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 hrec
    simpa [Nat.add_assoc] using hh
  | succ n ih =>
    let r₁ := regSet r D (List.replicate n false)
    let r₂ := regSet r₁ C (false :: r₁ C)
    have h1 : step (decOrZeroProg D C) 0 r = .inr (2, r₁) := by
      simp [step, decOrZeroProg, hD, branch, List.replicate_succ, r₁]
    have h2 : step (decOrZeroProg D C) 2 r₁ = .inr (0, r₂) := by
      simp [step, decOrZeroProg, r₂]
    have hrec := ih (m + 1) r₂ (by simp [r₂, r₁, hDC]) (by simp [r₂, r₁, Ne.symm hDC, hC, List.replicate_succ])
    have hout : regSet (regSet r₂ C []) D (List.replicate (n + (m + 1)) false) =
        regSet (regSet r C []) D (List.replicate (n + 1 + m) false) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [hDC, show n + (m + 1) = n + 1 + m by omega]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 4 * n + 2 * (m + 1) + 3 + 1 + 1 = 4 * (n + 1) + 2 * m + 3 := by omega
    rw [hcost] at hh
    exact hh

private theorem exec_decOrZero_pos_aux {k : ℕ} (D C : Fin (k + 1)) (hDC : D ≠ C)
    (n m : ℕ) (tail : Word) (r : Registers k)
    (hD : r D = List.replicate n false ++ true :: tail) (hC : r C = List.replicate m false) :
    Exec (decOrZeroProg D C) 0 r (4 * n + 2 * m + 4)
      (true, regSet (regSet r C []) D (List.replicate (n + m) true ++ false :: tail)) := by
  induction n generalizing m r with
  | zero =>
    let r₁ := regSet r D tail
    let r₂ := regSet r₁ D (false :: tail)
    have h1 : step (decOrZeroProg D C) 0 r = .inr (3, r₁) := by
      simp [step, decOrZeroProg, hD, branch, r₁]
    have h2 : step (decOrZeroProg D C) 3 r₁ = .inr (4, r₂) := by
      simp [step, decOrZeroProg, r₂, r₁]
    have hrec := exec_decOrZero_drain D C hDC m r₂ (by simp [r₂, r₁, Ne.symm hDC, hC])
    have hout : regSet (regSet r₂ C []) D (List.replicate m true ++ r₂ D) =
        regSet (regSet r C []) D (List.replicate (0 + m) true ++ false :: tail) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [r₂]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 2 * m + 2 + 1 + 1 = 4 * 0 + 2 * m + 4 := by omega
    rw [hcost] at hh
    exact hh
  | succ n ih =>
    let r₁ := regSet r D (List.replicate n false ++ true :: tail)
    let r₂ := regSet r₁ C (false :: r₁ C)
    have h1 : step (decOrZeroProg D C) 0 r = .inr (2, r₁) := by
      simp [step, decOrZeroProg, hD, branch, List.replicate_succ, r₁]
    have h2 : step (decOrZeroProg D C) 2 r₁ = .inr (0, r₂) := by
      simp [step, decOrZeroProg, r₂]
    have hrec := ih (m + 1) r₂ (by simp [r₂, r₁, hDC])
      (by simp [r₂, r₁, Ne.symm hDC, hC, List.replicate_succ])
    have hout : regSet (regSet r₂ C []) D (List.replicate (n + (m + 1)) true ++ false :: tail) =
        regSet (regSet r C []) D (List.replicate (n + 1 + m) true ++ false :: tail) := by
      funext a
      by_cases hd : a = D
      · subst hd; simp [hDC, show n + (m + 1) = n + 1 + m by omega]
      · by_cases hc : a = C
        · subst hc; simp [hd]
        · simp [r₂, r₁, set_other _ hd, set_other _ hc]
    rw [hout] at hrec
    have hh := Exec.next h1 (Exec.next h2 hrec)
    have hcost : 4 * n + 2 * (m + 1) + 4 + 1 + 1 = 4 * (n + 1) + 2 * m + 4 := by omega
    rw [hcost] at hh
    exact hh

private theorem eq_replicate_false_of_bitsToNat_zero {w : Word} (h : bitsToNat w = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have hw : bitsToNat w = 0 := by omega
      rw [List.length_cons, List.replicate_succ, ← ih hw]
    | true =>
      simp [bitsToNat] at h

private theorem split_true_of_bitsToNat_pos {w : Word} (h : 0 < bitsToNat w) :
    ∃ n tail, w = List.replicate n false ++ true :: tail := by
  induction w with
  | nil => simp [bitsToNat] at h
  | cons b w ih =>
    cases b with
    | true => exact ⟨0, w, rfl⟩
    | false =>
      simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨n, tail, hw⟩ := ih (by omega)
      exact ⟨n + 1, tail, by rw [List.replicate_succ, List.cons_append, hw]⟩

private theorem bitsToNat_dec (n : ℕ) (tail : Word) :
    bitsToNat (List.replicate n true ++ false :: tail) + 1 =
      bitsToNat (List.replicate n false ++ true :: tail) := by
  induction n with
  | zero => simp [bitsToNat, Bool.false_eq_true]; omega
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, bitsToNat, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem bitsToNat_pow2 (e : ℕ) :
    bitsToNat (List.replicate e false ++ [true]) = 2 ^ e := by
  induction e with
  | zero => simp [bitsToNat]
  | succ e ih =>
    rw [List.replicate_succ, List.cons_append, bitsToNat]
    simp [ih, pow_succ']

/-- Initialize `reg 3` to `List.replicate e false ++ [true]` (representing `2 ^ e`)
from `reg 0 = List.replicate e true` and `reg 3 = []`. -/
private def initBinCounter : Program 4 (Sum Bool (Sum Bool Bool)) :=
  seq (push (3 : Fin 5) true) (whileCounter (0 : Fin 5) (push (3 : Fin 5) false))

private theorem exec_initBinCounter_while :
    ∀ (k : ℕ) (r : Registers 4) (xs : Word),
      r 0 = List.replicate k true → r 3 = xs →
      Exec (whileCounter (0 : Fin 5) (push (3 : Fin 5) false)) (.inl false) r
        (3 * k + 2) (true, regSet (regSet r 0 []) 3 (List.replicate k false ++ xs)) := by
  intro k
  induction k with
  | zero =>
    intro r xs h0 h3
    have hset : regSet (regSet r 0 []) 3 ([] ++ xs) = r := by
      have hr0 : r 0 = [] := by simpa using h0
      funext a
      by_cases ha3 : a = 3
      · subst ha3; simp [h3]
      · by_cases ha0 : a = 0
        · subst ha0; simp [hr0, ha3]
        · simp [set_other _ ha0, set_other _ ha3]
    simp only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, hset]
    exact exec_whileCounter_done (0 : Fin 5) (push (3 : Fin 5) false) r (by simpa using h0)
  | succ k ih =>
    intro r xs h0 h3
    let r₁ := regSet r (0 : Fin 5) (List.replicate k true)
    let r₂ := regSet r₁ (3 : Fin 5) (false :: r₁ 3)
    have hbody : Exec (push (3 : Fin 5) false) false r₁ 2 (true, r₂) := exec_push (3 : Fin 5) false r₁
    have hr2_0 : r₂ 0 = List.replicate k true := by simp [r₂, r₁]
    have hr2_3 : r₂ 3 = false :: xs := by simp [r₂, r₁, h3]
    have hrest := ih r₂ (false :: xs) hr2_0 hr2_3
    have hout : regSet (regSet r₂ 0 []) 3 (List.replicate k false ++ (false :: xs)) =
        regSet (regSet r 0 []) 3 (List.replicate (k + 1) false ++ xs) := by
      funext a
      by_cases ha3 : a = 3
      · subst ha3; simp [List.replicate_succ']
      · by_cases ha0 : a = 0
        · subst ha0; simp [ha3]
        · simp [r₂, r₁, set_other _ ha0, set_other _ ha3]
    rw [hout] at hrest
    have hnxt := exec_whileCounter_next (0 : Fin 5) (push (3 : Fin 5) false)
      (by simpa [List.replicate_succ] using h0) hbody hrest
    have hcost : 2 + (3 * k + 2) + 1 = 3 * (k + 1) + 2 := by omega
    rw [hcost] at hnxt
    exact hnxt

private theorem exec_initBinCounter (e : ℕ) (r : Registers 4)
    (h0 : r 0 = List.replicate e true) (h3 : r 3 = []) :
    Exec initBinCounter initBinCounter.start r (3 * e + 4)
      (true, regSet (regSet r 0 []) 3 (List.replicate e false ++ [true])) := by
  let r₁ := regSet r (3 : Fin 5) [true]
  have hp : Exec (push (3 : Fin 5) true) false r 2 (true, r₁) := by
    simpa [h3, r₁] using exec_push (3 : Fin 5) true r
  have hw := exec_initBinCounter_while e r₁ [true] (by simp [r₁, h0]) (by simp [r₁])
  have hout : regSet (regSet r₁ 0 []) 3 (List.replicate e false ++ [true]) =
      regSet (regSet r 0 []) 3 (List.replicate e false ++ [true]) := by
    funext a
    by_cases ha3 : a = 3
    · subst ha3; simp
    · by_cases ha0 : a = 0
      · subst ha0; simp [ha3]
      · simp [r₁, set_other _ ha0, set_other _ ha3]
  rw [hout] at hw
  have hseq := exec_seq _ _ hp hw
  have hcost : 2 + (3 * e + 2) = 3 * e + 4 := by omega
  rw [hcost] at hseq
  exact hseq

private theorem exec_binLoop_body {M_step : _root_.Complexity.Machine}
    {step : Word → Word} {c_s k_s : ℕ}
    (hstep_M : ∀ w : Word, ∃ fuel out, fuel ≤ _root_.Complexity.powerBound c_s k_s w.length ∧
      _root_.Complexity.runInput M_step fuel w = some (true, out) ∧ out.output = step w)
    {init_x : Word} {e_x B_x : ℕ}
    (hlen : ∀ i ≤ 2 ^ e_x, ((step^[i]) init_x).length ≤ B_x) :
    ∀ (m i : ℕ) (r : Registers 4),
      i + m = 2 ^ e_x →
      r 0 = (step^[i]) init_x →
      r 1 = [] → r 2 = [] →
      (r 3).length = e_x + 1 → bitsToNat (r 3) = m →
      r 4 = [] →
      ∃ t out,
        t ≤ (m + 1) * (4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2)) ∧
        Exec (loop (seq (decOrZeroProg (3 : Fin 5) 4)
          (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step))))
          (.inl 0) r t (true, out) ∧
        out 0 = (step^[2 ^ e_x]) init_x ∧
        ProgramTraceBounded (loop (seq (decOrZeroProg (3 : Fin 5) 4)
          (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step))))
          t (.inl 0) r
          (max B_x (e_x + 1) + (4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2))) := by
  intro m
  induction m with
  | zero =>
    intro i r him hr0 hr1 hr2 hr3_len hr3_val hr4
    have hic : i = 2 ^ e_x := by omega
    subst hic
    have hrep := eq_replicate_false_of_bitsToNat_zero hr3_val
    rw [hr3_len] at hrep
    have hdec := exec_decOrZero_zero_aux (3 : Fin 5) 4 (by decide) (e_x + 1) 0 r
      hrep (by simpa using hr4)
    have hseq := exec_seq_failure (decOrZeroProg (3 : Fin 5) 4)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step)) hdec
    have hloop := exec_loop_exit _ hseq
    have hB_r : ∀ j : Fin 5, (r j).length ≤ max B_x (e_x + 1) := by
      intro j
      fin_cases j <;> dsimp
      · exact Nat.le_trans (by simpa [hr0] using hlen (2 ^ e_x) le_rfl) (le_max_left _ _)
      · simp [hr1]
      · simp [hr2]
      · rw [hr3_len]; exact le_max_right _ _
      · simp [hr4]
    have htr_dec := programTraceBounded_of_exec hdec hB_r
    have htr_seq := programTraceBounded_seq_failure (decOrZeroProg (3 : Fin 5) 4)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step)) hdec htr_dec
    have htr_loop := programTraceBounded_loop_exit _ hseq htr_seq
    have htr_cap := htr_loop.mono (by omega :
      max B_x (e_x + 1) + (4 * (e_x + 1) + 2 * 0 + 3) ≤
        max B_x (e_x + 1) + (4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2)))
    refine ⟨4 * (e_x + 1) + 2 * 0 + 3, _, by omega, hloop, ?_, htr_cap⟩
    simp [hr0]
  | succ m ih =>
    intro i r him hr0 hr1 hr2 hr3_len hr3_val hr4
    have hi_le : i ≤ 2 ^ e_x := by omega
    have hw_le : ((step^[i]) init_x).length ≤ B_x := hlen i hi_le
    obtain ⟨n, tail, hsplit⟩ := split_true_of_bitsToNat_pos (by omega : 0 < bitsToNat (r 3))
    have hn_le : n + 1 ≤ e_x + 1 := by
      have := congrArg List.length hsplit
      simp [hr3_len] at this
      omega
    have hdec := exec_decOrZero_pos_aux (3 : Fin 5) 4 (by decide) n 0 tail r
      hsplit (by simpa using hr4)
    let r_dec := regSet (regSet r (4 : Fin 5) []) 3 (List.replicate (n + 0) true ++ false :: tail)
    have hrdec_0 : r_dec 0 = (step^[i]) init_x := by simp [r_dec, hr0]
    have hrdec_1 : r_dec 1 = [] := by simp [r_dec, hr1]
    have hrdec_2 : r_dec 2 = [] := by simp [r_dec, hr2]
    have hrdec_3_len : (r_dec 3).length = e_x + 1 := by
      have := congrArg List.length hsplit
      simp [r_dec, hr3_len] at this ⊢
      omega
    have hrdec_3_val : bitsToNat (r_dec 3) = m := by
      have hbd := bitsToNat_dec n tail
      rw [← hsplit, hr3_val] at hbd
      have hbd' : bitsToNat (List.replicate (n + 0) true ++ false :: tail) + 1 = m + 1 := by
        simpa using hbd
      have heq : r_dec 3 = List.replicate (n + 0) true ++ false :: tail := by simp [r_dec]
      rw [heq]
      omega
    have hrdec_4 : r_dec 4 = [] := by simp [r_dec]
    obtain ⟨fuel, out_t, hfuel, hrun, hout⟩ := hstep_M ((step^[i]) init_x)
    obtain ⟨tb, htb, hbody⟩ := exec_embedded_normalized (k := 4) (by decide) M_step fuel
      ((step^[i]) init_x) out_t hrun r_dec hrdec_0 hrdec_1 hrdec_2
    let mid := extend (by decide : 2 ≤ 4) r_dec (_root_.Complexity.TapeToStacks.regs out_t.output [] [])
    have hmid_0 : mid 0 = (step^[i + 1]) init_x := by
      rw [Function.iterate_succ_apply']
      simp [mid, hout]
    have hmid_1 : mid 1 = [] := by simp [mid]
    have hmid_2 : mid 2 = [] := by simp [mid]
    have hmid_3_len : (mid 3).length = e_x + 1 := by simp [mid, hrdec_3_len]
    have hmid_3_val : bitsToNat (mid 3) = m := by simp [mid, hrdec_3_val]
    have hmid_4 : mid 4 = [] := by simp [mid, hrdec_4]
    obtain ⟨ts, out, hts, hrest, hout0, htr_rest⟩ :=
      ih (i + 1) mid (by omega) hmid_0 hmid_1 hmid_2 hmid_3_len hmid_3_val hmid_4
    have hseq := exec_seq (decOrZeroProg (3 : Fin 5) 4)
      (embed (by decide : 2 ≤ 4) (_root_.Complexity.TapeToStacks.normalized M_step)) hdec hbody
    have hloop := exec_loop_next _ hseq hrest
    have hB_r : ∀ j : Fin 5, (r j).length ≤ max B_x (e_x + 1) := by
      intro j
      fin_cases j <;> dsimp
      · exact Nat.le_trans (by simpa [hr0] using hw_le) (le_max_left _ _)
      · simp [hr1]
      · simp [hr2]
      · rw [hr3_len]; exact le_max_right _ _
      · simp [hr4]
    have hB_dec : ∀ j : Fin 5, (r_dec j).length ≤ max B_x (e_x + 1) := by
      intro j
      fin_cases j <;> dsimp
      · exact Nat.le_trans (by simpa [hrdec_0] using hw_le) (le_max_left _ _)
      · simp [hrdec_1]
      · simp [hrdec_2]
      · rw [hrdec_3_len]; exact le_max_right _ _
      · simp [hrdec_4]
    let iterCap := max B_x (e_x + 1) +
      (4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2))
    have hpb_mono : _root_.Complexity.powerBound c_s k_s ((step^[i]) init_x).length ≤
        _root_.Complexity.powerBound c_s k_s B_x :=
      _root_.Complexity.powerBound_mono c_s k_s hw_le
    have htb' : tb ≤ 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2) := by omega
    have htr_dec := (programTraceBounded_of_exec hdec hB_r).mono (by omega : max B_x (e_x + 1) + (4 * n + 2 * 0 + 4) ≤ iterCap)
    have htr_body := (programTraceBounded_of_exec hbody hB_dec).mono (by omega : max B_x (e_x + 1) + tb ≤ iterCap)
    have htr_seq := programTraceBounded_seq (decOrZeroProg (3 : Fin 5) 4) _ hdec htr_dec htr_body
    have htr_loop := programTraceBounded_loop_next _ hseq htr_seq htr_rest
    refine ⟨4 * n + 2 * 0 + 4 + tb + ts, out, ?_, hloop, hout0, htr_loop⟩
    let C := 4 * (e_x + 1) + 4 + 18 * (B_x + _root_.Complexity.powerBound c_s k_s B_x + 2)
    have hstep_cost : 4 * n + 2 * 0 + 4 + tb ≤ C := by omega
    calc 4 * n + 2 * 0 + 4 + tb + ts
        ≤ C + (m + 1) * C := Nat.add_le_add hstep_cost hts
      _ = (m + 1 + 1) * C := by ring

/-- Shared core construction for `binaryCounter_stackLoop` and `pspace_stack_of_binaryLoop`. -/
private theorem binaryCounter_core
    {init step : Word → Word} {expBits : Word → ℕ} {S_bound : ℕ → ℕ}
    (hinit : TMPolyTime init)
    (hstep : TMPolyTime step)
    (hexp : TMPolyTime (fun x => unary (expBits x)))
    (hS : TMPolyBound S_bound)
    (hlen : ∀ x i, i ≤ 2 ^ expBits x → ((step^[i]) (init x)).length ≤ S_bound x.length) :
    ∃ (L : Type) (p : Program 4 L) (_e : Encoding L) (e_time p_cap : Polynomial ℕ),
      ∀ x : Word, ∃ t out,
        t ≤ 2 ^ (e_time.eval x.length) ∧
        Exec p p.start (initRegs 4 x) t (true, out) ∧
        out 0 = (step^[2 ^ expBits x]) (init x) ∧
        ProgramTraceBounded p t p.start (initRegs 4 x) (p_cap.eval x.length) := by
  obtain ⟨Mi, ci, ki, hMi⟩ := hinit
  obtain ⟨Ms, cs, ks, hMs⟩ := hstep
  obtain ⟨Me, ce, ke, hMe⟩ := hexp
  let hk : 2 ≤ 4 := by decide
  let ni := _root_.Complexity.TapeToStacks.normalized Mi
  let ns := _root_.Complexity.TapeToStacks.normalized Ms
  let ne := _root_.Complexity.TapeToStacks.normalized Me
  let loopBody := seq (decOrZeroProg (3 : Fin 5) 4) (embed hk ns)
  let p := seq (copy (0 : Fin 5) 4 1)
    (seq (embed hk ne)
      (seq initBinCounter
        (seq (copy (4 : Fin 5) 0 1)
          (seq (clear (4 : Fin 5))
            (seq (embed hk ni)
              (loop loopBody))))))
  let enc := Encoding.sum copyMapEncoding
    (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Me)
      (Encoding.sum (Encoding.sum Encoding.bool (Encoding.sum Encoding.bool Encoding.bool))
        (Encoding.sum copyMapEncoding
          (Encoding.sum Encoding.bool
            (Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding Mi)
              (Encoding.sum (Encoding.fin 8) (_root_.Complexity.TapeToStacks.normalEncoding Ms)))))))
  let expBound : ℕ → ℕ := fun n => n + 2 * _root_.Complexity.powerBound ce ke n
  let initCost : ℕ → ℕ := fun n =>
    5 * n + 6 +
    (18 * (n + _root_.Complexity.powerBound ce ke n + 2) +
    (3 * expBound n + 4 +
    (expBound n + 5 * n + 6 +
    (n + 2 +
    18 * (n + _root_.Complexity.powerBound ci ki n + 2)))))
  let stepCost : ℕ → ℕ := fun n =>
    4 * (expBound n + 1) + 4 +
    18 * (S_bound n + _root_.Complexity.powerBound cs ks (S_bound n) + 2)
  let capBound : ℕ → ℕ := fun n =>
    max (n + initCost n) (max (S_bound n) (expBound n + 1) + stepCost n)
  have hexp_poly : TMPolyBound expBound :=
    _root_.Complexity.PolynomialBound.identity.add
      ((_root_.Complexity.PolynomialBound.constant 2).mul
        (_root_.Complexity.PolynomialBound.power ce ke))
  have hinitCost_poly : TMPolyBound initCost := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hpe := _root_.Complexity.PolynomialBound.power ce ke
    have hpi := _root_.Complexity.PolynomialBound.power ci ki
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have ht1 := ((hc 5).mul hid).add (hc 6)
    have ht2 := (hc 18).mul ((hid.add hpe).add (hc 2))
    have ht3 := ((hc 3).mul hexp_poly).add (hc 4)
    have ht4 := ((hexp_poly.add ((hc 5).mul hid)).add (hc 6))
    have ht5 := hid.add (hc 2)
    have ht6 := (hc 18).mul ((hid.add hpi).add (hc 2))
    exact ht1.add (ht2.add (ht3.add (ht4.add (ht5.add ht6))))
  have hstepCost_poly : TMPolyBound stepCost := by
    have hps := _root_.Complexity.PolynomialBound.power cs ks
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    have ht1 := ((hc 4).mul (hexp_poly.add (hc 1))).add (hc 4)
    have ht2 := (hc 18).mul ((hS.add (hps.comp hS)).add (hc 2))
    exact ht1.add ht2
  have hcap_poly : TMPolyBound capBound := by
    have hid := _root_.Complexity.PolynomialBound.identity
    have hc (k : ℕ) := _root_.Complexity.PolynomialBound.constant k
    exact ((hid.add hinitCost_poly).add ((hS.add (hexp_poly.add (hc 1))).add hstepCost_poly)).weaken
      (fun n => by simp only [capBound]; omega)
  have htimePoly_poly : TMPolyBound (fun n => initCost n + stepCost n) :=
    hinitCost_poly.add hstepCost_poly
  obtain ⟨p_exp, hp_exp⟩ := exists_polynomial_of_bound hexp_poly
  obtain ⟨p_cap, hp_cap⟩ := exists_polynomial_of_bound hcap_poly
  obtain ⟨p_poly, hp_poly⟩ := exists_polynomial_of_bound htimePoly_poly
  let e_time : Polynomial ℕ := p_exp + p_poly + Polynomial.C 2
  refine ⟨_, p, enc, e_time, p_cap, ?_⟩
  intro x
  obtain ⟨fe, oute, hfe, hrune, houte⟩ := hMe x
  obtain ⟨fi, outi, hfi, hruni, houti⟩ := hMi x
  have he_le : expBits x ≤ expBound x.length := by
    have hlen_e := _root_.Complexity.runInput_output_length_le Me fe x (true, oute) hrune
    dsimp at hlen_e
    have hee : oute.output.length = expBits x := by simp [houte, unary]
    have hp := _root_.Complexity.powerBound ce ke x.length
    simp only [expBound]
    omega
  let r0 : Registers 4 := initRegs 4 x
  let r1 := regSet r0 (4 : Fin 5) x
  have h1 : Exec (copy (0 : Fin 5) 4 1) (.inl false) r0 (5 * x.length + 6) (true, r1) := by
    simpa [r0, r1] using exec_copy (0 : Fin 5) 4 1 (by decide) (by decide) (by decide) r0 (by simp [r0])
  obtain ⟨t2, ht2, h2⟩ := exec_embedded_normalized hk Me fe x oute hrune r1
    (by simp [r1, r0]) (by simp [r1, r0]) (by simp [r1, r0])
  let r2 := extend hk r1 (_root_.Complexity.TapeToStacks.regs oute.output [] [])
  have hr2_0 : r2 0 = List.replicate (expBits x) true := by simp [r2, houte, unary]
  have hr2_3 : r2 3 = [] := by simp [r2, r1, r0]
  have h3 := exec_initBinCounter (expBits x) r2 hr2_0 hr2_3
  let r3 := regSet (regSet r2 0 []) 3 (List.replicate (expBits x) false ++ [true])
  have hr3_0 : r3 0 = [] := by simp [r3]
  have hr3_1 : r3 1 = [] := by simp [r3, r2]
  have hr3_2 : r3 2 = [] := by simp [r3, r2]
  have hr3_3 : r3 3 = List.replicate (expBits x) false ++ [true] := by simp [r3]
  have hr3_4 : r3 4 = x := by simp [r3, r2, r1]
  let r4 := regSet r3 (0 : Fin 5) x
  have h4 : Exec (copy (4 : Fin 5) 0 1) (.inl false) r3 (0 + 5 * x.length + 6) (true, r4) := by
    have := exec_copy (4 : Fin 5) 0 1 (by decide) (by decide) (by decide) r3 hr3_1
    simpa [hr3_0, hr3_4, r4] using this
  let r5 := regSet r4 (4 : Fin 5) []
  have h5 : Exec (clear (4 : Fin 5)) false r4 (x.length + 2) (true, r5) := by
    have := exec_clear (4 : Fin 5) r4
    simpa [r4, hr3_4, r5] using this
  obtain ⟨t6, ht6, h6⟩ := exec_embedded_normalized hk Mi fi x outi hruni r5
    (by simp [r5, r4]) (by simp [r5, r4, hr3_1]) (by simp [r5, r4, hr3_2])
  let r6 := extend hk r5 (_root_.Complexity.TapeToStacks.regs outi.output [] [])
  have hr6_0 : r6 0 = (step^[0]) (init x) := by simp [r6, houti]
  have hr6_1 : r6 1 = [] := by simp [r6]
  have hr6_2 : r6 2 = [] := by simp [r6]
  have hr6_3_len : (r6 3).length = expBits x + 1 := by simp [r6, r5, r4, hr3_3]
  have hr6_3_val : bitsToNat (r6 3) = 2 ^ expBits x := by
    have hv := bitsToNat_pow2 (expBits x)
    simpa [r6, r5, r4, hr3_3] using hv
  have hr6_4 : r6 4 = [] := by simp [r6, r5]
  obtain ⟨t7, out, ht7, h7, hout0, htr7⟩ := exec_binLoop_body hMs (hlen x) (2 ^ expBits x) 0 r6
    (by omega) hr6_0 hr6_1 hr6_2 hr6_3_len hr6_3_val hr6_4
  let t_init := 5 * x.length + 6 + (t2 + (3 * expBits x + 4 + (0 + 5 * x.length + 6 + (x.length + 2 + t6))))
  have h_full := exec_seq _ _ h1 (exec_seq _ _ h2 (exec_seq _ _ h3
    (exec_seq _ _ h4 (exec_seq _ _ h5 (exec_seq _ _ h6 h7)))))
  have h2' : t2 ≤ 18 * (x.length + _root_.Complexity.powerBound ce ke x.length + 2) := by omega
  have h6' : t6 ≤ 18 * (x.length + _root_.Complexity.powerBound ci ki x.length + 2) := by omega
  have ht_init_le : t_init ≤ initCost x.length := by
    simp only [t_init, initCost]
    omega
  have hB0 : ∀ j : Fin 5, (r0 j).length ≤ x.length := initRegs_length_le 4 x
  have hB1 : ∀ j : Fin 5, (r1 j).length ≤ x.length := by
    intro j; fin_cases j <;> dsimp <;> simp [r1, r0]
  have hB2 : ∀ j : Fin 5, (r2 j).length ≤ max x.length (expBits x) := by
    intro j; fin_cases j <;> dsimp
    · simp [r2, houte, unary]
    · simp [r2]
    · simp [r2]
    · simp [r2, r1, r0]
    · simp [r2, r1]
  have hB3 : ∀ j : Fin 5, (r3 j).length ≤ max x.length (expBits x + 1) := by
    intro j; fin_cases j <;> dsimp
    · simp [r3]
    · simp [r3, r2]
    · simp [r3, r2]
    · simp [r3]
    · simp [r3, r2, r1]
  have hB4 : ∀ j : Fin 5, (r4 j).length ≤ max x.length (expBits x + 1) := by
    intro j; fin_cases j <;> dsimp
    · simp [r4]
    · simp [r4, hr3_1]
    · simp [r4, hr3_2]
    · simp [r4, hr3_3]
    · simp [r4, hr3_4]
  have hB5 : ∀ j : Fin 5, (r5 j).length ≤ max x.length (expBits x + 1) := by
    intro j; fin_cases j <;> dsimp
    · simp [r5, r4]
    · simp [r5, r4, hr3_1]
    · simp [r5, r4, hr3_2]
    · simp [r5, r4, hr3_3]
    · simp [r5]
  let cap_x := p_cap.eval x.length
  have hcap_x : capBound x.length ≤ cap_x := hp_cap x.length
  have htr1 := (programTraceBounded_of_exec h1 hB0).mono (by
    have : x.length + (5 * x.length + 6) ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr2 := (programTraceBounded_of_exec h2 hB1).mono (by
    have : x.length + t2 ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr3 := (programTraceBounded_of_exec h3 hB2).mono (by
    have : max x.length (expBits x) + (3 * expBits x + 4) ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr4 := (programTraceBounded_of_exec h4 hB3).mono (by
    have : max x.length (expBits x + 1) + (0 + 5 * x.length + 6) ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr5 := (programTraceBounded_of_exec h5 hB4).mono (by
    have : max x.length (expBits x + 1) + (x.length + 2) ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr6 := (programTraceBounded_of_exec h6 hB5).mono (by
    have : max x.length (expBits x + 1) + t6 ≤ capBound x.length := by
      simp only [capBound, initCost]; omega
    exact this.trans hcap_x)
  have htr7' := htr7.mono (by
    have : max (S_bound x.length) (expBits x + 1) +
        (4 * (expBits x + 1) + 4 + 18 * (S_bound x.length + _root_.Complexity.powerBound cs ks (S_bound x.length) + 2)) ≤
        capBound x.length := by
      simp only [capBound, stepCost]
      have h1_le : expBits x + 1 ≤ expBound x.length + 1 := by omega
      have h2_le : 4 * (expBits x + 1) ≤ 4 * (expBound x.length + 1) := by omega
      omega
    exact this.trans hcap_x)
  have htr_all : ProgramTraceBounded p (t_init + t7) p.start r0 cap_x := by
    have h67 := programTraceBounded_seq (embed hk ni) (loop loopBody) h6 htr6 htr7'
    have h57 := programTraceBounded_seq (clear (4 : Fin 5)) _ h5 htr5 h67
    have h47 := programTraceBounded_seq (copy (4 : Fin 5) 0 1) _ h4 htr4 h57
    have h37 := programTraceBounded_seq initBinCounter _ h3 htr3 h47
    have h27 := programTraceBounded_seq (embed hk ne) _ h2 htr2 h37
    have h17 := programTraceBounded_seq (copy (0 : Fin 5) 4 1) _ h1 htr1 h27
    change ProgramTraceBounded p _ p.start r0 cap_x at h17
    rwa [show 5 * x.length + 6 + (t2 + (3 * expBits x + 4 + (0 + 5 * x.length + 6 + (x.length + 2 + (t6 + t7))))) =
      t_init + t7 by simp only [t_init]; omega] at h17
  have ht_exp_bound : t_init + t7 ≤ 2 ^ (e_time.eval x.length) := by
    have hstep_le : 4 * (expBits x + 1) + 4 +
        18 * (S_bound x.length + _root_.Complexity.powerBound cs ks (S_bound x.length) + 2) ≤
        stepCost x.length := by
      simp only [stepCost]; omega
    have ht7_le : t7 ≤ (2 ^ expBits x + 1) * stepCost x.length :=
      ht7.trans (Nat.mul_le_mul_left _ hstep_le)
    have hpow_exp : 2 ^ expBits x ≤ 2 ^ (p_exp.eval x.length) :=
      Nat.pow_le_pow_right (by decide) (he_le.trans (hp_exp x.length))
    have hsum_poly : initCost x.length + stepCost x.length ≤ p_poly.eval x.length :=
      hp_poly x.length
    have hpow_poly : initCost x.length + stepCost x.length ≤ 2 ^ (p_poly.eval x.length) :=
      hsum_poly.trans (le_two_pow_self _)
    have hstep_pow : stepCost x.length ≤ 2 ^ (p_poly.eval x.length) := by omega
    have hinit_pow : initCost x.length ≤ 2 ^ (p_poly.eval x.length) := by omega
    calc t_init + t7
        ≤ initCost x.length + (2 ^ expBits x + 1) * stepCost x.length := by omega
      _ = initCost x.length + stepCost x.length + 2 ^ expBits x * stepCost x.length := by ring
      _ ≤ 2 ^ (p_poly.eval x.length) + 2 ^ (p_exp.eval x.length) * 2 ^ (p_poly.eval x.length) := by
          gcongr
      _ ≤ 2 ^ (p_exp.eval x.length + p_poly.eval x.length) +
            2 ^ (p_exp.eval x.length + p_poly.eval x.length) := by
          rw [pow_add]
          have h1 : 2 ^ p_poly.eval x.length ≤ 2 ^ p_exp.eval x.length * 2 ^ p_poly.eval x.length :=
            Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
          omega
      _ = 2 ^ (p_exp.eval x.length + p_poly.eval x.length + 1) := by
          rw [pow_succ]; omega
      _ ≤ 2 ^ (e_time.eval x.length) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          simp only [e_time, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_ofNat]
          omega
  have h_full' : Exec p p.start (initRegs 4 x) (t_init + t7) (true, out) := by
    change Exec p p.start (initRegs 4 x) _ (true, out) at h_full
    rwa [show 5 * x.length + 6 + (t2 + (3 * expBits x + 4 + (0 + 5 * x.length + 6 + (x.length + 2 + (t6 + t7))))) =
      t_init + t7 by simp only [t_init]; omega] at h_full
  exact ⟨t_init + t7, out, ht_exp_bound, h_full', hout0, htr_all⟩

/-- Binary-counter exponential loop compiled to a `StackMachine.Machine` with
exponential total runtime and a per-step polynomial register-width bound. -/
theorem binaryCounter_stackLoop
    {init step : Word → Word} {expBits : Word → ℕ} {S_bound : ℕ → ℕ}
    (hinit : TMPolyTime init)
    (hstep : TMPolyTime step)
    (hexp : TMPolyTime (fun x => unary (expBits x)))
    (hS : TMPolyBound S_bound)
    (hlen : ∀ x i, i ≤ 2 ^ expBits x → ((step^[i]) (init x)).length ≤ S_bound x.length) :
    ∃ (S_mach : _root_.Complexity.StackMachine.Machine) (e_time p_cap : Polynomial ℕ),
      ∀ x : Word, ∃ t regs,
        t ≤ 2 ^ (e_time.eval x.length) ∧
        _root_.Complexity.StackMachine.runInput S_mach t x = some (true, regs) ∧
        regs 0 = (step^[2 ^ expBits x]) (init x) ∧
        StackTraceBounded S_mach t (_root_.Complexity.StackMachine.initial S_mach x) (p_cap.eval x.length) := by
  obtain ⟨L, p, enc, e_time, p_cap, hcore⟩ := binaryCounter_core hinit hstep hexp hS hlen
  refine ⟨compile p enc, e_time, p_cap, fun x => ?_⟩
  obtain ⟨t, out, ht, hex, hout, htr⟩ := hcore x
  have hrun : _root_.Complexity.StackMachine.runInput (compile p enc) t x = some (true, out) :=
    compile_exec enc hex
  have hstack : StackTraceBounded (compile p enc) t
      (_root_.Complexity.StackMachine.initial (compile p enc) x) (p_cap.eval x.length) :=
    (stackTraceBounded_compile_iff p enc t p.start (initRegs 4 x) (p_cap.eval x.length)).mpr htr
  exact ⟨t, out, ht, hrun, hout, hstack⟩

/-- Decision corollary on `StackMachine`: binary-counter loop deciding
`!((step^[2 ^ expBits x] (init x)).isEmpty)` with exponential time and polynomial
per-step register width. -/
theorem pspace_stack_of_binaryLoop
    {init step : Word → Word} {expBits : Word → ℕ} {S_bound : ℕ → ℕ}
    (hinit : TMPolyTime init)
    (hstep : TMPolyTime step)
    (hexp : TMPolyTime (fun x => unary (expBits x)))
    (hS : TMPolyBound S_bound)
    (hlen : ∀ x i, i ≤ 2 ^ expBits x → ((step^[i]) (init x)).length ≤ S_bound x.length) :
    ∃ (S_dec : _root_.Complexity.StackMachine.Machine) (e_time p_cap : Polynomial ℕ),
      ∀ x : Word, ∃ t regs,
        t ≤ 2 ^ (e_time.eval x.length) ∧
        _root_.Complexity.StackMachine.runInput S_dec t x =
          some (!((step^[2 ^ expBits x]) (init x)).isEmpty, regs) ∧
        StackTraceBounded S_dec t (_root_.Complexity.StackMachine.initial S_dec x) (p_cap.eval x.length) := by
  obtain ⟨L, p, enc, e_time, p_cap, hcore⟩ := binaryCounter_core hinit hstep hexp hS hlen
  let pDec := seq p (testEmpty (0 : Fin 5) false true)
  let encDec := Encoding.sum enc (Encoding.fin 2)
  refine ⟨compile pDec encDec, e_time + Polynomial.C 2, p_cap + Polynomial.C 2, fun x => ?_⟩
  obtain ⟨t, out, ht, hex, hout, htr⟩ := hcore x
  have hBout : ∀ j : Fin 5, (out j).length ≤ p_cap.eval x.length :=
    programTraceBounded_final_le hex htr
  have htest := exec_testEmpty (0 : Fin 5) false true out
  have hfull := exec_seq p (testEmpty (0 : Fin 5) false true) hex htest
  have htr_test := programTraceBounded_of_exec htest hBout
  have hcap_le1 : p_cap.eval x.length ≤ (p_cap + Polynomial.C 2).eval x.length := by
    simp [Polynomial.eval_add, Polynomial.eval_C]
  have hcap_le2 : p_cap.eval x.length + 2 ≤ (p_cap + Polynomial.C 2).eval x.length := by
    simp [Polynomial.eval_add, Polynomial.eval_C]
  have htr_dec := programTraceBounded_seq p (testEmpty (0 : Fin 5) false true)
    hex (htr.mono hcap_le1) (htr_test.mono hcap_le2)
  have hrun : _root_.Complexity.StackMachine.runInput (compile pDec encDec) (t + 2) x =
      some (!((step^[2 ^ expBits x]) (init x)).isEmpty, out) := by
    have hb : (if (out 0).isEmpty then false else true) =
        !((step^[2 ^ expBits x]) (init x)).isEmpty := by
      rw [hout]
      cases ((step^[2 ^ expBits x]) (init x)).isEmpty <;> rfl
    have hcomp := compile_exec encDec hfull
    rw [hb] at hcomp
    exact hcomp
  have hstack : StackTraceBounded (compile pDec encDec) (t + 2)
      (_root_.Complexity.StackMachine.initial (compile pDec encDec) x)
      ((p_cap + Polynomial.C 2).eval x.length) := by
    change ProgramTraceBounded pDec (t + 2) pDec.start (initRegs 4 x)
      ((p_cap + Polynomial.C 2).eval x.length) at htr_dec
    exact (stackTraceBounded_compile_iff pDec encDec (t + 2) pDec.start (initRegs 4 x)
      ((p_cap + Polynomial.C 2).eval x.length)).mpr htr_dec
  have ht_le : t + 2 ≤ 2 ^ ((e_time + Polynomial.C 2).eval x.length) := by
    have h1 : 1 ≤ 2 ^ (e_time.eval x.length) := Nat.pow_pos (by decide)
    have heval : (e_time + Polynomial.C 2).eval x.length = e_time.eval x.length + 2 := by
      simp [Polynomial.eval_add, Polynomial.eval_C]
    rw [heval, pow_add]
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [h4]
    omega
  exact ⟨t + 2, out, ht_le, hrun, hstack⟩

/-- Single-tape Turing machine `EXPTIME` decision corollary for a binary-counter loop
deciding `!((step^[2 ^ expBits x] (init x)).isEmpty)`. -/
theorem exptime_of_binaryLoop
    {init step : Word → Word} {expBits : Word → ℕ} {S_bound : ℕ → ℕ}
    (hinit : TMPolyTime init)
    (hstep : TMPolyTime step)
    (hexp : TMPolyTime (fun x => unary (expBits x)))
    (hS : TMPolyBound S_bound)
    (hlen : ∀ x i, i ≤ 2 ^ expBits x → ((step^[i]) (init x)).length ≤ S_bound x.length) :
    ∃ (M : _root_.Complexity.Machine) (e : Polynomial ℕ),
      (∀ x : Word, ∃ time tape,
        time ≤ 2 ^ (e.eval x.length) ∧
        _root_.Complexity.runInput M time x =
          some (!((step^[2 ^ expBits x]) (init x)).isEmpty, tape)) ∧
      (∀ x : Word,
        _root_.Complexity.Accepts M x ↔
          !((step^[2 ^ expBits x]) (init x)).isEmpty = true) := by
  obtain ⟨S_dec, e_time, _, hS_dec⟩ := pspace_stack_of_binaryLoop hinit hstep hexp hS hlen
  let M := _root_.Complexity.StackCompile.compile S_dec
  let e_total : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * e_time +
      Polynomial.C (2 * S_dec.stacks + 4 * (S_dec.stacks + 1) + 32)
  refine ⟨M, e_total, ?_, ?_⟩
  · intro x
    obtain ⟨t, regs, ht, hrun, _⟩ := hS_dec x
    obtain ⟨time, tape, htime, hMrun, _⟩ :=
      _root_.Complexity.StackCompile.simulate S_dec t x
        (!((step^[2 ^ expBits x]) (init x)).isEmpty, regs) hrun
    have hbud : _root_.Complexity.StackCompile.budget S_dec x.length t ≤
        2 ^ (e_total.eval x.length) := by
      have hmono := _root_.Complexity.StackCompile.budget_mono S_dec x.length ht
      refine hmono.trans ?_
      let n := x.length
      let E := e_time.eval n
      have h1 : _root_.Complexity.StackInit.initBudget S_dec.stacks n ≤
          2 ^ (n + 2 * S_dec.stacks + 10) := by
        simp only [_root_.Complexity.StackInit.initBudget]
        have hn : n ≤ 2 ^ n := le_two_pow_self n
        have hs : 2 * S_dec.stacks + 9 ≤ 2 ^ (2 * S_dec.stacks + 9) := le_two_pow_self _
        have ha : 2 * n ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
        have hb1 : 2 ^ (n + 1) ≤ 2 ^ (n + 2 * S_dec.stacks + 9) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hb2 : 2 ^ (2 * S_dec.stacks + 9) ≤ 2 ^ (n + 2 * S_dec.stacks + 9) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hp : 2 ^ (n + 2 * S_dec.stacks + 10) = 2 ^ (n + 2 * S_dec.stacks + 9) * 2 :=
          pow_succ ..
        omega
      have h2 : _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E) ≤
          2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) := by
        simp only [_root_.Complexity.StackSimulation.instructionBudget]
        have hn : n + 1 ≤ 2 ^ (n + 1) := le_two_pow_self _
        have hsum : n + 2 ^ E + 1 ≤ 2 ^ (n + E + 2) := by
          have ha : n + 1 ≤ 2 ^ (n + E + 1) :=
            hn.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hb : 2 ^ E ≤ 2 ^ (n + E + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ]; omega
        have hmul_c : 4 * (S_dec.stacks + 1) + 17 ≤ 2 ^ (4 * (S_dec.stacks + 1) + 17) :=
          le_two_pow_self _
        have hmul_le : 4 * ((S_dec.stacks + 1) * (n + 2 ^ E + 1) + 1) + 13 ≤
            (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) := by
          have hpos : 1 ≤ 2 ^ (n + E + 2) := Nat.pow_pos (by decide)
          nlinarith
        calc 4 * ((S_dec.stacks + 1) * (n + 2 ^ E + 1) + 1) + 13
            ≤ (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) := hmul_le
          _ ≤ 2 ^ (4 * (S_dec.stacks + 1) + 17) * 2 ^ (n + E + 2) :=
              Nat.mul_le_mul_right _ hmul_c
          _ = 2 ^ (4 * (S_dec.stacks + 1) + 17 + (n + E + 2)) := (pow_add ..).symm
          _ ≤ 2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) :=
              Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ E * _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E) ≤
          2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) := by
        calc 2 ^ E * _root_.Complexity.StackSimulation.instructionBudget S_dec (n + 2 ^ E)
            ≤ 2 ^ E * 2 ^ (n + E + 4 * (S_dec.stacks + 1) + 20) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (E + (n + E + 4 * (S_dec.stacks + 1) + 20)) := (pow_add ..).symm
          _ = 2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) := by ring_nf
      let K := 2 * n + 2 * E + (2 * S_dec.stacks + 4 * (S_dec.stacks + 1) + 31)
      have hk1 : 2 ^ (n + 2 * S_dec.stacks + 10) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hk2 : 2 ^ (n + 2 * E + 4 * (S_dec.stacks + 1) + 20) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hK1 : 2 ^ (K + 1) = 2 ^ K * 2 := pow_succ ..
      have hKe : K + 1 = e_total.eval n := by
        simp only [e_total, K, n, E, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      simp only [_root_.Complexity.StackCompile.budget]
      rw [← hKe, hK1]
      dsimp only [n, E] at h1 h3 hk1 hk2
      omega
    exact ⟨time, tape, htime.trans hbud, hMrun⟩
  · intro x
    obtain ⟨t, regs, _, hrun, _⟩ := hS_dec x
    have hacc := _root_.Complexity.StackCompile.accepts_iff S_dec x ⟨t, _, regs, hrun⟩
    rw [hacc]
    constructor
    · rintro ⟨t', regs', hrun'⟩
      have heq := _root_.Complexity.StackMachine.run_deterministic S_dec
        (_root_.Complexity.StackMachine.initial S_dec x) hrun hrun'
      exact congrArg Prod.fst heq
    · intro htrue
      cases hb_val : ((step^[2 ^ expBits x]) (init x)).isEmpty
      · simp [hb_val] at hrun
        exact ⟨t, regs, hrun⟩
      · simp [hb_val] at htrue

end SLC.Unconditional.RegDSL
