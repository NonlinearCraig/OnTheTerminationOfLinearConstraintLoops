import SLC.Paper.ComplexityClasses
import SLC.Paper.DecisionComplexity
import SLC.Paper.MasterClassification
import SLC.Paper.AlgebraicOrbitsComplexity
import Complexity.Classes
import Complexity.PolynomialBound
import Complexity.Composition
import Complexity.Reductions
import Complexity.SAT
import Complexity.SATVariants
import Complexity.SATBounds
import Complexity.NPCompleteness
import Complexity.RestrictedSATComplete
import Complexity.StackMachine
import Complexity.StackProgram
import Complexity.StackWords
import Complexity.StackParse
import Complexity.StackPair
import Complexity.StackCompile
import Complexity.TapeToStacks
import Complexity.Binary.Basic
import Complexity.Binary.Increment
import Complexity.Binary.StackTools

/-!
# Cook–Levin and 3-SAT → Subset-Sum Transfers (`SLC.Unconditional.CookLevin`)

This module bridges `_root_.Complexity` (the external single-tape Turing-machine
`NPCompleteness-Lean4` library) to the `SLC` complexity languages:

1. Pairing equivalence bridges (`pairWords` ↔ `SLC.Complexity.pair`) and
   `inNP_iff_slcPairedVerifier`.
2. Cook–Levin transfer from `_root_.Complexity.SAT.ExactThreeSAT` to
   `SLC.Complexity.AlgebraicOrbits.threeSATLang`.
3. Carry-free base-8 bit-block 3-SAT → Subset-Sum transfer from
   `SLC.Complexity.AlgebraicOrbits.threeSATLang` to
   `SLC.Complexity.Decision.SubsetSumLang SLC.Master.encodeSSInstance`.
-/

namespace SLC.Unconditional.CookLevin

open SLC.Complexity
open SLC.Complexity.Decision

/-! ## 1. Stack-Program & `_root_.Complexity.PolyTime` Combinator Toolkit -/

section PolyTimeToolkit

open _root_.Complexity.StackProgram
open _root_.Complexity.StackWords
open _root_.Complexity.StackMachine (Registers branch)
open _root_.Complexity.Binary (restrict extend liftReg exec_embedded embed)

/-- Branching sequential combinator on `Program k`: if `p` halts with `true`, run
`onOk`; if `p` halts with `false`, run `onFail`. -/
def ifte {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) : Program k (Sum A (Sum B C)) where
  start := .inl p.start
  code := fun label => match label with
    | .inl a => mapOp Sum.inl
        (fun b => if b then .goto (.inr (.inl onOk.start))
                       else .goto (.inr (.inr onFail.start)))
        (p.code a)
    | .inr (.inl b) => mapOp (fun x => .inr (.inl x)) Op.halt (onOk.code b)
    | .inr (.inr c) => mapOp (fun x => .inr (.inr x)) Op.halt (onFail.code c)

def ifteEncoding {A B C : Type} (ea : Encoding A) (eb : Encoding B) (ec : Encoding C) :
    Encoding (Sum A (Sum B C)) :=
  ea.sum (eb.sum ec)

private theorem step_ifte_left {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) (a : A) (r : Registers k) :
    _root_.Complexity.StackProgram.step (ifte p onOk onFail) (.inl a) r = match _root_.Complexity.StackProgram.step p a r with
      | .inl (true, out) => .inr (.inr (.inl onOk.start), out)
      | .inl (false, out) => .inr (.inr (.inr onFail.start), out)
      | .inr (a', out) => .inr (.inl a', out) := by
  cases hc : p.code a with
  | halt b => cases b <;> simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp]
  | goto a' => simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp]
  | push j b a' => simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp]
  | pop j e z o => simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp, branch_map]
  | peek j e z o => simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp, branch_map]

private theorem step_ifte_ok {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) (b : B) (r : Registers k) :
    _root_.Complexity.StackProgram.step (ifte p onOk onFail) (.inr (.inl b)) r =
      match _root_.Complexity.StackProgram.step onOk b r with
      | .inl result => .inl result
      | .inr (b', out) => .inr (.inr (.inl b'), out) := by
  cases hc : onOk.code b <;> simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp, branch_map]

private theorem step_ifte_fail {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) (c : C) (r : Registers k) :
    _root_.Complexity.StackProgram.step (ifte p onOk onFail) (.inr (.inr c)) r =
      match _root_.Complexity.StackProgram.step onFail c r with
      | .inl result => .inl result
      | .inr (c', out) => .inr (.inr (.inr c'), out) := by
  cases hc : onFail.code c <;> simp [_root_.Complexity.StackProgram.step, ifte, hc, mapOp, branch_map]

private theorem exec_ifte_ok_branch {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) {b r t result}
    (h : Exec onOk b r t result) :
    Exec (ifte p onOk onFail) (.inr (.inl b)) r t result := by
  induction h with
  | halt hs => exact .halt (by rw [step_ifte_ok, hs])
  | next hs _ ih => exact .next (by rw [step_ifte_ok, hs]) ih

private theorem exec_ifte_fail_branch {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) {c r t result}
    (h : Exec onFail c r t result) :
    Exec (ifte p onOk onFail) (.inr (.inr c)) r t result := by
  induction h with
  | halt hs => exact .halt (by rw [step_ifte_fail, hs])
  | next hs _ ih => exact .next (by rw [step_ifte_fail, hs]) ih

theorem exec_ifte_true {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) {a r t middle s result}
    (hp : Exec p a r t (true, middle))
    (hok : Exec onOk onOk.start middle s result) :
    Exec (ifte p onOk onFail) (.inl a) r (t + s) result := by
  apply exec_link p (ifte p onOk onFail) Sum.inl hp
  · intro a r a' r' hs; rw [step_ifte_left, hs]
  · intro a r hs; exact .next (by rw [step_ifte_left, hs]) (exec_ifte_ok_branch p onOk onFail hok)

theorem exec_ifte_false {k : Nat} {A B C : Type} (p : Program k A)
    (onOk : Program k B) (onFail : Program k C) {a r t middle s result}
    (hp : Exec p a r t (false, middle))
    (hfail : Exec onFail onFail.start middle s result) :
    Exec (ifte p onOk onFail) (.inl a) r (t + s) result := by
  apply exec_link p (ifte p onOk onFail) Sum.inl hp
  · intro a r a' r' hs; rw [step_ifte_left, hs]
  · intro a r hs; exact .next (by rw [step_ifte_left, hs]) (exec_ifte_fail_branch p onOk onFail hfail)

/-- Helper: compile and prove `_root_.Complexity.PolyTime` from a total `Program k L`. -/
theorem polyTime_of_program {k : Nat} {L : Type} (p : Program k L) (enc : Encoding L)
    (bound : Nat → Nat) (hbound : _root_.Complexity.PolynomialBound bound) {f : Word → Word}
    (hrun : ∀ input : Word, ∃ time registers, time ≤ bound input.length ∧
      Exec p p.start (fun j => if j = 0 then input else []) time (true, registers) ∧
      registers 0 = f input) :
    _root_.Complexity.PolyTime f := by
  refine _root_.Complexity.StackCompile.polyTime_of_stack (compile p enc) bound hbound ?_
  intro input
  obtain ⟨time, registers, ht, he, ho⟩ := hrun input
  exact ⟨time, registers, ht, compile_exec enc he, ho⟩

/-- Polynomial evaluation is bounded by `_root_.Complexity.powerBound`. -/
theorem poly_eval_le_powerBound (q : Polynomial ℕ) :
    ∃ c k, ∀ n : ℕ, q.eval n ≤ _root_.Complexity.powerBound c k n := by
  refine ⟨q.support.sum (fun i => q.coeff i), q.natDegree, fun n => ?_⟩
  rw [_root_.Complexity.powerBound_eq, Polynomial.eval_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hdeg : i ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hpow : n ^ i ≤ (n + 1) ^ q.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hdeg)
  exact Nat.mul_le_mul_left (q.coeff i) hpow

/-- `_root_.Complexity.PolynomialBound` for `fun n => p.eval n`. -/
theorem polynomialBound_of_polynomial (q : Polynomial ℕ) :
    _root_.Complexity.PolynomialBound (fun n => q.eval n) :=
  poly_eval_le_powerBound q

/-- Composing a `_root_.Complexity.PolyTime` transducer with a `_root_.Complexity.PolynomialTimeMachine` yields a
`_root_.Complexity.PolynomialTimeMachine` deciding `_root_.Complexity.Accepts M (f x)`. -/
theorem polynomialTimeMachine_comp {f : Word → Word} {M : _root_.Complexity.Machine}
    (hf : _root_.Complexity.PolyTime f) (hM : _root_.Complexity.PolynomialTimeMachine M) :
    ∃ M' : _root_.Complexity.Machine, _root_.Complexity.PolynomialTimeMachine M' ∧
      ∀ x : Word, _root_.Complexity.Accepts M' x ↔ _root_.Complexity.Accepts M (f x) := by
  obtain ⟨M_f, cf, kf, hMf⟩ := hf
  obtain ⟨cm, km, hMm⟩ := hM
  let prog : Program 2 (Sum (_root_.Complexity.TapeToStacks.NormalLabel M_f)
      (Sum (Sum (Fin 4) (Fin 6)) (_root_.Complexity.TapeToStacks.Label M))) :=
    seq (_root_.Complexity.TapeToStacks.normalized M_f) (seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M))
  let enc : Encoding (Sum (_root_.Complexity.TapeToStacks.NormalLabel M_f)
      (Sum (Sum (Fin 4) (Fin 6)) (_root_.Complexity.TapeToStacks.Label M))) :=
    Encoding.sum (_root_.Complexity.TapeToStacks.normalEncoding M_f)
      (Encoding.sum (Encoding.sum (Encoding.fin 3) (Encoding.fin 5))
        (_root_.Complexity.TapeToStacks.labelEncoding M))
  let S : _root_.Complexity.StackMachine.Machine := compile prog enc
  let lenBound := fun n => n + 2 * _root_.Complexity.powerBound cf kf n
  let bound : Nat → Nat := fun n =>
    18 * (n + _root_.Complexity.powerBound cf kf n + 2) +
      (5 * lenBound n + 4 + (4 * _root_.Complexity.powerBound cm km (lenBound n) + 2))
  have hbound : _root_.Complexity.PolynomialBound bound := by
    have hpf := _root_.Complexity.PolynomialBound.power cf kf
    have hlen : _root_.Complexity.PolynomialBound lenBound :=
      _root_.Complexity.PolynomialBound.identity.add ((_root_.Complexity.PolynomialBound.constant 2).mul hpf)
    have hpm : _root_.Complexity.PolynomialBound (fun n => _root_.Complexity.powerBound cm km (lenBound n)) :=
      (_root_.Complexity.PolynomialBound.power cm km).comp hlen
    have h1 : _root_.Complexity.PolynomialBound (fun n => 18 * (n + _root_.Complexity.powerBound cf kf n + 2)) :=
      (_root_.Complexity.PolynomialBound.constant 18).mul
        ((_root_.Complexity.PolynomialBound.identity.add hpf).add (_root_.Complexity.PolynomialBound.constant 2))
    have h2 : _root_.Complexity.PolynomialBound (fun n => 5 * lenBound n + 4 +
        (4 * _root_.Complexity.powerBound cm km (lenBound n) + 2)) :=
      (((_root_.Complexity.PolynomialBound.constant 5).mul hlen).add (_root_.Complexity.PolynomialBound.constant 4)).add
        (((_root_.Complexity.PolynomialBound.constant 4).mul hpm).add (_root_.Complexity.PolynomialBound.constant 2))
    exact h1.add h2
  have hspec : ∀ input : Word, ∃ time decision registers,
      time ≤ bound input.length ∧
      _root_.Complexity.StackMachine.runInput S time input = some (decision, registers) ∧
      (decision = true ↔ _root_.Complexity.Accepts M (f input)) := by
    intro input
    obtain ⟨tf, midTape, htf, hrunf, hmid⟩ := hMf input
    have hlen_mid := _root_.Complexity.runInput_output_length_le M_f tf input (true, midTape) hrunf
    simp only at hlen_mid
    have hmid_le : (f input).length ≤ lenBound input.length := by
      rw [← hmid]
      exact hlen_mid.trans (by simp [lenBound]; omega)
    obtain ⟨tm, dec, outTape, htm, hrunm⟩ := hMm (f input)
    have htm' : tm ≤ _root_.Complexity.powerBound cm km (lenBound input.length) :=
      htm.trans (_root_.Complexity.powerBound_mono cm km hmid_le)
    obtain ⟨t1, ht1, he1⟩ := _root_.Complexity.TapeToStacks.exec_normalized M_f tf input midTape hrunf
    rw [hmid] at he1
    have he2 := _root_.Complexity.TapeToStacks.exec_initializer (f input)
    obtain ⟨t3, ht3, he3⟩ := _root_.Complexity.TapeToStacks.simulate_core M tm (f input) dec outTape hrunm []
    have hfull := exec_seq (_root_.Complexity.TapeToStacks.normalized M_f)
      (seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M)) he1
      (exec_seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M) he2 he3)
    have hrun_stack : _root_.Complexity.StackMachine.runInput S (t1 + (5 * (f input).length + 4 + t3)) input =
        some (dec, _root_.Complexity.TapeToStacks.resultRegs [] outTape) := by
      simpa only [_root_.Complexity.StackMachine.runInput, _root_.Complexity.StackMachine.initial, S, prog,
        _root_.Complexity.TapeToStacks.registers_initial, compile, seq] using compile_exec enc hfull
    refine ⟨t1 + (5 * (f input).length + 4 + t3), dec, _root_.Complexity.TapeToStacks.resultRegs [] outTape,
      ?_, hrun_stack, ?_⟩
    · have ht1' : t1 ≤ 18 * (input.length + _root_.Complexity.powerBound cf kf input.length + 2) := by omega
      have h5 : 5 * (f input).length ≤ 5 * lenBound input.length := Nat.mul_le_mul_left 5 hmid_le
      have ht3' : t3 ≤ 4 * _root_.Complexity.powerBound cm km (lenBound input.length) + 2 := by omega
      dsimp only [bound]
      omega
    · constructor
      · rintro rfl
        exact ⟨tm, outTape, hrunm⟩
      · rintro ⟨tm', outTape', hrunm'⟩
        have heq := _root_.Complexity.run_deterministic M (_root_.Complexity.initial M (f input)) hrunm' hrunm
        exact (congrArg Prod.fst heq).symm
  refine ⟨_root_.Complexity.StackCompile.compile S, ?_, ?_⟩
  · apply _root_.Complexity.StackCompile.polynomialTimeMachine_of_stack S bound hbound
    intro input
    obtain ⟨time, dec, regs, ht, hr, _⟩ := hspec input
    exact ⟨time, dec, regs, ht, hr⟩
  · intro x
    obtain ⟨time, dec, regs, _, hr, hiff⟩ := hspec x
    rw [_root_.Complexity.StackCompile.accepts_iff S x ⟨time, dec, regs, hr⟩, ← hiff]
    constructor
    · rintro ⟨t', r', hr'⟩
      exact (congrArg Prod.fst (_root_.Complexity.StackMachine.run_deterministic S (_root_.Complexity.StackMachine.initial S x) hr' hr)).symm
    · rintro rfl
      exact ⟨time, regs, hr⟩

/-! ### Basic `_root_.Complexity.PolyTime` Word Combinators -/

theorem polyTime_cons (b : Bool) : _root_.Complexity.PolyTime (fun x : Word => b :: x) := by
  refine polyTime_of_program (push (k := 0) 0 b) Encoding.bool
    (fun _ => 2) (_root_.Complexity.PolynomialBound.constant 2) ?_
  intro input
  refine ⟨2, _, le_rfl, exec_push (k := 0) 0 b _, by simp⟩

theorem polyTime_const_nil : _root_.Complexity.PolyTime (fun _ : Word => ([] : Word)) := by
  refine polyTime_of_program (clear (k := 0) 0) Encoding.bool
    (_root_.Complexity.powerBound 2 1) (_root_.Complexity.PolynomialBound.power 2 1) ?_
  intro input
  refine ⟨input.length + 2, _, ?_, exec_clear (k := 0) 0 _, by simp⟩
  simp [_root_.Complexity.powerBound_eq]; omega

theorem polyTime_const (c : Word) : _root_.Complexity.PolyTime (fun _ : Word => c) := by
  induction c with
  | nil => exact polyTime_const_nil
  | cons b bs ih => exact _root_.Complexity.polyTime_comp (polyTime_cons b) ih

theorem polyTime_tail : _root_.Complexity.PolyTime (List.tail (α := Bool)) := by
  refine polyTime_of_program (pop (k := 0) 0) Encoding.bool
    (fun _ => 2) (_root_.Complexity.PolynomialBound.constant 2) ?_
  intro input
  refine ⟨2, _, le_rfl, exec_pop (k := 0) 0 _, by simp⟩

theorem polyTime_headIsTrue :
    _root_.Complexity.PolyTime (fun x : Word => match x with | true :: _ => [true] | _ => []) := by
  let okTrue : Program 0 (Sum Bool Bool) := seq (clear 0) (push 0 true)
  let prog := peekCase (k := 0) 0 (clear 0) (clear 0) okTrue
  let enc := Encoding.unit.sum (Encoding.bool.sum (Encoding.bool.sum (Encoding.bool.sum Encoding.bool)))
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 3 1) (_root_.Complexity.PolynomialBound.power 3 1) ?_
  intro input
  cases input with
  | nil =>
    refine ⟨_, _, ?_, exec_peekCase_empty 0 (clear 0) (clear 0) okTrue rfl (exec_clear 0 _), by simp⟩
    simp [_root_.Complexity.powerBound_eq]
  | cons b rest =>
    cases b
    · refine ⟨_, _, ?_, exec_peekCase_zero 0 (clear 0) (clear 0) okTrue rfl (exec_clear 0 _), by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega
    · have h1 := exec_clear (k := 0) 0 (fun j : Fin 1 => if j = 0 then true :: rest else [])
      have h2 := exec_push (k := 0) 0 true (_root_.Complexity.StackMachine.set (fun j : Fin 1 => if j = 0 then true :: rest else []) 0 [])
      have hs := exec_seq (clear 0) (push 0 true) h1 h2
      refine ⟨_, _, ?_, exec_peekCase_one 0 (clear 0) (clear 0) okTrue rfl hs, by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega

theorem polyTime_headBool :
    _root_.Complexity.PolyTime (fun x : Word => match x with | b :: _ => [b] | [] => []) := by
  let okFalse : Program 0 (Sum Bool Bool) := seq (clear 0) (push 0 false)
  let okTrue : Program 0 (Sum Bool Bool) := seq (clear 0) (push 0 true)
  let prog : Program 0 (Sum Unit (Sum Unit (Sum (Sum Bool Bool) (Sum Bool Bool)))) :=
    peekCase 0 (stop 0 true) okFalse okTrue
  let enc := Encoding.unit.sum (Encoding.unit.sum
    ((Encoding.bool.sum Encoding.bool).sum (Encoding.bool.sum Encoding.bool)))
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 3 1) (_root_.Complexity.PolynomialBound.power 3 1) ?_
  intro input
  cases input with
  | nil =>
    refine ⟨2, _, by simp [_root_.Complexity.powerBound_eq],
      exec_peekCase_empty 0 (stop 0 true) okFalse okTrue rfl (exec_stop 0 true _), rfl⟩
  | cons b rest =>
    cases b
    · have h1 := exec_clear (k := 0) 0 (fun j : Fin 1 => if j = 0 then false :: rest else [])
      have h2 := exec_push (k := 0) 0 false (_root_.Complexity.StackMachine.set (fun j : Fin 1 => if j = 0 then false :: rest else []) 0 [])
      have hs := exec_seq (clear 0) (push 0 false) h1 h2
      refine ⟨_, _, ?_, exec_peekCase_zero 0 (stop 0 true) okFalse okTrue rfl hs, by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega
    · have h1 := exec_clear (k := 0) 0 (fun j : Fin 1 => if j = 0 then true :: rest else [])
      have h2 := exec_push (k := 0) 0 true (_root_.Complexity.StackMachine.set (fun j : Fin 1 => if j = 0 then true :: rest else []) 0 [])
      have hs := exec_seq (clear 0) (push 0 true) h1 h2
      refine ⟨_, _, ?_, exec_peekCase_one 0 (stop 0 true) okFalse okTrue rfl hs, by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega

theorem polyTime_isEmpty :
    _root_.Complexity.PolyTime (fun x : Word => if x.isEmpty then [true] else []) := by
  let prog := peekCase (k := 0) 0 (push 0 true) (clear 0) (clear 0)
  let enc := Encoding.unit.sum (Encoding.bool.sum (Encoding.bool.sum Encoding.bool))
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 3 1) (_root_.Complexity.PolynomialBound.power 3 1) ?_
  intro input
  cases input with
  | nil =>
    refine ⟨3, _, by simp [_root_.Complexity.powerBound_eq],
      exec_peekCase_empty 0 (push 0 true) (clear 0) (clear 0) rfl (exec_push 0 true _), by simp⟩
  | cons b rest =>
    cases b
    · refine ⟨_, _, ?_, exec_peekCase_zero 0 (push 0 true) (clear 0) (clear 0) rfl (exec_clear 0 _), by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega
    · refine ⟨_, _, ?_, exec_peekCase_one 0 (push 0 true) (clear 0) (clear 0) rfl (exec_clear 0 _), by simp⟩
      simp [_root_.Complexity.powerBound_eq]; omega

theorem polyTime_reverse : _root_.Complexity.PolyTime (List.reverse (α := Bool)) := by
  let prog : Program 2 (Sum (Fin 4) (Sum (Fin 4) (Fin 4))) :=
    seq (transfer 0 1) (seq (transfer 1 2) (transfer 2 0))
  let enc := (Encoding.fin 3).sum ((Encoding.fin 3).sum (Encoding.fin 3))
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 7 1) (_root_.Complexity.PolynomialBound.power 7 1) ?_
  intro input
  let r0 : Registers 2 := fun j => if j = 0 then input else []
  have h1 := exec_transfer (k := 2) 0 1 (by decide) r0
  let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 []) 1 ((r0 0).reverse ++ r0 1)
  have hr1_1 : r1 1 = input.reverse := by simp [r1, r0]
  have hr1_2 : r1 2 = [] := by simp [r1, r0]
  have h2 := exec_transfer (k := 2) 1 2 (by decide) r1
  let r2 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r1 1 []) 2 ((r1 1).reverse ++ r1 2)
  have hr2_0 : r2 0 = [] := by simp [r2, r1, r0]
  have hr2_2 : r2 2 = input := by simp [r2, hr1_1, hr1_2]
  have h3 := exec_transfer (k := 2) 2 0 (by decide) r2
  have hs := exec_seq _ _ h1 (exec_seq _ _ h2 h3)
  refine ⟨_, _, ?_, hs, ?_⟩
  · simp [r2, r1, r0, hr1_1, hr2_2, _root_.Complexity.powerBound_eq]; omega
  · simp [hr2_0, hr2_2]

theorem polyTime_unaryLen : _root_.Complexity.PolyTime (fun x : Word => List.replicate x.length true) := by
  let prog := seq (_root_.Complexity.StackWords.length (k := 2) 0 1 2) (seq (clear 0) (transfer 1 0))
  let enc := copyMapEncoding.sum (Encoding.bool.sum (Encoding.fin 3))
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 10 1) (_root_.Complexity.PolynomialBound.power 10 1) ?_
  intro input
  let r0 : Registers 2 := fun j => if j = 0 then input else []
  have hr0_1 : (r0 1).length = 0 := rfl
  have h1 := exec_length (k := 2) 0 1 2 (by decide) (by decide) (by decide) r0 rfl
  let r1 := _root_.Complexity.StackMachine.set r0 1 (List.replicate (r0 0).length true)
  have hr1_0 : r1 0 = input := rfl
  have hr1_1 : r1 1 = List.replicate input.length true := rfl
  have h2 := exec_clear (k := 2) 0 r1
  let r2 := _root_.Complexity.StackMachine.set r1 0 []
  have hr2_1 : r2 1 = List.replicate input.length true := hr1_1
  have h3 := exec_transfer (k := 2) 1 0 (by decide) r2
  have hs := exec_seq _ _ h1 (exec_seq _ _ h2 h3)
  refine ⟨_, _, ?_, hs, ?_⟩
  · simp [hr0_1, hr1_0, hr2_1, r0, _root_.Complexity.powerBound_eq]; omega
  · simp [r2, hr1_1]

/-- Double-transfer: pops each bit `b` from `src` and pushes `b, b` onto `dst`.
When `src = x.reverse` and `dst = y`, the resulting `dst` is `dbl x ++ y`. -/
def dblTransfer {k : Nat} (src dst : Fin (k + 1)) : Program k (Fin 6) where
  start := 0
  code := fun q =>
    if q = 0 then .pop src 1 2 4
    else if q = 1 then .halt true
    else if q = 2 then .push dst false 3
    else if q = 3 then .push dst false 0
    else if q = 4 then .push dst true 5
    else .push dst true 0

theorem exec_dblTransfer_aux {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (xs : Word) (r : Registers k) (hr : r src = xs) :
    Exec (dblTransfer src dst) 0 r (3 * xs.length + 2)
      (true, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r src []) dst (dbl xs.reverse ++ r dst)) := by
  induction xs generalizing r with
  | nil =>
    have heq : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r src []) dst (r dst) = _root_.Complexity.StackMachine.set r src [] := by
      have hh : (_root_.Complexity.StackMachine.set r src []) dst = r dst := by simp [Ne.symm hne]
      rw [← hh, set_unchanged]
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add,
      List.reverse_nil, dbl_nil, List.nil_append, heq]
    apply Exec.next (q' := 1) (r' := _root_.Complexity.StackMachine.set r src [])
    · simp [_root_.Complexity.StackProgram.step, dblTransfer, hr, branch]
    · exact .halt (by simp [_root_.Complexity.StackProgram.step, dblTransfer])
  | cons b xs ih =>
    let r1 := _root_.Complexity.StackMachine.set r src xs
    let r2 := _root_.Complexity.StackMachine.set r1 dst (b :: r1 dst)
    let r3 := _root_.Complexity.StackMachine.set r2 dst (b :: r2 dst)
    have hr3 : r3 src = xs := by simp [r3, r2, r1, hne]
    have ht := ih r3 hr3
    have hpop : _root_.Complexity.StackProgram.step (dblTransfer src dst) 0 r =
        .inr ((if b then 4 else 2), r1) := by
      cases b <;> simp [_root_.Complexity.StackProgram.step, dblTransfer, hr, branch, r1]
    have hp1 : _root_.Complexity.StackProgram.step (dblTransfer src dst) (if b then 4 else 2) r1 =
        .inr ((if b then 5 else 3), r2) := by
      cases b <;> simp [_root_.Complexity.StackProgram.step, dblTransfer, r2]
    have hp2 : _root_.Complexity.StackProgram.step (dblTransfer src dst) (if b then 5 else 3) r2 =
        .inr (0, r3) := by
      cases b <;> simp [_root_.Complexity.StackProgram.step, dblTransfer, r3]
    have hh := Exec.next hpop (Exec.next hp1 (Exec.next hp2 ht))
    have hdbl_app : ∀ u v : Word, dbl (u ++ v) = dbl u ++ dbl v := by
      intro u v
      induction u with
      | nil => rfl
      | cons a u iha => simp [dbl, iha]
    have hout : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r3 src []) dst (dbl xs.reverse ++ r3 dst) =
        _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r src []) dst (dbl (b :: xs).reverse ++ r dst) := by
      funext a
      by_cases had : a = dst
      · subst a
        simp [r3, r2, r1, hne, hne.symm, List.reverse_cons, hdbl_app, dbl, List.append_assoc]
      · by_cases has : a = src
        · subst a; simp [had]
        · simp [r3, r2, r1, _root_.Complexity.StackMachine.set, had, has]
    rw [hout] at hh
    simpa [Nat.mul_add, Nat.add_assoc] using hh

theorem exec_dblTransfer {k : Nat} (src dst : Fin (k + 1)) (hne : src ≠ dst)
    (r : Registers k) :
    Exec (dblTransfer src dst) 0 r (3 * (r src).length + 2)
      (true, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r src []) dst (dbl (r src).reverse ++ r dst)) :=
  exec_dblTransfer_aux src dst hne (r src) r rfl

theorem polyTime_dbl : _root_.Complexity.PolyTime dbl := by
  let prog := seq (transfer (k := 1) 0 1) (dblTransfer 1 0)
  let enc := (Encoding.fin 3).sum (Encoding.fin 5)
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 6 1) (_root_.Complexity.PolynomialBound.power 6 1) ?_
  intro input
  let r0 : Registers 1 := fun j => if j = 0 then input else []
  have h1 := exec_transfer (k := 1) 0 1 (by decide) r0
  let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 []) 1 ((r0 0).reverse ++ r0 1)
  have h2 := exec_dblTransfer (k := 1) 1 0 (by decide) r1
  have hs := exec_seq _ _ h1 h2
  refine ⟨_, _, ?_, hs, ?_⟩
  · simp [r1, r0, _root_.Complexity.powerBound_eq]; omega
  · simp [r1, r0]

/-! ### Embedded `_root_.Complexity.TapeToStacks.normalized` Helpers -/

private theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  omega

private theorem restrict_regs {k : Nat} (hk : 2 ≤ k) (r : Registers k)
    (h1 : r ⟨1, by omega⟩ = []) (h2 : r ⟨2, by omega⟩ = []) :
    restrict hk r = _root_.Complexity.TapeToStacks.regs (r 0) [] [] := by
  funext j
  rcases fin3_cases j with rfl | rfl | rfl
  · rfl
  · simp [restrict, liftReg, h1]
  · simp [restrict, liftReg, h2]

private theorem extend_regs_eq {k : Nat} (hk : 2 ≤ k) (r : Registers k) (out : Word) :
    extend hk r (_root_.Complexity.TapeToStacks.regs out [] []) =
      fun j : Fin (k + 1) =>
        if j.val = 0 then out else if j.val = 1 then [] else if j.val = 2 then [] else r j := by
  funext j
  rcases j with ⟨jv, hjv⟩
  by_cases h0 : jv = 0
  · subst h0; simp [extend, _root_.Complexity.TapeToStacks.regs]
  · by_cases h1 : jv = 1
    · subst h1; simp [extend, _root_.Complexity.TapeToStacks.regs]
    · by_cases h2 : jv = 2
      · subst h2; simp [extend, _root_.Complexity.TapeToStacks.regs]
      · by_cases h3 : jv < 3
        · omega
        · simp [extend, h3, h0, h1, h2]

private theorem exec_embedded_normalized {k : Nat} (hk : 2 ≤ k) (M : _root_.Complexity.Machine)
    (fuel : Nat) (x : Word) (outTape : _root_.Complexity.Tape)
    (hrun : _root_.Complexity.runInput M fuel x = some (true, outTape))
    (r : Registers k) (hx : r 0 = x) (h1 : r ⟨1, by omega⟩ = []) (h2 : r ⟨2, by omega⟩ = []) :
    ∃ time, time ≤ 18 * (x.length + fuel + 2) ∧
      Exec (embed hk (_root_.Complexity.TapeToStacks.normalized M)) (_root_.Complexity.TapeToStacks.normalized M).start r time
        (true, fun j : Fin (k + 1) =>
          if j.val = 0 then outTape.output
          else if j.val = 1 then []
          else if j.val = 2 then []
          else r j) := by
  obtain ⟨time, ht, he⟩ := _root_.Complexity.TapeToStacks.exec_normalized M fuel x outTape hrun
  rw [← hx, ← restrict_regs hk r h1 h2] at he
  have he' := exec_embedded hk (_root_.Complexity.TapeToStacks.normalized M) he
  rw [extend_regs_eq hk r outTape.output] at he'
  exact ⟨time, ht, he'⟩

/-! ### Conditional, Append, Pair, Word Equality, and Bounded Loops -/

theorem polyTime_ite {c t e : Word → Word}
    (hc : _root_.Complexity.PolyTime c) (ht : _root_.Complexity.PolyTime t) (he : _root_.Complexity.PolyTime e) :
    _root_.Complexity.PolyTime (fun x => if !(c x).isEmpty then t x else e x) := by
  obtain ⟨Mc, cc, kc, hMc⟩ := hc
  obtain ⟨Mt, ct, kt, hMt⟩ := ht
  obtain ⟨Me, ce, ke, hMe⟩ := he
  let hk : 2 ≤ 3 := by decide
  let r0_copy := copy (k := 3) 0 3 1
  let runC := embed hk (_root_.Complexity.TapeToStacks.normalized Mc)
  let restoreX : Program 3 (Sum Bool (Sum (Fin 4) (Fin 4))) :=
    seq (clear 0) (seq (transfer 3 1) (transfer 1 0))
  let branchT := seq restoreX (embed hk (_root_.Complexity.TapeToStacks.normalized Mt))
  let branchE := seq restoreX (embed hk (_root_.Complexity.TapeToStacks.normalized Me))
  let prog := seq r0_copy (seq runC (peekCase 0 branchE branchT branchT))
  let encRestore := Encoding.bool.sum ((Encoding.fin 3).sum (Encoding.fin 3))
  let encBranchT := encRestore.sum (_root_.Complexity.TapeToStacks.normalEncoding Mt)
  let encBranchE := encRestore.sum (_root_.Complexity.TapeToStacks.normalEncoding Me)
  let enc := copyMapEncoding.sum ((_root_.Complexity.TapeToStacks.normalEncoding Mc).sum
    (Encoding.unit.sum (encBranchE.sum (encBranchT.sum encBranchT))))
  let outLenC := fun n => n + 2 * _root_.Complexity.powerBound cc kc n
  let bound : Nat → Nat := fun n =>
    (6 * n + 6) + (18 * (n + _root_.Complexity.powerBound cc kc n + 2) + (1 +
      ((outLenC n + 2 + (2 * n + 2 + (2 * n + 2))) +
        (18 * (n + (_root_.Complexity.powerBound ct kt n + _root_.Complexity.powerBound ce ke n) + 2)))))
  have hbound : _root_.Complexity.PolynomialBound bound := by
    have hpc := _root_.Complexity.PolynomialBound.power cc kc
    have hpt := _root_.Complexity.PolynomialBound.power ct kt
    have hpe := _root_.Complexity.PolynomialBound.power ce ke
    have hoC : _root_.Complexity.PolynomialBound outLenC :=
      _root_.Complexity.PolynomialBound.identity.add ((_root_.Complexity.PolynomialBound.constant 2).mul hpc)
    have b1 := ((_root_.Complexity.PolynomialBound.constant 6).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 6)
    have b2 := (_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpc).add (_root_.Complexity.PolynomialBound.constant 2))
    have bRest := (hoC.add (_root_.Complexity.PolynomialBound.constant 2)).add
      ((((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)).add
       (((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)))
    have b3 := (_root_.Complexity.PolynomialBound.constant 18).mul
      ((_root_.Complexity.PolynomialBound.identity.add (hpt.add hpe)).add (_root_.Complexity.PolynomialBound.constant 2))
    exact b1.add (b2.add ((_root_.Complexity.PolynomialBound.constant 1).add (bRest.add b3)))
  refine polyTime_of_program prog enc bound hbound ?_
  intro x
  let rInit : Registers 3 := fun j => if j = 0 then x else []
  have hcopy := exec_copy (k := 3) 0 3 1 (by decide) (by decide) (by decide) rInit rfl
  let r1 := _root_.Complexity.StackMachine.set rInit 3 x
  obtain ⟨tc, tapeC, htc, hrunc, hoc⟩ := hMc x
  have hlenC : (c x).length ≤ outLenC x.length := by
    have h1 := _root_.Complexity.runInput_output_length_le Mc tc x (true, tapeC) hrunc
    simp only at h1
    rw [hoc] at h1
    exact h1.trans (by simp [outLenC]; omega)
  obtain ⟨t1, ht1, he1⟩ := exec_embedded_normalized hk Mc tc x tapeC hrunc r1 rfl
    (by simp [r1, rInit]) (by simp [r1, rInit])
  let r2 : Registers 3 := fun j =>
    if j.val = 0 then tapeC.output else if j.val = 1 then [] else if j.val = 2 then [] else r1 j
  have hr2_0 : r2 0 = c x := hoc
  have hr2_1 : r2 1 = [] := rfl
  have hr2_2 : r2 2 = [] := rfl
  have hr2_3 : r2 3 = x := by simp [r2, r1]
  have execRestore : Exec restoreX restoreX.start r2 ((c x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)))
      (true, fun j : Fin 4 => if j = 0 then x else []) := by
    have hc0 := exec_clear (k := 3) 0 r2
    let ra := _root_.Complexity.StackMachine.set r2 0 []
    have htr1 := exec_transfer (k := 3) 3 1 (by decide) ra
    let rb := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set ra 3 []) 1 ((ra 3).reverse ++ ra 1)
    have htr2 := exec_transfer (k := 3) 1 0 (by decide) rb
    have hfin : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set rb 1 []) 0 ((rb 1).reverse ++ rb 0) = fun j : Fin 4 => if j = 0 then x else [] := by
      funext j
      fin_cases j <;> simp [rb, ra, hr2_1, hr2_2, hr2_3]
    rw [hfin] at htr2
    have hseq := exec_seq _ _ hc0 (exec_seq _ _ htr1 htr2)
    have hcost : (r2 0).length + 2 + (2 * (ra 3).length + 2 + (2 * (rb 1).length + 2)) =
        (c x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)) := by
      simp [rb, ra, hr2_0, hr2_1, hr2_3]
    rw [hcost] at hseq
    exact hseq
  have hrInit_0 : (rInit 0).length = x.length := rfl
  have hrInit_3 : (rInit 3).length = 0 := rfl
  cases hcx : c x with
  | nil =>
    obtain ⟨te, tapeE, hte, hrune, hoe⟩ := hMe x
    obtain ⟨t2, ht2, he2⟩ := exec_embedded_normalized hk Me te x tapeE hrune
      (fun j : Fin 4 => if j = 0 then x else []) rfl rfl rfl
    have hbr := exec_seq _ _ execRestore he2
    have hpeek := exec_peekCase_empty (k := 3) 0 branchE branchT branchT (hr2_0.trans hcx) hbr
    have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 hpeek)
    refine ⟨_, _, ?_, hfull, ?_⟩
    · simp only [hrInit_0, hrInit_3, bound]
      omega
    · simp [hcx, hoe]
  | cons b bs =>
    obtain ⟨tt, tapeT, htt, hrunt, hot⟩ := hMt x
    obtain ⟨t2, ht2, he2⟩ := exec_embedded_normalized hk Mt tt x tapeT hrunt
      (fun j : Fin 4 => if j = 0 then x else []) rfl rfl rfl
    have hbr := exec_seq _ _ execRestore he2
    cases b
    · have hpeek := exec_peekCase_zero (k := 3) 0 branchE branchT branchT (hr2_0.trans hcx) hbr
      have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 hpeek)
      refine ⟨_, _, ?_, hfull, ?_⟩
      · simp only [hrInit_0, hrInit_3, bound]
        omega
      · simp [hcx, hot]
    · have hpeek := exec_peekCase_one (k := 3) 0 branchE branchT branchT (hr2_0.trans hcx) hbr
      have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 hpeek)
      refine ⟨_, _, ?_, hfull, ?_⟩
      · simp only [hrInit_0, hrInit_3, bound]
        omega
      · simp [hcx, hot]

theorem polyTime_append {f g : Word → Word}
    (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => f x ++ g x) := by
  obtain ⟨Mf, cf, kf, hMf⟩ := hf
  obtain ⟨Mg, cg, kg, hMg⟩ := hg
  let hk : 2 ≤ 4 := by decide
  let prog :=
    seq (copy (k := 4) 0 3 1)
    (seq (embed hk (_root_.Complexity.TapeToStacks.normalized Mf))
    (seq (transfer 0 4)
    (seq (transfer 3 1)
    (seq (transfer 1 0)
    (seq (embed hk (_root_.Complexity.TapeToStacks.normalized Mg))
         (transfer 4 0))))))
  let enc := copyMapEncoding.sum ((_root_.Complexity.TapeToStacks.normalEncoding Mf).sum
    ((Encoding.fin 3).sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum
    ((_root_.Complexity.TapeToStacks.normalEncoding Mg).sum (Encoding.fin 3))))))
  let outLenF := fun n => n + 2 * _root_.Complexity.powerBound cf kf n
  let bound : Nat → Nat := fun n =>
    (6 * n + 6) + (18 * (n + _root_.Complexity.powerBound cf kf n + 2) +
      ((2 * outLenF n + 2) + ((2 * n + 2) + ((2 * n + 2) +
      (18 * (n + _root_.Complexity.powerBound cg kg n + 2) + (2 * outLenF n + 2))))))
  have hbound : _root_.Complexity.PolynomialBound bound := by
    have hpf := _root_.Complexity.PolynomialBound.power cf kf
    have hpg := _root_.Complexity.PolynomialBound.power cg kg
    have hoF : _root_.Complexity.PolynomialBound outLenF :=
      _root_.Complexity.PolynomialBound.identity.add ((_root_.Complexity.PolynomialBound.constant 2).mul hpf)
    have b1 := ((_root_.Complexity.PolynomialBound.constant 6).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 6)
    have b2 := (_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpf).add (_root_.Complexity.PolynomialBound.constant 2))
    have b3 := ((_root_.Complexity.PolynomialBound.constant 2).mul hoF).add (_root_.Complexity.PolynomialBound.constant 2)
    have b4 := ((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)
    have b5 := (_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpg).add (_root_.Complexity.PolynomialBound.constant 2))
    exact b1.add (b2.add (b3.add (b4.add (b4.add (b5.add b3)))))
  refine polyTime_of_program prog enc bound hbound ?_
  intro x
  let rInit : Registers 4 := fun j => if j = 0 then x else []
  have hcopy := exec_copy (k := 4) 0 3 1 (by decide) (by decide) (by decide) rInit rfl
  let r1 := _root_.Complexity.StackMachine.set rInit 3 x
  obtain ⟨tf, tapeF, htf, hrunf, hof⟩ := hMf x
  have hlenF : (f x).length ≤ outLenF x.length := by
    have h1 := _root_.Complexity.runInput_output_length_le Mf tf x (true, tapeF) hrunf
    simp only at h1
    rw [hof] at h1
    exact h1.trans (by simp [outLenF]; omega)
  obtain ⟨t1, ht1, he1⟩ := exec_embedded_normalized hk Mf tf x tapeF hrunf r1 rfl
    (by simp [r1, rInit]) (by simp [r1, rInit])
  let r2 : Registers 4 := fun j =>
    if j.val = 0 then tapeF.output else if j.val = 1 then [] else if j.val = 2 then [] else r1 j
  have hr2_0 : r2 0 = f x := hof
  have hr2_1 : r2 1 = [] := rfl
  have hr2_2 : r2 2 = [] := rfl
  have hr2_3 : r2 3 = x := by simp [r2, r1]
  have hr2_4 : r2 4 = [] := by simp [r2, r1, rInit]
  have ht04 := exec_transfer (k := 4) 0 4 (by decide) r2
  let r3 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r2 0 []) 4 ((r2 0).reverse ++ r2 4)
  have ht31 := exec_transfer (k := 4) 3 1 (by decide) r3
  let r4 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r3 3 []) 1 ((r3 3).reverse ++ r3 1)
  have ht10 := exec_transfer (k := 4) 1 0 (by decide) r4
  let r5 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r4 1 []) 0 ((r4 1).reverse ++ r4 0)
  have hr5_0 : r5 0 = x := by simp [r5, r4, r3, hr2_1, hr2_3]
  have hr5_1 : r5 1 = [] := by simp [r5]
  have hr5_2 : r5 2 = [] := by simp [r5, r4, r3, hr2_2]
  have hr5_4 : r5 4 = (f x).reverse := by simp [r5, r4, r3, hr2_0, hr2_4]
  obtain ⟨tg, tapeG, htg, hrung, hog⟩ := hMg x
  obtain ⟨t2, ht2, he2⟩ := exec_embedded_normalized hk Mg tg x tapeG hrung r5 hr5_0 hr5_1 hr5_2
  let r6 : Registers 4 := fun j =>
    if j.val = 0 then tapeG.output else if j.val = 1 then [] else if j.val = 2 then [] else r5 j
  have hr6_0 : r6 0 = g x := hog
  have hr6_4 : r6 4 = (f x).reverse := hr5_4
  have ht40 := exec_transfer (k := 4) 4 0 (by decide) r6
  have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 (exec_seq _ _ ht04
    (exec_seq _ _ ht31 (exec_seq _ _ ht10 (exec_seq _ _ he2 ht40)))))
  refine ⟨_, _, ?_, hfull, ?_⟩
  · have hri0 : (rInit 0).length = x.length := rfl
    have hri3 : (rInit 3).length = 0 := rfl
    have ha : (r2 0).length = (f x).length := by rw [hr2_0]
    have hb : (r3 3).length = x.length := by simp [r3, hr2_3]
    have hc : (r4 1).length = x.length := by simp [r4, r3, hr2_1, hr2_3]
    have hd : (r6 4).length = (f x).length := by simp [hr6_4]
    simp only [hri0, hri3, ha, hb, hc, hd, bound]
    omega
  · simp [hr6_4, hr6_0]

theorem polyTime_pair_fun {f g : Word → Word}
    (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => pair (f x) (g x)) := by
  have hd := _root_.Complexity.polyTime_comp polyTime_dbl hf
  have hs := _root_.Complexity.polyTime_comp (polyTime_cons true) (_root_.Complexity.polyTime_comp (polyTime_cons false) hg)
  exact _root_.Complexity.polyTime_congr (fun x => by simp [pair, sep]) (polyTime_append hd hs)

/-- Bounded iteration of a `_root_.Complexity.PolyTime` step function `count x` times, starting at `init x`. -/
theorem polyTime_boundedLoop {init step : Word → Word} {count : Word → ℕ} {B : ℕ → ℕ}
    (hinit : _root_.Complexity.PolyTime init)
    (hstep : _root_.Complexity.PolyTime step)
    (hcount : _root_.Complexity.PolyTime (fun x => List.replicate (count x) true))
    (hB : _root_.Complexity.PolynomialBound B)
    (hlen : ∀ x i, i ≤ count x → ((step^[i]) (init x)).length ≤ B x.length) :
    _root_.Complexity.PolyTime (fun x => (step^[count x]) (init x)) := by
  obtain ⟨Mi, ci, ki, hMi⟩ := hinit
  obtain ⟨Ms, cs, ks, hMs⟩ := hstep
  obtain ⟨Mc, cc, kc, hMc⟩ := hcount
  let hk : 2 ≤ 4 := by decide
  let prepCount : Program 4 _ :=
    seq (copy (k := 4) 0 3 1)
    (seq (embed hk (_root_.Complexity.TapeToStacks.normalized Mi))
    (seq (transfer 0 4)
    (seq (transfer 3 1)
    (seq (transfer 1 0)
    (seq (embed hk (_root_.Complexity.TapeToStacks.normalized Mc))
    (seq (transfer 0 3)
         (transfer 4 0)))))))
  let loopProg := whileCounter (k := 4) 3 (embed hk (_root_.Complexity.TapeToStacks.normalized Ms))
  let prog := seq prepCount loopProg
  let encPrep := copyMapEncoding.sum ((_root_.Complexity.TapeToStacks.normalEncoding Mi).sum
    ((Encoding.fin 3).sum ((Encoding.fin 3).sum ((Encoding.fin 3).sum
    ((_root_.Complexity.TapeToStacks.normalEncoding Mc).sum ((Encoding.fin 3).sum (Encoding.fin 3)))))))
  let encLoop := Encoding.bool.sum (_root_.Complexity.TapeToStacks.normalEncoding Ms)
  let enc := encPrep.sum encLoop
  let outLenC := fun n => n + 2 * _root_.Complexity.powerBound cc kc n
  let stepCost := fun n => 18 * (B n + _root_.Complexity.powerBound cs ks (B n) + 2)
  let prepBound := fun n =>
    (6 * n + 6) + (18 * (n + _root_.Complexity.powerBound ci ki n + 2) +
      ((2 * B n + 2) + ((2 * n + 2) + ((2 * n + 2) +
      (18 * (n + _root_.Complexity.powerBound cc kc n + 2) + ((2 * outLenC n + 2) +
      (2 * B n + 2)))))))
  let bound : Nat → Nat := fun n => prepBound n + (outLenC n * (stepCost n + 1) + 2)
  have hbound : _root_.Complexity.PolynomialBound bound := by
    have hpi := _root_.Complexity.PolynomialBound.power ci ki
    have hpc := _root_.Complexity.PolynomialBound.power cc kc
    have hoC : _root_.Complexity.PolynomialBound outLenC :=
      _root_.Complexity.PolynomialBound.identity.add ((_root_.Complexity.PolynomialBound.constant 2).mul hpc)
    have hpsB : _root_.Complexity.PolynomialBound (fun n => _root_.Complexity.powerBound cs ks (B n)) :=
      (_root_.Complexity.PolynomialBound.power cs ks).comp hB
    have hsc : _root_.Complexity.PolynomialBound stepCost :=
      (_root_.Complexity.PolynomialBound.constant 18).mul ((hB.add hpsB).add (_root_.Complexity.PolynomialBound.constant 2))
    have bB : _root_.Complexity.PolynomialBound (fun n => 2 * B n + 2) :=
      ((_root_.Complexity.PolynomialBound.constant 2).mul hB).add (_root_.Complexity.PolynomialBound.constant 2)
    have b2n : _root_.Complexity.PolynomialBound (fun n => 2 * n + 2) :=
      ((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)
    have bPrep : _root_.Complexity.PolynomialBound prepBound :=
      (((_root_.Complexity.PolynomialBound.constant 6).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 6)).add
        (((_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpi).add (_root_.Complexity.PolynomialBound.constant 2))).add
        (bB.add (b2n.add (b2n.add
        (((_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpc).add (_root_.Complexity.PolynomialBound.constant 2))).add
        ((((_root_.Complexity.PolynomialBound.constant 2).mul hoC).add (_root_.Complexity.PolynomialBound.constant 2)).add bB))))))
    exact bPrep.add ((hoC.mul (hsc.add (_root_.Complexity.PolynomialBound.constant 1))).add (_root_.Complexity.PolynomialBound.constant 2))
  refine polyTime_of_program prog enc bound hbound ?_
  intro x
  let rInit : Registers 4 := fun j => if j = 0 then x else []
  have hcopy := exec_copy (k := 4) 0 3 1 (by decide) (by decide) (by decide) rInit rfl
  let r1 := _root_.Complexity.StackMachine.set rInit 3 x
  obtain ⟨ti, tapeI, hti, hruni, hoi⟩ := hMi x
  obtain ⟨t1, ht1, he1⟩ := exec_embedded_normalized hk Mi ti x tapeI hruni r1 rfl
    (by simp [r1, rInit]) (by simp [r1, rInit])
  let r2 : Registers 4 := fun j =>
    if j.val = 0 then tapeI.output else if j.val = 1 then [] else if j.val = 2 then [] else r1 j
  have hr2_0 : r2 0 = init x := hoi
  have hr2_1 : r2 1 = [] := rfl
  have hr2_2 : r2 2 = [] := rfl
  have hr2_3 : r2 3 = x := by simp [r2, r1]
  have hr2_4 : r2 4 = [] := by simp [r2, r1, rInit]
  have ht04 := exec_transfer (k := 4) 0 4 (by decide) r2
  let r3 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r2 0 []) 4 ((r2 0).reverse ++ r2 4)
  have ht31 := exec_transfer (k := 4) 3 1 (by decide) r3
  let r4 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r3 3 []) 1 ((r3 3).reverse ++ r3 1)
  have ht10 := exec_transfer (k := 4) 1 0 (by decide) r4
  let r5 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r4 1 []) 0 ((r4 1).reverse ++ r4 0)
  have hr5_0 : r5 0 = x := by simp [r5, r4, r3, hr2_1, hr2_3]
  have hr5_1 : r5 1 = [] := by simp [r5]
  have hr5_2 : r5 2 = [] := by simp [r5, r4, r3, hr2_2]
  have hr5_3 : r5 3 = [] := by simp [r5, r4, r3]
  have hr5_4 : r5 4 = (init x).reverse := by simp [r5, r4, r3, hr2_0, hr2_4]
  obtain ⟨tc, tapeC, htc, hrunc, hoc⟩ := hMc x
  have hcount_le : count x ≤ outLenC x.length := by
    have h1 := _root_.Complexity.runInput_output_length_le Mc tc x (true, tapeC) hrunc
    simp only at h1
    rw [hoc] at h1
    simpa [outLenC] using h1.trans (by omega)
  obtain ⟨t2, ht2, he2⟩ := exec_embedded_normalized hk Mc tc x tapeC hrunc r5 hr5_0 hr5_1 hr5_2
  let r6 : Registers 4 := fun j =>
    if j.val = 0 then tapeC.output else if j.val = 1 then [] else if j.val = 2 then [] else r5 j
  have hr6_0 : r6 0 = List.replicate (count x) true := hoc
  have hr6_1 : r6 1 = [] := rfl
  have hr6_2 : r6 2 = [] := rfl
  have hr6_3 : r6 3 = [] := hr5_3
  have hr6_4 : r6 4 = (init x).reverse := hr5_4
  have ht03 := exec_transfer (k := 4) 0 3 (by decide) r6
  let r7 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r6 0 []) 3 ((r6 0).reverse ++ r6 3)
  have ht40 := exec_transfer (k := 4) 4 0 (by decide) r7
  let r8 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r7 4 []) 0 ((r7 4).reverse ++ r7 0)
  have hr8_eq : r8 = fun j : Fin 5 =>
      if j = 0 then init x else if j = 3 then List.replicate (count x) true else [] := by
    funext j
    fin_cases j <;> simp [r8, r7, hr6_0, hr6_1, hr6_2, hr6_3, hr6_4]
  have hprep_exec := exec_seq _ _ hcopy (exec_seq _ _ he1 (exec_seq _ _ ht04
    (exec_seq _ _ ht31 (exec_seq _ _ ht10 (exec_seq _ _ he2
    (exec_seq _ _ ht03 ht40))))))
  have hinit_len : (init x).length ≤ B x.length := by simpa using hlen x 0 (Nat.zero_le _)
  have hprep_cost : (rInit 3).length + 5 * (rInit 0).length + 6 +
      (t1 + (2 * (r2 0).length + 2 + (2 * (r3 3).length + 2 + (2 * (r4 1).length + 2 +
      (t2 + (2 * (r6 0).length + 2 + (2 * (r7 4).length + 2))))))) ≤
      prepBound x.length := by
    have e0 : (rInit 0).length = x.length := rfl
    have e0' : (rInit 3).length = 0 := rfl
    have e1 : (r2 0).length = (init x).length := by rw [hr2_0]
    have e2 : (r3 3).length = x.length := by simp [r3, hr2_3]
    have e3 : (r4 1).length = x.length := by simp [r4, r3, hr2_1, hr2_3]
    have e4 : (r6 0).length = count x := by rw [hr6_0, List.length_replicate]
    have e5 : (r7 4).length = (init x).length := by simp [r7, hr6_4]
    rw [e0, e0', e1, e2, e3, e4, e5]
    dsimp only [prepBound]
    omega
  have hloop_exec : ∀ (n : ℕ) (w0 : Word),
      n ≤ count x → w0 = (step^[count x - n]) (init x) →
      ∃ t out, t ≤ n * (stepCost x.length + 1) + 2 ∧
        Exec loopProg (.inl false)
          (fun j : Fin 5 => if j = 0 then w0 else if j = 3 then List.replicate n true else [])
          t (true, out) ∧
        out 0 = (step^[count x]) (init x) := by
    intro n
    induction n with
    | zero =>
      intro w0 _ hw0
      let rZ : Registers 4 := fun j => if j = 0 then w0 else if j = 3 then [] else []
      refine ⟨2, rZ, by simp, exec_whileCounter_done 3 _ rZ rfl, ?_⟩
      simpa [rZ] using hw0
    | succ n ih =>
      intro w0 hn hw0
      let rS : Registers 4 := fun j => if j = 0 then w0 else if j = 3 then List.replicate (n + 1) true else []
      let rS' := _root_.Complexity.StackMachine.set rS 3 (List.replicate n true)
      have hrS'_eq : rS' = fun j : Fin 5 => if j = 0 then w0 else if j = 3 then List.replicate n true else [] := by
        funext j; fin_cases j <;> simp [rS', rS, _root_.Complexity.StackMachine.set]
      have hw0_len : w0.length ≤ B x.length := by rw [hw0]; exact hlen x (count x - (n + 1)) (Nat.sub_le _ _)
      obtain ⟨ts, tapeS, hts, hruns, hos⟩ := hMs w0
      obtain ⟨t_step, ht_step, he_step⟩ := exec_embedded_normalized hk Ms ts w0 tapeS hruns rS'
        (by rw [hrS'_eq]; rfl) (by rw [hrS'_eq]; rfl) (by rw [hrS'_eq]; rfl)
      have hrS_next : (fun j : Fin 5 =>
            if j.val = 0 then tapeS.output else if j.val = 1 then [] else if j.val = 2 then [] else rS' j) =
          fun j : Fin 5 => if j = 0 then step w0 else if j = 3 then List.replicate n true else [] := by
        funext j; fin_cases j <;> simp [hrS'_eq, hos]
      rw [hrS_next] at he_step
      have hstep_eq : step w0 = (step^[count x - n]) (init x) := by
        rw [hw0, ← Function.iterate_succ_apply' step (count x - (n + 1))]
        congr 1
        omega
      obtain ⟨t_rest, out, ht_rest, he_rest, ho_rest⟩ := ih (step w0) (by omega) hstep_eq
      have he_all := exec_whileCounter_next 3 (embed hk (_root_.Complexity.TapeToStacks.normalized Ms))
        (r := rS) (b := true) (tail := List.replicate n true)
        (by simp [rS, List.replicate_succ]) he_step he_rest
      have hts_le : ts ≤ _root_.Complexity.powerBound cs ks (B x.length) :=
        hts.trans (_root_.Complexity.powerBound_mono cs ks hw0_len)
      refine ⟨t_step + t_rest + 1, out, ?_, he_all, ho_rest⟩
      dsimp only [stepCost] at ht_rest ⊢
      rw [Nat.succ_mul]
      omega
  obtain ⟨tLoop, outLoop, htLoop, heLoop, hoLoop⟩ := hloop_exec (count x) (init x) le_rfl (by simp)
  rw [← hr8_eq] at heLoop
  have hfull := exec_seq _ _ hprep_exec heLoop
  refine ⟨_, outLoop, ?_, hfull, hoLoop⟩
  have hm : count x * (stepCost x.length + 1) ≤ outLenC x.length * (stepCost x.length + 1) :=
    Nat.mul_le_mul_right _ hcount_le
  dsimp only [bound]
  omega

/-! ### `unpair`, `fst`, `snd`, `isPair`, and `wordEq` -/

/-- Stack program implementing `SLC.Complexity.unpair` on `r 0`:
on success, halts `true` with `r 0 = y`, `r 1 = x.reverse ++ r 1`, `r 2 = 1^|x| ++ r 2`;
on failure, halts `false`. -/
def unpairProg : Program 2 (Fin 8) where
  start := 0
  code := fun q =>
    if q = 0 then .pop 0 1 2 4
    else if q = 1 then .halt false
    else if q = 2 then .pop 0 1 3 1
    else if q = 3 then .push 1 false 6
    else if q = 4 then .pop 0 1 7 5
    else if q = 5 then .push 1 true 6
    else if q = 6 then .push 2 true 0
    else .halt true

private theorem exec_unpairProg_aux (n : Nat) :
    ∀ (w acc ones : Word), w.length ≤ n →
      ∃ t b out, t ≤ 2 * w.length + 3 ∧
        Exec unpairProg 0 (fun j : Fin 3 => if j = 0 then w else if j = 1 then acc else ones) t (b, out) ∧
        (match unpair w with
         | some (x, y) => b = true ∧ out 0 = y ∧ out 1 = x.reverse ++ acc ∧
             out 2 = List.replicate x.length true ++ ones
         | none => b = false) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w acc ones hlen
    let r : Registers 2 := fun j => if j = 0 then w else if j = 1 then acc else ones
    rcases w with _ | ⟨b1, _ | ⟨b2, rest⟩⟩
    · refine ⟨2, false, _root_.Complexity.StackMachine.set r 0 [], by simp, ?_, by simp [unpair]⟩
      exact Exec.next (q' := 1) (r' := _root_.Complexity.StackMachine.set r 0 [])
        (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
        (.halt (by simp [_root_.Complexity.StackProgram.step, unpairProg]))
    · cases b1
      · refine ⟨3, false, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 []) 0 [], by simp, ?_, by simp [unpair]⟩
        exact Exec.next (q' := 2) (r' := _root_.Complexity.StackMachine.set r 0 [])
          (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
          (Exec.next (q' := 1) (r' := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 []) 0 [])
            (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
            (.halt (by simp [_root_.Complexity.StackProgram.step, unpairProg])))
      · refine ⟨3, false, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 []) 0 [], by simp, ?_, by simp [unpair]⟩
        exact Exec.next (q' := 4) (r' := _root_.Complexity.StackMachine.set r 0 [])
          (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
          (Exec.next (q' := 1) (r' := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 []) 0 [])
            (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
            (.halt (by simp [_root_.Complexity.StackProgram.step, unpairProg])))
    · cases b1 <;> cases b2
      · have hsub : rest.length < n := by simp at hlen; omega
        obtain ⟨t, b, out, ht, he, hspec⟩ := ih rest.length hsub rest (false :: acc) (true :: ones) le_rfl
        have hstep0 : _root_.Complexity.StackProgram.step unpairProg 0 r = .inr (2, _root_.Complexity.StackMachine.set r 0 (false :: rest)) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch]
        have hstep2 : _root_.Complexity.StackProgram.step unpairProg 2 (_root_.Complexity.StackMachine.set r 0 (false :: rest)) = .inr (3, _root_.Complexity.StackMachine.set r 0 rest) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch]
        have hstep3 : _root_.Complexity.StackProgram.step unpairProg 3 (_root_.Complexity.StackMachine.set r 0 rest) =
            .inr (6, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 (false :: acc)) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r]
        have hstep6 : _root_.Complexity.StackProgram.step unpairProg 6 (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 (false :: acc)) =
            .inr (0, fun j : Fin 3 => if j = 0 then rest else if j = 1 then false :: acc else true :: ones) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg]
          funext j; fin_cases j <;> simp [r]
        have he' := Exec.next hstep0 (Exec.next hstep2 (Exec.next hstep3 (Exec.next hstep6 he)))
        refine ⟨t + 4, b, out, by simp; omega, he', ?_⟩
        cases hu : unpair rest with
        | none =>
          simp only [hu] at hspec
          simp [unpair, hu, hspec]
        | some p =>
          rcases p with ⟨x, y⟩
          simp only [hu] at hspec
          simp [unpair, hu, hspec, List.reverse_cons, List.append_assoc, List.replicate_succ']
      · refine ⟨3, false, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 (true :: rest)) 0 rest, by simp, ?_, by simp [unpair]⟩
        exact Exec.next (q' := 2) (r' := _root_.Complexity.StackMachine.set r 0 (true :: rest))
          (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
          (Exec.next (q' := 1) (r' := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 (true :: rest)) 0 rest)
            (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch])
            (.halt (by simp [_root_.Complexity.StackProgram.step, unpairProg])))
      · let r1 := _root_.Complexity.StackMachine.set r 0 (false :: rest)
        let r2 := _root_.Complexity.StackMachine.set r1 0 rest
        have hr2 : r2 = fun j : Fin 3 => if j = 0 then rest else if j = 1 then acc else ones := by
          funext j; fin_cases j <;> simp [r2, r1, r, _root_.Complexity.StackMachine.set]
        refine ⟨3, true, r2, by simp, ?_, ?_⟩
        · exact Exec.next (q' := 4) (r' := r1)
            (by simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch, r1])
            (Exec.next (q' := 7) (r' := r2)
              (by simp [_root_.Complexity.StackProgram.step, unpairProg, r1, branch, r2])
              (.halt (by simp [_root_.Complexity.StackProgram.step, unpairProg])))
        · simp [unpair, hr2]
      · have hsub : rest.length < n := by simp at hlen; omega
        obtain ⟨t, b, out, ht, he, hspec⟩ := ih rest.length hsub rest (true :: acc) (true :: ones) le_rfl
        have hstep0 : _root_.Complexity.StackProgram.step unpairProg 0 r = .inr (4, _root_.Complexity.StackMachine.set r 0 (true :: rest)) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch]
        have hstep4 : _root_.Complexity.StackProgram.step unpairProg 4 (_root_.Complexity.StackMachine.set r 0 (true :: rest)) = .inr (5, _root_.Complexity.StackMachine.set r 0 rest) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r, branch]
        have hstep5 : _root_.Complexity.StackProgram.step unpairProg 5 (_root_.Complexity.StackMachine.set r 0 rest) =
            .inr (6, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 (true :: acc)) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg, r]
        have hstep6 : _root_.Complexity.StackProgram.step unpairProg 6 (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 (true :: acc)) =
            .inr (0, fun j : Fin 3 => if j = 0 then rest else if j = 1 then true :: acc else true :: ones) := by
          simp [_root_.Complexity.StackProgram.step, unpairProg]
          funext j; fin_cases j <;> simp [r]
        have he' := Exec.next hstep0 (Exec.next hstep4 (Exec.next hstep5 (Exec.next hstep6 he)))
        refine ⟨t + 4, b, out, by simp; omega, he', ?_⟩
        cases hu : unpair rest with
        | none =>
          simp only [hu] at hspec
          simp [unpair, hu, hspec]
        | some p =>
          rcases p with ⟨x, y⟩
          simp only [hu] at hspec
          simp [unpair, hu, hspec, List.reverse_cons, List.append_assoc, List.replicate_succ']

theorem exec_unpairProg (w : Word) :
    ∃ t b out, t ≤ 2 * w.length + 3 ∧
      Exec unpairProg 0 (fun j : Fin 3 => if j = 0 then w else []) t (b, out) ∧
      (match unpair w with
       | some (x, y) => b = true ∧ out 0 = y ∧ out 1 = x.reverse ∧
           out 2 = List.replicate x.length true
       | none => b = false) := by
  have h := exec_unpairProg_aux w.length w [] [] le_rfl
  simpa using h

private def unpairProgEnc : Encoding (Fin 8) := Encoding.fin 7

/-- Second projection of `SLC.Complexity.unpair`, returning `[]` on malformed words. -/
def sndWord (z : Word) : Word :=
  (unpair z).elim [] Prod.snd

@[simp] theorem sndWord_pair (x y : Word) : sndWord (pair x y) = y := by
  simp [sndWord]

theorem polyTime_fst : _root_.Complexity.PolyTime SLC.Complexity.fst := by
  let onOk : Program 2 (Sum Bool (Fin 4)) := seq (clear 0) (transfer 1 0)
  let prog := ifte unpairProg onOk (clear 0)
  let enc := ifteEncoding unpairProgEnc (Encoding.bool.sum (Encoding.fin 3)) Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 8 1) (_root_.Complexity.PolynomialBound.power 8 1) ?_
  intro w
  obtain ⟨t, b, out, ht, he, hspec⟩ := exec_unpairProg w
  cases hu : unpair w with
  | none =>
    simp only [hu] at hspec
    subst b
    have hc := exec_clear (k := 2) 0 out
    have hlen : (out 0).length ≤ w.length + t := by
      have hr := _root_.Complexity.StackMachine.run_length_le (compile unpairProg unpairProgEnc) t
        ⟨unpairProgEnc.encode 0, fun j : Fin 3 => if j = 0 then w else []⟩ (false, out)
        (compile_exec unpairProgEnc he) w.length (fun k => by by_cases hk : k = 0 <;> simp [hk]) 0
      simpa using hr
    refine ⟨_, _, ?_, exec_ifte_false unpairProg onOk (clear 0) he hc, ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp [SLC.Complexity.fst, hu]
  | some p =>
    rcases p with ⟨x, y⟩
    simp only [hu] at hspec
    obtain ⟨rfl, h0, h1, _⟩ := hspec
    have hcl := exec_clear (k := 2) 0 out
    have htr := exec_transfer (k := 2) 1 0 (by decide) (_root_.Complexity.StackMachine.set out 0 [])
    have hok := exec_seq (clear 0) (transfer 1 0) hcl htr
    have hlen_xy : 2 * x.length + 2 + y.length = w.length := by
      have hp := pair_of_unpair hu
      rw [hp, length_pair]
    refine ⟨_, _, ?_, exec_ifte_true unpairProg onOk (clear 0) he hok, ?_⟩
    · simp [h0, h1, _root_.Complexity.powerBound_eq]; omega
    · simp [SLC.Complexity.fst, hu, h1]

theorem polyTime_snd : _root_.Complexity.PolyTime sndWord := by
  let prog := ifte unpairProg (stop 2 true) (clear 0)
  let enc := ifteEncoding unpairProgEnc Encoding.unit Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 8 1) (_root_.Complexity.PolynomialBound.power 8 1) ?_
  intro w
  obtain ⟨t, b, out, ht, he, hspec⟩ := exec_unpairProg w
  cases hu : unpair w with
  | none =>
    simp only [hu] at hspec
    subst b
    have hc := exec_clear (k := 2) 0 out
    have hlen : (out 0).length ≤ w.length + t := by
      have hr := _root_.Complexity.StackMachine.run_length_le (compile unpairProg unpairProgEnc) t
        ⟨unpairProgEnc.encode 0, fun j : Fin 3 => if j = 0 then w else []⟩ (false, out)
        (compile_exec unpairProgEnc he) w.length (fun k => by by_cases hk : k = 0 <;> simp [hk]) 0
      simpa using hr
    refine ⟨_, _, ?_, exec_ifte_false unpairProg (stop 2 true) (clear 0) he hc, ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp [sndWord, hu]
  | some p =>
    rcases p with ⟨x, y⟩
    simp only [hu] at hspec
    obtain ⟨rfl, h0, _, _⟩ := hspec
    refine ⟨_, _, ?_, exec_ifte_true unpairProg (stop 2 true) (clear 0) he (exec_stop 2 true out), ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp [sndWord, hu, h0]

theorem polyTime_isPair :
    _root_.Complexity.PolyTime (fun z : Word => if (unpair z).isSome then [true] else []) := by
  let onOk := seq (clear (k := 2) 0) (push 0 true)
  let prog := ifte unpairProg onOk (clear 0)
  let enc := ifteEncoding unpairProgEnc (Encoding.bool.sum Encoding.bool) Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 10 1) (_root_.Complexity.PolynomialBound.power 10 1) ?_
  intro w
  obtain ⟨t, b, out, ht, he, hspec⟩ := exec_unpairProg w
  have hlen : (out 0).length ≤ w.length + t := by
    have hr := _root_.Complexity.StackMachine.run_length_le (compile unpairProg unpairProgEnc) t
      ⟨unpairProgEnc.encode 0, fun j : Fin 3 => if j = 0 then w else []⟩ (b, out)
      (compile_exec unpairProgEnc he) w.length (fun k => by by_cases hk : k = 0 <;> simp [hk]) 0
    simpa using hr
  cases hu : unpair w with
  | none =>
    simp only [hu] at hspec
    subst b
    have hc := exec_clear (k := 2) 0 out
    refine ⟨_, _, ?_, exec_ifte_false unpairProg onOk (clear 0) he hc, ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp [hu]
  | some p =>
    rcases p with ⟨x, y⟩
    simp only [hu] at hspec
    obtain ⟨rfl, _, _, _⟩ := hspec
    have hok := exec_seq (clear (k := 2) 0) (push 0 true) (exec_clear 0 out) (exec_push 0 true _)
    refine ⟨_, _, ?_, exec_ifte_true unpairProg onOk (clear 0) he hok, ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp [hu]

/-- Helper: `_root_.Complexity.PolyTime` bitwise equality via `boundedLoop`. -/
theorem polyTime_wordEq {f g : Word → Word} (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => if f x == g x then [true] else []) := by
  let bitEq (u v : Word → Word) : Word → Word := fun x =>
    if !(u x).isEmpty then
      if !(v x).isEmpty then [true] else []
    else
      if !(v x).isEmpty then [] else [true]
  let isBitEq : Word → Word := fun st =>
    let u := fst (sndWord st)
    let v := sndWord (sndWord st)
    if !(u.isEmpty) then
      if !(v.isEmpty) then
        bitEq (fun s => match fst (sndWord s) with | true :: _ => [true] | _ => [])
              (fun s => match sndWord (sndWord s) with | true :: _ => [true] | _ => []) st
      else []
    else []
  let step : Word → Word := fun st =>
    let ok := fst st
    let uv := sndWord st
    let u := fst uv
    let v := sndWord uv
    if !ok.isEmpty then
      if !u.isEmpty then
        if !v.isEmpty then
          if !(isBitEq st).isEmpty then
            pair [true] (pair u.tail v.tail)
          else pair [] (pair [] [])
        else pair [] (pair [] [])
      else
        if !v.isEmpty then pair [] (pair [] [])
        else pair [true] (pair [] [])
    else pair [] (pair [] [])
  let init : Word → Word := fun x => pair [true] (pair (f x) (g x))
  let count : Word → ℕ := fun x => (f x).length + 1
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun (polyTime_const [true]) (polyTime_pair_fun hf hg)
  have hcount : _root_.Complexity.PolyTime (fun x => List.replicate (count x) true) :=
    _root_.Complexity.polyTime_comp (polyTime_cons true) (_root_.Complexity.polyTime_comp polyTime_unaryLen hf)
  have h_u : _root_.Complexity.PolyTime (fun s => fst (sndWord s)) :=
    _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have h_v : _root_.Complexity.PolyTime (fun s => sndWord (sndWord s)) :=
    _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have h_hu : _root_.Complexity.PolyTime (fun s => match fst (sndWord s) with | true :: _ => [true] | _ => []) :=
    _root_.Complexity.polyTime_comp polyTime_headIsTrue h_u
  have h_hv : _root_.Complexity.PolyTime (fun s => match sndWord (sndWord s) with | true :: _ => [true] | _ => []) :=
    _root_.Complexity.polyTime_comp polyTime_headIsTrue h_v
  have h_bitEq : _root_.Complexity.PolyTime isBitEq := by
    have hbu := polyTime_ite h_hu
      (polyTime_ite h_hv (polyTime_const [true]) (polyTime_const []))
      (polyTime_ite h_hv (polyTime_const []) (polyTime_const [true]))
    exact polyTime_ite h_u (polyTime_ite h_v hbu (polyTime_const [])) (polyTime_const [])
  have hstep : _root_.Complexity.PolyTime step := by
    have hnext := polyTime_pair_fun (polyTime_const [true])
      (polyTime_pair_fun (_root_.Complexity.polyTime_comp polyTime_tail h_u) (_root_.Complexity.polyTime_comp polyTime_tail h_v))
    have hfail := polyTime_const (pair [] (pair [] []))
    have hdone := polyTime_const (pair [true] (pair [] []))
    exact polyTime_ite polyTime_fst
      (polyTime_ite h_u
        (polyTime_ite h_v
          (polyTime_ite h_bitEq hnext hfail)
          hfail)
        (polyTime_ite h_v hfail hdone))
      hfail
  obtain ⟨cf, kf, hlf⟩ := _root_.Complexity.polyTime_output_length hf
  obtain ⟨cg, kg, hlg⟩ := _root_.Complexity.polyTime_output_length hg
  let B : Nat → Nat := fun n => 2 * _root_.Complexity.powerBound cf kf n + _root_.Complexity.powerBound cg kg n + 10
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power cf kf)).add
      (_root_.Complexity.PolynomialBound.power cg kg)).add (_root_.Complexity.PolynomialBound.constant 10)
  have hstep_spec : ∀ ok u v : Word,
      step (pair ok (pair u v)) =
        if !ok.isEmpty then
          match u, v with
          | b :: us, c :: vs =>
            if b = c then pair [true] (pair us vs) else pair [] (pair [] [])
          | [], [] => pair [true] (pair [] [])
          | _, _ => pair [] (pair [] [])
        else pair [] (pair [] []) := by
    intro ok u v
    dsimp only [step, isBitEq, bitEq]
    simp only [fst_pair, sndWord_pair]
    cases ok with
    | nil => simp
    | cons _ _ =>
      cases u with
      | nil => cases v <;> simp
      | cons b us =>
        cases v with
        | nil => simp
        | cons c vs => cases b <;> cases c <;> simp
  have hiter_spec : ∀ (u v : Word) (i : ℕ),
      (step^[i]) (pair [true] (pair u v)) =
        if i ≤ u.length ∧ i ≤ v.length ∧ u.take i = v.take i then
          pair [true] (pair (u.drop i) (v.drop i))
        else if u = v ∧ u.length < i then
          pair [true] (pair [] [])
        else
          pair [] (pair [] []) := by
    intro u v i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases h1 : i ≤ u.length ∧ i ≤ v.length ∧ u.take i = v.take i
      · rw [if_pos h1, hstep_spec]
        obtain ⟨hiu, hiv, htake⟩ := h1
        rcases Nat.eq_or_lt_of_le hiu with hu_eq | hu_lt <;>
          rcases Nat.eq_or_lt_of_le hiv with hv_eq | hv_lt
        · have hud : u.drop i = [] := List.drop_eq_nil_of_le (by omega)
          have hvd : v.drop i = [] := List.drop_eq_nil_of_le (by omega)
          have huv : u = v := by
            have hu1 : u.take i = u := List.take_of_length_le (le_of_eq hu_eq.symm)
            have hv1 : v.take i = v := List.take_of_length_le (le_of_eq hv_eq.symm)
            rw [← hu1, ← hv1, htake]
          have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := by omega
          have h2' : u = v ∧ u.length < i + 1 := ⟨huv, by omega⟩
          rw [hud, hvd, if_neg h1', if_pos h2']
          simp
        · have hud : u.drop i = [] := List.drop_eq_nil_of_le (by omega)
          have hvd : v.drop i = v[i] :: v.drop (i + 1) := List.drop_eq_getElem_cons hv_lt
          have hne : u ≠ v := fun h => by subst h; omega
          have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := by omega
          have h2' : ¬ (u = v ∧ u.length < i + 1) := fun h => hne h.1
          rw [hud, hvd, if_neg h1', if_neg h2']
          simp
        · have hud : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hu_lt
          have hvd : v.drop i = [] := List.drop_eq_nil_of_le (by omega)
          have hne : u ≠ v := fun h => by subst h; omega
          have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := by omega
          have h2' : ¬ (u = v ∧ u.length < i + 1) := fun h => hne h.1
          rw [hud, hvd, if_neg h1', if_neg h2']
          simp
        · have hud : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hu_lt
          have hvd : v.drop i = v[i] :: v.drop (i + 1) := List.drop_eq_getElem_cons hv_lt
          rw [hud, hvd]
          have htake_succ : u.take (i + 1) = v.take (i + 1) ↔ u[i] = v[i] := by
            constructor
            · intro h
              have := congrArg (fun l : Word => l[i]?) h
              simpa [List.getElem?_take, hu_lt, hv_lt] using this
            · intro h
              apply List.ext_getElem (by simp; omega)
              intro k hk1 hk2
              simp only [List.getElem_take]
              have hk_lt : k < i + 1 := Nat.lt_of_lt_of_le hk1 (List.length_take_le _ _)
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk_lt) with hk | rfl
              · have := congrArg (fun l : Word => l[k]?) htake
                simpa [List.getElem?_take, hk, Nat.lt_of_lt_of_le hk hiu, Nat.lt_of_lt_of_le hk hiv] using this
              · exact h
          by_cases helem : u[i] = v[i]
          · have h1' : i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1) :=
              ⟨hu_lt, hv_lt, htake_succ.mpr helem⟩
            rw [if_pos h1']
            simp [helem]
          · have hne_take : u.take (i + 1) ≠ v.take (i + 1) := mt htake_succ.mp helem
            have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := fun h => hne_take h.2.2
            have h2' : ¬ (u = v ∧ u.length < i + 1) := by rintro ⟨rfl, _⟩; exact helem rfl
            rw [if_neg h1', if_neg h2']
            simp [helem]
      · rw [if_neg h1]
        by_cases h2 : u = v ∧ u.length < i
        · rw [if_pos h2, hstep_spec]
          have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := by omega
          have h2' : u = v ∧ u.length < i + 1 := ⟨h2.1, by omega⟩
          rw [if_neg h1', if_pos h2']
          simp
        · rw [if_neg h2, hstep_spec]
          have h1' : ¬ (i + 1 ≤ u.length ∧ i + 1 ≤ v.length ∧ u.take (i + 1) = v.take (i + 1)) := by
            rintro ⟨hiu', hiv', htake'⟩
            apply h1
            refine ⟨by omega, by omega, ?_⟩
            have hcon := congrArg (List.take i) htake'
            simpa [List.take_take, Nat.min_eq_left (Nat.le_succ i)] using hcon
          have h2' : ¬ (u = v ∧ u.length < i + 1) := by
            rintro ⟨rfl, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq'
            · exact h2 ⟨rfl, hlt'⟩
            · exact h1 ⟨by omega, by omega, rfl⟩
          rw [if_neg h1', if_neg h2']
          simp
  have hlen : ∀ x i, i ≤ count x → ((step^[i]) (init x)).length ≤ B x.length := by
    intro x i _
    dsimp only [init]
    rw [hiter_spec]
    have hf_le := hlf x
    have hg_le := hlg x
    split_ifs
    · simp only [length_pair, List.length_cons, List.length_nil, List.length_drop]
      dsimp only [B]; omega
    · simp [length_pair, B]
    · simp [length_pair, B]
  have hloop := polyTime_boundedLoop hinit hstep hcount hB hlen
  refine _root_.Complexity.polyTime_congr (fun x => ?_) (_root_.Complexity.polyTime_comp polyTime_fst hloop)
  dsimp only [init, count]
  rw [hiter_spec]
  by_cases heq : f x = g x
  · rw [heq]
    have h1' : ¬ ((g x).length + 1 ≤ (g x).length ∧ (g x).length + 1 ≤ (g x).length ∧ (g x).take ((g x).length + 1) = (g x).take ((g x).length + 1)) := by omega
    have h2' : g x = g x ∧ (g x).length < (g x).length + 1 := ⟨rfl, by omega⟩
    rw [if_neg h1', if_pos h2', fst_pair]
    simp
  · have h1' : ¬ ((f x).length + 1 ≤ (f x).length ∧ (f x).length + 1 ≤ (g x).length ∧ (f x).take ((f x).length + 1) = (g x).take ((f x).length + 1)) := by omega
    have h2' : ¬ (f x = g x ∧ (f x).length < (f x).length + 1) := fun h => heq h.1
    rw [if_neg h1', if_neg h2', fst_pair]
    simp [heq]

/-- Unary multiplication: given `f x = unary a` and `g x = unary b`, computes `unary (a * b)`. -/
theorem polyTime_unaryMul {a b : Word → ℕ}
    (ha : _root_.Complexity.PolyTime (fun x => List.replicate (a x) true))
    (hb : _root_.Complexity.PolyTime (fun x => List.replicate (b x) true)) :
    _root_.Complexity.PolyTime (fun x => List.replicate (a x * b x) true) := by
  let init : Word → Word := fun x => pair [] (List.replicate (b x) true)
  let step : Word → Word := fun st => pair (sndWord st ++ fst st) (sndWord st)
  have hinit : _root_.Complexity.PolyTime init := polyTime_pair_fun (polyTime_const []) hb
  have hstep : _root_.Complexity.PolyTime step := polyTime_pair_fun (polyTime_append polyTime_snd polyTime_fst) polyTime_snd
  obtain ⟨ca, ka, hla⟩ := _root_.Complexity.polyTime_output_length ha
  obtain ⟨cb, kb, hlb⟩ := _root_.Complexity.polyTime_output_length hb
  let B : Nat → Nat := fun n =>
    2 * (_root_.Complexity.powerBound ca ka n * _root_.Complexity.powerBound cb kb n) + 2 + _root_.Complexity.powerBound cb kb n
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul ((_root_.Complexity.PolynomialBound.power ca ka).mul (_root_.Complexity.PolynomialBound.power cb kb))).add
      (_root_.Complexity.PolynomialBound.constant 2)).add (_root_.Complexity.PolynomialBound.power cb kb)
  have hiter : ∀ (u v : Word) (i : ℕ),
      (step^[i]) (pair [] v) = pair (List.replicate i true |> fun _ => (List.replicate i v).flatten) v := by
    intro u v i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [step, List.replicate_succ]
  have hiter' : ∀ (x : Word) (i : ℕ),
      (step^[i]) (init x) = pair (List.replicate (i * b x) true) (List.replicate (b x) true) := by
    intro x i
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      simp only [fst_pair, sndWord_pair, Nat.succ_mul]
      rw [← List.replicate_add, Nat.add_comm (b x)]
  have hlen : ∀ x i, i ≤ a x → ((step^[i]) (init x)).length ≤ B x.length := by
    intro x i hi
    rw [hiter' x i]
    have ha_le : a x ≤ _root_.Complexity.powerBound ca ka x.length := by simpa using hla x
    have hb_le : b x ≤ _root_.Complexity.powerBound cb kb x.length := by simpa using hlb x
    have hm : i * b x ≤ _root_.Complexity.powerBound ca ka x.length * _root_.Complexity.powerBound cb kb x.length :=
      Nat.mul_le_mul (hi.trans ha_le) hb_le
    simp only [length_pair, List.length_replicate, B]
    omega
  have hloop := polyTime_boundedLoop hinit hstep ha hB hlen
  refine _root_.Complexity.polyTime_congr (fun x => ?_) (_root_.Complexity.polyTime_comp polyTime_fst hloop)
  rw [hiter' x (a x), fst_pair]

/-- Unary polynomial evaluation: `fun x => unary (q.eval x.length)` is `_root_.Complexity.PolyTime`. -/
theorem polyTime_unaryPoly (q : Polynomial ℕ) :
    _root_.Complexity.PolyTime (fun x : Word => List.replicate (q.eval x.length) true) := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine _root_.Complexity.polyTime_congr (fun x => ?_) (polyTime_append ihp ihq)
    rw [Polynomial.eval_add, List.replicate_add]
  | monomial n a =>
    have hpow : ∀ k : ℕ, _root_.Complexity.PolyTime (fun x : Word => List.replicate (x.length ^ k) true) := by
      intro k
      induction k with
      | zero => simpa using polyTime_const [true]
      | succ k ih =>
        refine _root_.Complexity.polyTime_congr (fun x => ?_) (polyTime_unaryMul ih polyTime_unaryLen)
        simp [pow_succ]
    refine _root_.Complexity.polyTime_congr (fun x => ?_) (polyTime_unaryMul (polyTime_const (List.replicate a true)) (hpow n))
    simp [Polynomial.eval_monomial]

/-- Check `|r 0| ≤ |r 1|`? Actually compute `if |f x| ≤ |g x| then [true] else []` via
`_root_.Complexity.PolyTime` unary comparison: `boundedLoop` stripping 1 bit from each, or a 3-line stack program.
Here we check `|f x| ≤ |g x|` by `wordEq`? No: `boundedLoop` popping `tail` of `u` and `v`
`|f x|` times, checking `u == []`! Wait: if `u` starts as `f x` and `v` as `g x`, in each of
`|g x|` steps, if `!u.isEmpty && !v.isEmpty` we pop both; Wait: if `|u| ≤ |v|`, after `|g x|`
steps `u` is `[]`! If `|u| > |v|`, `v` empties first and `u` stays non-empty! -/
theorem polyTime_lenLe {f g : Word → Word} (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => if (f x).length ≤ (g x).length then [true] else []) := by
  let init : Word → Word := fun x => pair (f x) (g x)
  let step : Word → Word := fun st =>
    let u := fst st
    let v := sndWord st
    if !u.isEmpty then
      if !v.isEmpty then pair u.tail v.tail else pair u []
    else pair [] v
  have hinit : _root_.Complexity.PolyTime init := polyTime_pair_fun hf hg
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_ite polyTime_fst
      (polyTime_ite polyTime_snd
        (polyTime_pair_fun (_root_.Complexity.polyTime_comp polyTime_tail polyTime_fst) (_root_.Complexity.polyTime_comp polyTime_tail polyTime_snd))
        (polyTime_pair_fun polyTime_fst (polyTime_const [])))
      (polyTime_pair_fun (polyTime_const []) polyTime_snd)
  have hcount : _root_.Complexity.PolyTime (fun x => List.replicate (g x).length true) :=
    _root_.Complexity.polyTime_comp polyTime_unaryLen hg
  obtain ⟨cf, kf, hlf⟩ := _root_.Complexity.polyTime_output_length hf
  obtain ⟨cg, kg, hlg⟩ := _root_.Complexity.polyTime_output_length hg
  let B : Nat → Nat := fun n => 2 * _root_.Complexity.powerBound cf kf n + 2 + _root_.Complexity.powerBound cg kg n
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power cf kf)).add
      (_root_.Complexity.PolynomialBound.constant 2)).add (_root_.Complexity.PolynomialBound.power cg kg)
  have hstep_eq : ∀ u v : Word,
      step (pair u v) =
        if u ≠ [] ∧ v ≠ [] then pair u.tail v.tail else pair u v := by
    intro u v
    dsimp only [step]
    simp only [fst_pair, sndWord_pair]
    cases u <;> cases v <;> simp
  have hiter : ∀ (u v : Word) (i : ℕ), i ≤ v.length →
      (step^[i]) (pair u v) = pair (u.drop i) (v.drop (min i u.length)) := by
    intro u v i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hstep_eq]
      have hiv : min i u.length < v.length := lt_of_le_of_lt (Nat.min_le_left i u.length) hi
      have hvne : v.drop (min i u.length) ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      by_cases hu : i < u.length
      · have hmin : min i u.length = i := Nat.min_eq_left (Nat.le_of_lt hu)
        have hmin' : min (i + 1) u.length = i + 1 := Nat.min_eq_left hu
        have hune : u.drop i ≠ [] := by simp [List.drop_eq_nil_iff]; omega
        rw [hmin] at hvne ⊢
        rw [hmin']
        simp [hune, hvne, List.drop_drop, Nat.add_comm]
      · have hu_eq : u.drop i = [] := List.drop_eq_nil_of_le (by omega)
        have hu_eq' : u.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hmin : min i u.length = u.length := Nat.min_eq_right (by omega)
        have hmin' : min (i + 1) u.length = u.length := Nat.min_eq_right (by omega)
        rw [hu_eq, hu_eq', hmin, hmin']
        simp
  have hlen : ∀ x i, i ≤ (g x).length → ((step^[i]) (init x)).length ≤ B x.length := by
    intro x i hi
    dsimp only [init]
    rw [hiter (f x) (g x) i hi]
    have hf_le := hlf x
    have hg_le := hlg x
    simp only [length_pair, List.length_drop, B]
    omega
  have hloop := polyTime_boundedLoop hinit hstep hcount hB hlen
  refine _root_.Complexity.polyTime_congr (fun x => ?_) (_root_.Complexity.polyTime_comp polyTime_isEmpty (_root_.Complexity.polyTime_comp polyTime_fst hloop))
  dsimp only [init]
  rw [hiter (f x) (g x) (g x).length le_rfl, fst_pair]
  by_cases hle : (f x).length ≤ (g x).length
  · have hd : (f x).drop (g x).length = [] := List.drop_eq_nil_of_le hle
    simp [hle, hd]
  · have hd : (f x).drop (g x).length ≠ [] := by simp; omega
    simp [hle, hd]

/-- Composing a `_root_.Complexity.PolyTime` guard `g` (`!(g x).isEmpty` means pass) and transducer `f`
with a `_root_.Complexity.PolynomialTimeMachine` `M`. -/
theorem polynomialTimeMachine_guardedComp {g f : Word → Word} {M : _root_.Complexity.Machine}
    (hg : _root_.Complexity.PolyTime g) (hf : _root_.Complexity.PolyTime f) (hM : _root_.Complexity.PolynomialTimeMachine M) :
    ∃ M' : _root_.Complexity.Machine, _root_.Complexity.PolynomialTimeMachine M' ∧
      ∀ x : Word, _root_.Complexity.Accepts M' x ↔ (!(g x).isEmpty = true ∧ _root_.Complexity.Accepts M (f x)) := by
  obtain ⟨M1, hM1, hacc⟩ := polynomialTimeMachine_comp hf hM
  obtain ⟨Mg, cg, kg, hMg⟩ := hg
  obtain ⟨c1, k1, hM1s⟩ := hM1
  let hk : 2 ≤ 3 := by decide
  let restoreX : Program 3 (Sum Bool (Sum (Fin 4) (Fin 4))) :=
    seq (clear 0) (seq (transfer 3 1) (transfer 1 0))
  let okBranch := seq restoreX (embed hk (seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M1)))
  let prog :=
    seq (copy (k := 3) 0 3 1)
    (seq (embed hk (_root_.Complexity.TapeToStacks.normalized Mg))
         (peekCase 0 (stop 3 false) okBranch okBranch))
  let encRestore := Encoding.bool.sum ((Encoding.fin 3).sum (Encoding.fin 3))
  let encOk := encRestore.sum
    ((Encoding.sum (Encoding.fin 3) (Encoding.fin 5)).sum (_root_.Complexity.TapeToStacks.labelEncoding M1))
  let enc := copyMapEncoding.sum ((_root_.Complexity.TapeToStacks.normalEncoding Mg).sum
    (Encoding.unit.sum (Encoding.unit.sum (encOk.sum encOk))))
  let S : _root_.Complexity.StackMachine.Machine := compile prog enc
  let outLenG := fun n => n + 2 * _root_.Complexity.powerBound cg kg n
  let bound : Nat → Nat := fun n =>
    (6 * n + 6) + (18 * (n + _root_.Complexity.powerBound cg kg n + 2) + (1 +
      ((outLenG n + 2 + (2 * n + 2 + (2 * n + 2))) +
        (5 * n + 4 + (4 * _root_.Complexity.powerBound c1 k1 n + 2)))))
  have hbound : _root_.Complexity.PolynomialBound bound := by
    have hpg := _root_.Complexity.PolynomialBound.power cg kg
    have hp1 := _root_.Complexity.PolynomialBound.power c1 k1
    have hoG : _root_.Complexity.PolynomialBound outLenG :=
      _root_.Complexity.PolynomialBound.identity.add ((_root_.Complexity.PolynomialBound.constant 2).mul hpg)
    have b1 := ((_root_.Complexity.PolynomialBound.constant 6).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 6)
    have b2 := (_root_.Complexity.PolynomialBound.constant 18).mul ((_root_.Complexity.PolynomialBound.identity.add hpg).add (_root_.Complexity.PolynomialBound.constant 2))
    have bRest := (hoG.add (_root_.Complexity.PolynomialBound.constant 2)).add
      ((((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)).add
       (((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 2)))
    have bRun := (((_root_.Complexity.PolynomialBound.constant 5).mul _root_.Complexity.PolynomialBound.identity).add (_root_.Complexity.PolynomialBound.constant 4)).add
      (((_root_.Complexity.PolynomialBound.constant 4).mul hp1).add (_root_.Complexity.PolynomialBound.constant 2))
    exact b1.add (b2.add ((_root_.Complexity.PolynomialBound.constant 1).add (bRest.add bRun)))
  have hspec : ∀ x : Word, ∃ time dec regs,
      time ≤ bound x.length ∧
      _root_.Complexity.StackMachine.runInput S time x = some (dec, regs) ∧
      (dec = true ↔ (!(g x).isEmpty = true ∧ _root_.Complexity.Accepts M (f x))) := by
    intro x
    let rInit : Registers 3 := fun j => if j = 0 then x else []
    have hcopy := exec_copy (k := 3) 0 3 1 (by decide) (by decide) (by decide) rInit rfl
    let r1 := _root_.Complexity.StackMachine.set rInit 3 x
    obtain ⟨tg, tapeG, htg, hrung, hog⟩ := hMg x
    have hlenG : (g x).length ≤ outLenG x.length := by
      have h1 := _root_.Complexity.runInput_output_length_le Mg tg x (true, tapeG) hrung
      simp only at h1
      rw [hog] at h1
      exact h1.trans (by simp [outLenG]; omega)
    obtain ⟨t1, ht1, he1⟩ := exec_embedded_normalized hk Mg tg x tapeG hrung r1 rfl
      (by simp [r1, rInit]) (by simp [r1, rInit])
    let r2 : Registers 3 := fun j =>
      if j.val = 0 then tapeG.output else if j.val = 1 then [] else if j.val = 2 then [] else r1 j
    have hr2_0 : r2 0 = g x := hog
    have hr2_1 : r2 1 = [] := rfl
    have hr2_2 : r2 2 = [] := rfl
    have hr2_3 : r2 3 = x := by simp [r2, r1]
    have hrInit_0 : (rInit 0).length = x.length := rfl
    have hrInit_3 : (rInit 3).length = 0 := rfl
    cases hgx : g x with
    | nil =>
      have hpeek := exec_peekCase_empty (k := 3) 0 (stop 3 false) okBranch okBranch
        (hr2_0.trans hgx) (exec_stop 3 false r2)
      have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 hpeek)
      have hfull' : Exec prog prog.start rInit ((rInit 3).length + 5 * (rInit 0).length + 6 + (t1 + (1 + 1))) (false, r2) := hfull
      refine ⟨_, false, r2, ?_, compile_exec enc hfull', ?_⟩
      · simp only [hrInit_0, hrInit_3, bound]; omega
      · simp [hgx]
    | cons b bs =>
      have execRestore : Exec restoreX restoreX.start r2 ((g x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)))
          (true, fun j : Fin 4 => if j = 0 then x else []) := by
        have hc0 := exec_clear (k := 3) 0 r2
        let ra := _root_.Complexity.StackMachine.set r2 0 []
        have htr1 := exec_transfer (k := 3) 3 1 (by decide) ra
        let rb := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set ra 3 []) 1 ((ra 3).reverse ++ ra 1)
        have htr2 := exec_transfer (k := 3) 1 0 (by decide) rb
        have hfin : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set rb 1 []) 0 ((rb 1).reverse ++ rb 0) = fun j : Fin 4 => if j = 0 then x else [] := by
          funext j; fin_cases j <;> simp [rb, ra, hr2_1, hr2_2, hr2_3]
        rw [hfin] at htr2
        have hseq := exec_seq _ _ hc0 (exec_seq _ _ htr1 htr2)
        have hcost : (r2 0).length + 2 + (2 * (ra 3).length + 2 + (2 * (rb 1).length + 2)) =
            (g x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)) := by
          simp [rb, ra, hr2_0, hr2_1, hr2_3]
        rw [hcost] at hseq
        exact hseq
      obtain ⟨tm1, dec, outTape, htm1, hrunm1⟩ := hM1s x
      have hinit := _root_.Complexity.TapeToStacks.exec_initializer x
      obtain ⟨t3, ht3, he3⟩ := _root_.Complexity.TapeToStacks.simulate_core M1 tm1 x dec outTape hrunm1 []
      have he23 := exec_seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M1) hinit he3
      let r3 : Registers 3 := fun j => if j = 0 then x else []
      have hr3_restr : restrict hk r3 = _root_.Complexity.TapeToStacks.regs x [] [] := by
        funext j; rcases fin3_cases j with rfl | rfl | rfl <;> simp [restrict, liftReg, r3]
      rw [← hr3_restr] at he23
      have he23' := exec_embedded hk (seq _root_.Complexity.TapeToStacks.initializer (_root_.Complexity.TapeToStacks.core M1)) he23
      have hok := exec_seq _ _ execRestore he23'
      have hpeek : Exec (peekCase 0 (stop 3 false) okBranch okBranch) (.inl ()) r2
          ((g x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)) + (5 * x.length + 4 + t3) + 1)
          (dec, extend hk r3 (_root_.Complexity.TapeToStacks.resultRegs [] outTape)) := by
        cases b
        · exact exec_peekCase_zero (k := 3) 0 (stop 3 false) okBranch okBranch (hr2_0.trans hgx) hok
        · exact exec_peekCase_one (k := 3) 0 (stop 3 false) okBranch okBranch (hr2_0.trans hgx) hok
      have hfull := exec_seq _ _ hcopy (exec_seq _ _ he1 hpeek)
      have hfull' : Exec prog prog.start rInit
          ((rInit 3).length + 5 * (rInit 0).length + 6 +
            (t1 + ((g x).length + 2 + (2 * x.length + 2 + (2 * x.length + 2)) + (5 * x.length + 4 + t3) + 1)))
          (dec, extend hk r3 (_root_.Complexity.TapeToStacks.resultRegs [] outTape)) := hfull
      refine ⟨_, dec, _, ?_, compile_exec enc hfull', ?_⟩
      · simp only [hrInit_0, hrInit_3, bound]; omega
      · simp [hgx, ← hacc x]
        constructor
        · rintro rfl; exact ⟨tm1, outTape, hrunm1⟩
        · rintro ⟨tm', outTape', hrunm'⟩
          exact (congrArg Prod.fst (_root_.Complexity.run_deterministic M1 (_root_.Complexity.initial M1 x) hrunm' hrunm1)).symm
  refine ⟨_root_.Complexity.StackCompile.compile S, ?_, ?_⟩
  · apply _root_.Complexity.StackCompile.polynomialTimeMachine_of_stack S bound hbound
    intro x
    obtain ⟨t, dec, r, ht, hr, _⟩ := hspec x
    exact ⟨t, dec, r, ht, hr⟩
  · intro x
    obtain ⟨t, dec, r, _, hr, hiff⟩ := hspec x
    rw [_root_.Complexity.StackCompile.accepts_iff S x ⟨t, dec, r, hr⟩, ← hiff]
    constructor
    · rintro ⟨t', r', hr'⟩
      exact (congrArg Prod.fst (_root_.Complexity.StackMachine.run_deterministic S (_root_.Complexity.StackMachine.initial S x) hr' hr)).symm
    · rintro rfl
      exact ⟨t, r, hr⟩

end PolyTimeToolkit

/-! ## 2. Pairing Equivalence Bridges (`_root_.Complexity.pairWords` ↔ `SLC.Complexity.pair`) -/

section PairingBridges

open _root_.Complexity.StackProgram
open _root_.Complexity.StackWords
open _root_.Complexity.StackMachine (Registers branch)
open _root_.Complexity.Binary (restrict extend liftReg exec_embedded embed)

/-- Transfer `n` bits from `0` to `2` in a counted loop (failing if `0` runs out). -/
private def takeBit0to2 : Program 2 (Fin 5) where
  start := 0
  code := fun q =>
    if q = 0 then .pop 0 1 2 3
    else if q = 1 then .halt false
    else if q = 2 then .push 2 false 4
    else if q = 3 then .push 2 true 4
    else .halt true

private theorem exec_takeBit0to2_cons (r : Registers 2) (b : Bool) (tail : Word)
    (hr : r 0 = b :: tail) :
    Exec takeBit0to2 0 r 3 (true, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 tail) 2 (b :: r 2)) := by
  have h0 : _root_.Complexity.StackProgram.step takeBit0to2 0 r = .inr ((if b then 3 else 2), _root_.Complexity.StackMachine.set r 0 tail) := by
    cases b <;> simp [_root_.Complexity.StackProgram.step, takeBit0to2, hr, branch]
  have h1 : _root_.Complexity.StackProgram.step takeBit0to2 (if b then 3 else 2) (_root_.Complexity.StackMachine.set r 0 tail) =
      .inr (4, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 tail) 2 (b :: r 2)) := by
    cases b <;> simp [_root_.Complexity.StackProgram.step, takeBit0to2]
  exact .next h0 (.next h1 (.halt (by simp [_root_.Complexity.StackProgram.step, takeBit0to2])))

private theorem exec_takeBit0to2_nil (r : Registers 2) (hr : r 0 = []) :
    Exec takeBit0to2 0 r 2 (false, r) := by
  have hs : _root_.Complexity.StackMachine.set r 0 [] = r := by rw [← hr, set_unchanged]
  exact .next (q' := 1) (r' := r) (by simp [_root_.Complexity.StackProgram.step, takeBit0to2, hr, branch, hs])
    (.halt (by simp [_root_.Complexity.StackProgram.step, takeBit0to2]))

private theorem exec_gather0to2 (xs rest : Word) (r : Registers 2)
    (h0 : r 0 = xs ++ rest) (h1 : r 1 = List.replicate xs.length true) :
    Exec (whileCounter 1 takeBit0to2) (.inl false) r (4 * xs.length + 2)
      (true, _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 []) 2 (xs.reverse ++ r 2)) := by
  induction xs generalizing r with
  | nil =>
    have heq : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 []) 2 (r 2) = r := by
      funext a; fin_cases a <;> simp [h0, h1]
    simpa [heq] using exec_whileCounter_done 1 takeBit0to2 r (by simpa using h1)
  | cons b xs ih =>
    let r' := _root_.Complexity.StackMachine.set r 1 (List.replicate xs.length true)
    let r'' := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r' 0 (xs ++ rest)) 2 (b :: r 2)
    have hb := exec_takeBit0to2_cons r' b (xs ++ rest) (by simpa [r'] using h0)
    have hb' : Exec takeBit0to2 takeBit0to2.start r' 3 (true, r'') := by
      simpa [takeBit0to2, r'', r'] using hb
    have hrest := ih r'' (by simp [r'']) (by simp [r'', r'])
    have hh := exec_whileCounter_next 1 takeBit0to2 (by simpa [List.replicate_succ] using h1) hb' hrest
    have hout : _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r'' 0 rest) 1 []) 2 (xs.reverse ++ r'' 2) =
        _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r 0 rest) 1 []) 2 ((b :: xs).reverse ++ r 2) := by
      funext a; fin_cases a <;> simp [r'', r', List.reverse_cons, List.append_assoc]
    rw [hout] at hh
    have hcost : 3 + (4 * xs.length + 2) + 1 = 4 * (b :: xs).length + 2 := by simp; omega
    rw [hcost] at hh
    exact hh

private theorem exec_gather0to2_short (xs : Word) (n : Nat) (r : Registers 2)
    (h0 : r 0 = xs) (h1 : r 1 = List.replicate n true) (hn : xs.length < n) :
    ∃ out, Exec (whileCounter 1 takeBit0to2) (.inl false) r (4 * xs.length + 3) (false, out) := by
  induction xs generalizing n r with
  | nil =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let r' := _root_.Complexity.StackMachine.set r 1 (List.replicate n true)
      have hb := exec_takeBit0to2_nil r' (by simpa [r'] using h0)
      exact ⟨r', exec_whileCounter_failure 1 takeBit0to2 (by simpa [List.replicate_succ] using h1) hb⟩
  | cons b xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let r' := _root_.Complexity.StackMachine.set r 1 (List.replicate n true)
      let r'' := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r' 0 xs) 2 (b :: r 2)
      have hb := exec_takeBit0to2_cons r' b xs (by simpa [r'] using h0)
      have hb' : Exec takeBit0to2 takeBit0to2.start r' 3 (true, r'') := by
        simpa [takeBit0to2, r'', r'] using hb
      obtain ⟨out, ho⟩ := ih n r'' (by simp [r'']) (by simp [r'', r']) (by simpa using hn)
      have hh := exec_whileCounter_next 1 takeBit0to2 (by simpa [List.replicate_succ] using h1) hb' ho
      have hcost : 3 + (4 * xs.length + 3) + 1 = 4 * (b :: xs).length + 3 := by simp; omega
      rw [hcost] at hh
      exact ⟨out, hh⟩

/-- **Bridge 1**: Converting `_root_.Complexity.pairWords` to `SLC.Complexity.pair` is `_root_.Complexity.PolyTime`. -/
theorem polyTime_pairWords_to_slcPair :
    _root_.Complexity.PolyTime (fun w =>
      match _root_.Complexity.StackPair.decodePair w with
      | some (x, y) => pair x y
      | none => []) := by
  let parsePhase := seq (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) (whileCounter 1 takeBit0to2)
  let buildPhase := seq (push (k := 2) 0 false) (seq (push 0 true) (dblTransfer 2 0))
  let prog := ifte parsePhase buildPhase (clear 0)
  let encParse := _root_.Complexity.StackParse.readUnaryEncoding.sum (Encoding.bool.sum (Encoding.fin 4))
  let encBuild := Encoding.bool.sum (Encoding.bool.sum (Encoding.fin 5))
  let enc := ifteEncoding encParse encBuild Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 14 1) (_root_.Complexity.PolynomialBound.power 14 1) ?_
  intro w
  let r0 : Registers 2 := fun j => if j = 0 then w else []
  have hr0_1 : (r0 1).length = 0 := rfl
  cases hd : _root_.Complexity.StackPair.decodePair w with
  | none =>
    cases hn : _root_.Complexity.SAT.readNat w with
    | none =>
      have hall := _root_.Complexity.StackParse.readNat_none_eq hn
      have hp := _root_.Complexity.StackParse.exec_readUnary_malformed (k := 2) 0 1 (by decide) w.length r0
        (by simpa [r0] using hall)
      have hfail := exec_seq_failure (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) (whileCounter 1 takeBit0to2) hp
      let out1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 []) 1 (List.replicate w.length true)
      have hc := exec_clear (k := 2) 0 out1
      refine ⟨_, _, ?_, exec_ifte_false parsePhase buildPhase (clear 0) hfail hc, ?_⟩
      · simp [out1, r0, _root_.Complexity.powerBound_eq]; omega
      · simp [out1]
    | some p =>
      rcases p with ⟨n, rest⟩
      have hlt : rest.length < n := by
        by_cases hle : n ≤ rest.length
        · simp [_root_.Complexity.StackPair.decodePair, hn, hle] at hd
        · omega
      have hlen_w : n + 1 + rest.length = w.length := by
        have h := congrArg List.length (_root_.Complexity.SAT.readNat_eq_some hn)
        simp only [List.length_append, _root_.Complexity.SATBounds.writeNat_length] at h
        omega
      have hp := _root_.Complexity.StackParse.exec_readUnary_encoded (k := 2) 0 1 (by decide) n rest r0
        (by simpa [r0] using _root_.Complexity.SAT.readNat_eq_some hn)
      let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 rest) 1 (List.replicate n true)
      obtain ⟨out, hg⟩ := exec_gather0to2_short rest n r1 (by simp [r1]) (by simp [r1]) hlt
      have hfail' : Exec parsePhase parsePhase.start r0
          ((r0 1).length + 2 * n + 4 + (4 * rest.length + 3)) (false, out) :=
        exec_seq (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) (whileCounter 1 takeBit0to2) hp hg
      have hlen_out : (out 0).length ≤ w.length + ((r0 1).length + 2 * n + 4 + (4 * rest.length + 3)) := by
        have hle := _root_.Complexity.StackMachine.run_length_le (compile parsePhase encParse)
          ((r0 1).length + 2 * n + 4 + (4 * rest.length + 3))
          ⟨encParse.encode parsePhase.start, r0⟩ (false, out)
          (compile_exec encParse hfail') w.length (fun k => by by_cases hk : k = 0 <;> simp [r0, hk]) 0
        simpa using hle
      have hc := exec_clear (k := 2) 0 out
      refine ⟨_, _, ?_, exec_ifte_false parsePhase buildPhase (clear 0) hfail' hc, ?_⟩
      · simp only [hr0_1, _root_.Complexity.powerBound_eq, pow_one] at hlen_out ⊢; omega
      · simp
  | some p =>
    rcases p with ⟨x, y⟩
    have hw := (_root_.Complexity.StackPair.decodePair_eq_some_iff w x y).mp hd
    have hsat : w = _root_.Complexity.SAT.writeNat x.length ++ (x ++ y) := by
      rw [hw]
      simp [_root_.Complexity.pairWords, _root_.Complexity.StackParse.writeNat_eq, List.append_assoc]
    have hlen_w : 2 * x.length + 1 + y.length = w.length := by
      rw [hw]; simp
    have hp := _root_.Complexity.StackParse.exec_readUnary_encoded (k := 2) 0 1 (by decide) x.length (x ++ y) r0
      (by simpa [r0] using hsat)
    let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 (x ++ y)) 1 (List.replicate x.length true)
    have hg := exec_gather0to2 x y r1 (by simp [r1]) (by simp [r1])
    let r2 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r1 0 y) 1 []) 2 (x.reverse ++ r1 2)
    have hr2_0 : r2 0 = y := by simp [r2]
    have hr2_2 : r2 2 = x.reverse := by simp [r2, r1, r0]
    have hparse := exec_seq (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) (whileCounter 1 takeBit0to2) hp hg
    have hp1 := exec_push (k := 2) 0 false r2
    let r3 := _root_.Complexity.StackMachine.set r2 0 (false :: r2 0)
    have hp2 := exec_push (k := 2) 0 true r3
    let r4 := _root_.Complexity.StackMachine.set r3 0 (true :: r3 0)
    have hdbl := exec_dblTransfer (k := 2) 2 0 (by decide) r4
    have hbuild := exec_seq _ _ hp1 (exec_seq _ _ hp2 hdbl)
    refine ⟨_, _, ?_, exec_ifte_true parsePhase buildPhase (clear 0) hparse hbuild, ?_⟩
    · simp only [r4, r3, _root_.Complexity.StackMachine.set, Fin.reduceEq, ↓reduceIte, hr2_2, hr0_1, List.length_reverse, _root_.Complexity.powerBound_eq, pow_one]
      have hlen_y : y.length ≤ w.length := by omega
      omega
    · simp [r4, r3, hr2_0, hr2_2, pair, sep]

/-- **Bridge 2**: Converting `SLC.Complexity.pair` to `_root_.Complexity.pairWords` is `_root_.Complexity.PolyTime`. -/
theorem polyTime_slcPair_to_pairWords :
    _root_.Complexity.PolyTime (fun w =>
      match unpair w with
      | some (x, y) => _root_.Complexity.pairWords x y
      | none => []) := by
  let buildPhase := seq (transfer (k := 2) 1 0) (seq (push 0 false) (transfer 2 0))
  let prog := ifte unpairProg buildPhase (clear 0)
  let encBuild := (Encoding.fin 3).sum (Encoding.bool.sum (Encoding.fin 3))
  let enc := ifteEncoding unpairProgEnc encBuild Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 10 1) (_root_.Complexity.PolynomialBound.power 10 1) ?_
  intro w
  obtain ⟨t, b, out, ht, he, hspec⟩ := exec_unpairProg w
  cases hu : unpair w with
  | none =>
    simp only [hu] at hspec
    subst b
    have hlen : (out 0).length ≤ w.length + t := by
      have hr := _root_.Complexity.StackMachine.run_length_le (compile unpairProg unpairProgEnc) t
        ⟨unpairProgEnc.encode 0, fun j : Fin 3 => if j = 0 then w else []⟩ (false, out)
        (compile_exec unpairProgEnc he) w.length (fun k => by by_cases hk : k = 0 <;> simp [hk]) 0
      simpa using hr
    have hc := exec_clear (k := 2) 0 out
    refine ⟨_, _, ?_, exec_ifte_false unpairProg buildPhase (clear 0) he hc, ?_⟩
    · simp [_root_.Complexity.powerBound_eq]; omega
    · simp
  | some p =>
    rcases p with ⟨x, y⟩
    simp only [hu] at hspec
    obtain ⟨rfl, h0, h1, h2⟩ := hspec
    have hlen_w : 2 * x.length + 2 + y.length = w.length := by
      have hp := pair_of_unpair hu
      rw [hp, length_pair]
    have ht1 := exec_transfer (k := 2) 1 0 (by decide) out
    let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set out 1 []) 0 ((out 1).reverse ++ out 0)
    have hp := exec_push (k := 2) 0 false r1
    let r2 := _root_.Complexity.StackMachine.set r1 0 (false :: r1 0)
    have ht2 := exec_transfer (k := 2) 2 0 (by decide) r2
    have hbuild := exec_seq _ _ ht1 (exec_seq _ _ hp ht2)
    refine ⟨_, _, ?_, exec_ifte_true unpairProg buildPhase (clear 0) he hbuild, ?_⟩
    · simp [r2, r1, h0, h1, h2, _root_.Complexity.powerBound_eq]; omega
    · simp [r2, r1, h0, h1, h2, _root_.Complexity.pairWords]

/-- **Bridge 3**: `_root_.Complexity.InNP L` holds iff `L` has an `SLC`-paired polynomial-time
Turing-machine verifier with a `Polynomial ℕ` certificate bound. -/
theorem inNP_iff_slcPairedVerifier (L : SLC.Complexity.Lang) :
    _root_.Complexity.InNP L ↔
      ∃ (M : _root_.Complexity.Machine) (q : Polynomial ℕ),
        _root_.Complexity.PolynomialTimeMachine M ∧
        ∀ x, L x ↔ ∃ w, w.length ≤ q.eval x.length ∧
          _root_.Complexity.Accepts M (SLC.Complexity.pair x w) := by
  constructor
  · rintro ⟨M, c, k, hM, hL⟩
    let hconv : Word → Word := fun z =>
      match unpair z with | some (x, y) => _root_.Complexity.pairWords x y | none => []
    obtain ⟨M', hM', hacc⟩ := polynomialTimeMachine_comp polyTime_slcPair_to_pairWords hM
    let q : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ k
    refine ⟨M', q, hM', fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, ?_, ?_⟩
      · simpa [q, _root_.Complexity.powerBound_eq] using hw
      · rw [hacc (pair x w)]
        simpa [hconv] using ha
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, ?_, ?_⟩
      · simpa [q, _root_.Complexity.powerBound_eq] using hw
      · rw [hacc (pair x w)] at ha
        simpa [hconv] using ha
  · rintro ⟨M, q, hM, hL⟩
    let gconv : Word → Word := fun z =>
      match _root_.Complexity.StackPair.decodePair z with | some (x, y) => pair x y | none => []
    let decFirst : Word → Word := fun z =>
      match _root_.Complexity.StackPair.decodePair z with | some (x, _) => x | none => []
    let decSecond : Word → Word := fun z =>
      match _root_.Complexity.StackPair.decodePair z with | some (_, y) => y | none => []
    let isValidPair : Word → Word := fun z =>
      match _root_.Complexity.StackPair.decodePair z with | some _ => [true] | none => []
    have hfirst_eq : ∀ z, decFirst z = fst (gconv z) := by
      intro z
      cases hz : _root_.Complexity.StackPair.decodePair z <;> simp [decFirst, gconv, hz, SLC.Complexity.fst, unpair]
    have hsecond_eq : ∀ z, decSecond z = sndWord (gconv z) := by
      intro z
      cases hz : _root_.Complexity.StackPair.decodePair z <;> simp [decSecond, gconv, hz, sndWord, unpair]
    have hvalid_eq : ∀ z, isValidPair z = (if (unpair (gconv z)).isSome then [true] else []) := by
      intro z
      cases hz : _root_.Complexity.StackPair.decodePair z <;> simp [isValidPair, gconv, hz, unpair]
    have hfirst' : _root_.Complexity.PolyTime decFirst :=
      _root_.Complexity.polyTime_congr (fun z => (hfirst_eq z).symm)
        (_root_.Complexity.polyTime_comp polyTime_fst polyTime_pairWords_to_slcPair)
    have hsecond' : _root_.Complexity.PolyTime decSecond :=
      _root_.Complexity.polyTime_congr (fun z => (hsecond_eq z).symm)
        (_root_.Complexity.polyTime_comp polyTime_snd polyTime_pairWords_to_slcPair)
    have hvalid' : _root_.Complexity.PolyTime isValidPair :=
      _root_.Complexity.polyTime_congr (fun z => (hvalid_eq z).symm)
        (_root_.Complexity.polyTime_comp polyTime_isPair polyTime_pairWords_to_slcPair)
    have hbound_len : _root_.Complexity.PolyTime (fun z => if (decSecond z).length ≤ q.eval (decFirst z).length then [true] else []) :=
      _root_.Complexity.polyTime_congr (fun z => by simp)
        (polyTime_lenLe hsecond' (_root_.Complexity.polyTime_comp (polyTime_unaryPoly q) hfirst'))
    let guard : Word → Word := fun z =>
      if !(isValidPair z).isEmpty then
        if (decSecond z).length ≤ q.eval (decFirst z).length then [true] else []
      else []
    have hguard : _root_.Complexity.PolyTime guard :=
      polyTime_ite hvalid' hbound_len (polyTime_const [])
    obtain ⟨M', hM', hacc⟩ := polynomialTimeMachine_guardedComp hguard polyTime_pairWords_to_slcPair hM
    obtain ⟨c, k, hq⟩ := poly_eval_le_powerBound q
    refine ⟨M', c, k, hM', fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, ha⟩
      refine ⟨w, hw.trans (hq x.length), ?_⟩
      rw [hacc (_root_.Complexity.pairWords x w)]
      refine ⟨?_, ?_⟩
      · simp [guard, isValidPair, decFirst, decSecond, hw]
      · simpa [gconv] using ha
    · rintro ⟨w, _, ha⟩
      rw [hacc (_root_.Complexity.pairWords x w)] at ha
      obtain ⟨hguard_ok, ha'⟩ := ha
      have hw_le : w.length ≤ q.eval x.length := by
        simpa [guard, isValidPair, decFirst, decSecond] using hguard_ok
      refine ⟨w, hw_le, ?_⟩
      simpa [gconv] using ha'

end PairingBridges

/-! ## 3. Unary/Binary Stack Helpers -/

section BinaryHelpers

open _root_.Complexity.StackProgram
open _root_.Complexity.StackWords
open _root_.Complexity.StackMachine (Registers branch)
open _root_.Complexity.Binary (restrict extend liftReg exec_embedded embed)

theorem binaryValue_eq_bitsToNat (bs : Word) :
    _root_.Complexity.SAT.binaryValue bs = bitsToNat bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [_root_.Complexity.SAT.binaryValue, bitsToNat, ih]

private theorem getLast_inc_eq_true (bs : Word) (h : bs = [] ∨ bs.getLast? = some true) :
    (_root_.Complexity.Binary.inc bs).getLast? = some true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [_root_.Complexity.Binary.inc]
      cases bs with
      | nil => rfl
      | cons b2 bs2 =>
        rcases h with hnil | hlast
        · simp at hnil
        · simpa [List.getLast?_cons_cons] using hlast
    | true =>
      simp only [_root_.Complexity.Binary.inc]
      cases bs with
      | nil => rfl
      | cons b2 bs2 =>
        have h' : (b2 :: bs2) = [] ∨ (b2 :: bs2).getLast? = some true := by
          right
          rcases h with hnil | hlast
          · simp at hnil
          · simpa [List.getLast?_cons_cons] using hlast
        have ih' := ih h'
        have hne : _root_.Complexity.Binary.inc (b2 :: bs2) ≠ [] := by
          intro he
          rw [he] at ih'
          simp at ih'
        rw [List.getLast?_cons_of_ne_nil hne]
        exact ih'

theorem getLast_binOf_succ (v : ℕ) :
    (_root_.Complexity.Binary.binOf (v + 1)).getLast? = some true := by
  induction v with
  | zero => rfl
  | succ v ih =>
    exact getLast_inc_eq_true (_root_.Complexity.Binary.binOf (v + 1)) (Or.inr ih)

theorem encodeNat_eq_of_getLast_true (w : Word) (h : w.getLast? = some true) :
    w = encodeNat (bitsToNat w) := by
  induction w with
  | nil => simp at h
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst b
      rfl
    | cons b2 bs2 =>
      have hlast : (b2 :: bs2).getLast? = some true := by
        simpa [List.getLast?_cons_cons] using h
      have ih_bs := ih hlast
      have hpos : 0 < bitsToNat (b2 :: bs2) := by
        by_contra hz
        have heq0 : bitsToNat (b2 :: bs2) = 0 := by omega
        rw [heq0] at ih_bs
        rw [ih_bs] at hlast
        simp [encodeNat, natToBits] at hlast
      set m := bitsToNat (b2 :: bs2)
      have hbits : bitsToNat (b :: b2 :: bs2) = b.toNat + 2 * m := by
        cases b <;> simp [bitsToNat, m]
      have hm_ge : 2 ^ m.log2 ≤ m := Nat.log2_self_le hpos.ne'
      have hm_lt : m < 2 ^ (m.log2 + 1) := lt_two_pow_log2_succ m
      have hpow1 : 2 ^ (m.log2 + 1) ≤ b.toNat + 2 * m := by
        rw [pow_succ]; cases b <;> simp <;> omega
      have hpow2 : b.toNat + 2 * m < 2 ^ (m.log2 + 2) := by
        rw [pow_succ]; cases b <;> simp <;> omega
      have hlog_ge : m.log2 + 1 ≤ (b.toNat + 2 * m).log2 := (Nat.le_log2 (by omega)).mpr hpow1
      have hlog_lt : (b.toNat + 2 * m).log2 < m.log2 + 2 := (Nat.log2_lt (by omega)).mpr hpow2
      have hlog : (b.toNat + 2 * m).log2 = m.log2 + 1 := by omega
      unfold encodeNat
      rw [hbits, hlog]
      simp only [natToBits]
      have hmod : decide ((b.toNat + 2 * m) % 2 = 1) = b := by cases b <;> simp
      have hdiv : (b.toNat + 2 * m) / 2 = m := by cases b <;> simp; omega
      rw [hmod, hdiv]
      congr 1

theorem binOf_eq_encodeNat_of_pos {v : ℕ} (hv : 0 < v) :
    _root_.Complexity.Binary.binOf v = encodeNat v := by
  cases v with
  | zero => omega
  | succ v =>
    have heq := encodeNat_eq_of_getLast_true (_root_.Complexity.Binary.binOf (v + 1)) (getLast_binOf_succ v)
    have hval : bitsToNat (_root_.Complexity.Binary.binOf (v + 1)) = v + 1 := by
      rw [← binaryValue_eq_bitsToNat, _root_.Complexity.Binary.binaryValue_binOf]
    rw [hval] at heq
    exact heq

theorem decodeNat_isSome_iff (w : Word) :
    (decodeNat w).isSome ↔ w = [false] ∨ (w ≠ [] ∧ w.getLast? = some true) := by
  constructor
  · intro h
    cases hd : decodeNat w with
    | none => simp [hd] at h
    | some n =>
      have hw := (decodeNat_eq_some_iff w n).mp hd
      subst hw
      cases n with
      | zero => left; rfl
      | succ n =>
        right
        have hbin := (binOf_eq_encodeNat_of_pos (Nat.succ_pos n)).symm
        rw [hbin]
        have hl := getLast_binOf_succ n
        refine ⟨?_, hl⟩
        intro he
        rw [he] at hl
        simp at hl
  · rintro (rfl | ⟨_, hlast⟩)
    · have h0 : ([false] : Word) = encodeNat 0 := rfl
      rw [h0, decodeNat_encodeNat]; rfl
    · rw [encodeNat_eq_of_getLast_true w hlast, decodeNat_encodeNat]
      rfl

/-- Pop a `SAT.writeNat` unary numeral from the front of `w`:
returns `pair [true] (pair (List.replicate n true) rest)` on success and `[]` on failure. -/
def popUnaryWord (w : Word) : Word :=
  match _root_.Complexity.SAT.readNat w with
  | some (n, rest) => pair [true] (pair (List.replicate n true) rest)
  | none => []

private def popUnaryBuild : Program 2 (Sum Bool (Sum Bool (Sum (Fin 6) (Sum Bool (Sum Bool (Sum Bool Bool)))))) :=
  seq (push (k := 2) 0 false)
    (seq (push 0 true)
      (seq (dblTransfer 1 0)
        (seq (push 0 false)
          (seq (push 0 true)
            (seq (push 0 true) (push 0 true))))))

private def popUnaryBuildEnc : Encoding (Sum Bool (Sum Bool (Sum (Fin 6) (Sum Bool (Sum Bool (Sum Bool Bool)))))) :=
  Encoding.bool.sum (Encoding.bool.sum ((Encoding.fin 5).sum (Encoding.bool.sum (Encoding.bool.sum (Encoding.bool.sum Encoding.bool)))))

theorem polyTime_popUnary : _root_.Complexity.PolyTime popUnaryWord := by
  let prog := ifte (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) popUnaryBuild (clear 0)
  let enc := ifteEncoding _root_.Complexity.StackParse.readUnaryEncoding popUnaryBuildEnc Encoding.bool
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 12 1) (_root_.Complexity.PolynomialBound.power 12 1) ?_
  intro w
  let r0 : Registers 2 := fun j => if j = 0 then w else []
  have hr0_1 : (r0 1).length = 0 := rfl
  cases hn : _root_.Complexity.SAT.readNat w with
  | none =>
    have hall := _root_.Complexity.StackParse.readNat_none_eq hn
    have hp := _root_.Complexity.StackParse.exec_readUnary_malformed (k := 2) 0 1 (by decide) w.length r0
      (by simpa [r0] using hall)
    let out1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 []) 1 (List.replicate w.length true)
    have hc := exec_clear (k := 2) 0 out1
    refine ⟨_, _, ?_, exec_ifte_false _ popUnaryBuild (clear 0) hp hc, ?_⟩
    · simp [out1, r0, _root_.Complexity.powerBound_eq]; omega
    · simp [popUnaryWord, hn, out1]
  | some p =>
    rcases p with ⟨n, rest⟩
    have hlen_w : n + 1 + rest.length = w.length := by
      have h := congrArg List.length (_root_.Complexity.SAT.readNat_eq_some hn)
      simp only [List.length_append, _root_.Complexity.SATBounds.writeNat_length] at h
      omega
    have hp := _root_.Complexity.StackParse.exec_readUnary_encoded (k := 2) 0 1 (by decide) n rest r0
      (by simpa [r0] using _root_.Complexity.SAT.readNat_eq_some hn)
    let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 rest) 1 (List.replicate n true)
    have hpush0 := exec_push (k := 2) 0 false r1
    let r2 := _root_.Complexity.StackMachine.set r1 0 (false :: r1 0)
    have hpush1 := exec_push (k := 2) 0 true r2
    let r3 := _root_.Complexity.StackMachine.set r2 0 (true :: r2 0)
    have hdbl := exec_dblTransfer (k := 2) 1 0 (by decide) r3
    let r4 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r3 1 []) 0 (dbl (r3 1).reverse ++ r3 0)
    have hp3 := exec_push (k := 2) 0 false r4
    let r5 := _root_.Complexity.StackMachine.set r4 0 (false :: r4 0)
    have hp4 := exec_push (k := 2) 0 true r5
    let r6 := _root_.Complexity.StackMachine.set r5 0 (true :: r5 0)
    have hp5 := exec_push (k := 2) 0 true r6
    let r7 := _root_.Complexity.StackMachine.set r6 0 (true :: r6 0)
    have hp6 := exec_push (k := 2) 0 true r7
    let r8 := _root_.Complexity.StackMachine.set r7 0 (true :: r7 0)
    have hbuild := exec_seq _ _ hpush0 (exec_seq _ _ hpush1 (exec_seq _ _ hdbl
      (exec_seq _ _ hp3 (exec_seq _ _ hp4 (exec_seq _ _ hp5 hp6)))))
    have hr3_1 : r3 1 = List.replicate n true := by simp [r3, r2, r1]
    have hr4_0 : r4 0 = pair (List.replicate n true) rest := by simp [r4, r3, r2, r1, pair, sep]
    have hr5_0 : r5 0 = false :: pair (List.replicate n true) rest := by simp [r5, hr4_0]
    have hr6_0 : r6 0 = true :: false :: pair (List.replicate n true) rest := by simp [r6, hr5_0]
    have hr7_0 : r7 0 = true :: true :: false :: pair (List.replicate n true) rest := by simp [r7, hr6_0]
    have hr8_0 : r8 0 = pair [true] (pair (List.replicate n true) rest) := by
      simp [r8, hr7_0, pair, sep]
    refine ⟨_, _, ?_, exec_ifte_true _ popUnaryBuild (clear 0) hp hbuild, ?_⟩
    · simp only [hr0_1, hr3_1, List.length_replicate, _root_.Complexity.powerBound_eq, pow_one]
      omega
    · simp [popUnaryWord, hn, hr7_0, pair, sep]

/-- Convert a unary word `List.replicate v true` to `Binary.binOf v` (and `[]` on words containing `false`). -/
def unaryToBinWord (w : Word) : Word :=
  if w = List.replicate w.length true then _root_.Complexity.Binary.binOf w.length else []

theorem polyTime_unaryToBin : _root_.Complexity.PolyTime unaryToBinWord := by
  let prog := ifte (_root_.Complexity.StackParse.readUnary (k := 2) 0 1) (clear 0)
    (_root_.Complexity.Binary.toBinaryProg (k := 2) 1 0 2)
  let enc := ifteEncoding _root_.Complexity.StackParse.readUnaryEncoding Encoding.bool _root_.Complexity.Binary.toBinaryEncoding
  refine polyTime_of_program prog enc (_root_.Complexity.powerBound 8 2) (_root_.Complexity.PolynomialBound.power 8 2) ?_
  intro w
  let r0 : Registers 2 := fun j => if j = 0 then w else []
  have hr0_1 : (r0 1).length = 0 := rfl
  cases hn : _root_.Complexity.SAT.readNat w with
  | some p =>
    rcases p with ⟨n, rest⟩
    have hlen_w : n + 1 + rest.length = w.length := by
      have h := congrArg List.length (_root_.Complexity.SAT.readNat_eq_some hn)
      simp only [List.length_append, _root_.Complexity.SATBounds.writeNat_length] at h
      omega
    have hne : w ≠ List.replicate w.length true := by
      intro heq
      have hr : _root_.Complexity.SAT.readNat w = none := by
        rw [heq]; exact _root_.Complexity.StackParse.readNat_replicate w.length
      rw [hr] at hn
      simp at hn
    have hp := _root_.Complexity.StackParse.exec_readUnary_encoded (k := 2) 0 1 (by decide) n rest r0
      (by simpa [r0] using _root_.Complexity.SAT.readNat_eq_some hn)
    let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 rest) 1 (List.replicate n true)
    have hc := exec_clear (k := 2) 0 r1
    have hr1_0 : r1 0 = rest := by simp [r1]
    refine ⟨_, _, ?_, exec_ifte_true _ (clear 0) (_root_.Complexity.Binary.toBinaryProg (k := 2) 1 0 2) hp hc, ?_⟩
    · simp only [hr1_0, hr0_1, _root_.Complexity.powerBound_eq]
      have hsq : w.length ≤ (w.length + 1) ^ 2 := by
        nlinarith [Nat.zero_le w.length]
      omega
    · simp [unaryToBinWord, hne, hr1_0]
  | none =>
    have hall := _root_.Complexity.StackParse.readNat_none_eq hn
    have hp := _root_.Complexity.StackParse.exec_readUnary_malformed (k := 2) 0 1 (by decide) w.length r0
      (by simpa [r0] using hall)
    let r1 := _root_.Complexity.StackMachine.set (_root_.Complexity.StackMachine.set r0 0 []) 1 (List.replicate w.length true)
    obtain ⟨tb, htb, hb⟩ := _root_.Complexity.Binary.exec_toBinary_nil (k := 2) 1 0 2
      (by decide) (by decide) (by decide) w.length r1 (by simp [r1]) (by simp [r1, r0]) (by simp [r1])
    refine ⟨_, _, ?_, exec_ifte_false _ (clear 0) (_root_.Complexity.Binary.toBinaryProg (k := 2) 1 0 2) hp hb, ?_⟩
    · simp only [hr0_1, _root_.Complexity.powerBound_eq]
      nlinarith [Nat.zero_le w.length]
    · simp [unaryToBinWord, ← hall]

/-- Convert `List.replicate v true` into `Decision.encodeNat v`. -/
def unaryToEncodeNatWord (w : Word) : Word :=
  if w.isEmpty then [false] else unaryToBinWord w

theorem unaryToEncodeNatWord_unary (v : ℕ) :
    unaryToEncodeNatWord (unary v) = encodeNat v := by
  cases v with
  | zero => rfl
  | succ v =>
    simp only [unaryToEncodeNatWord, unary, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      unaryToBinWord, List.length_cons, List.length_replicate, ↓reduceIte]
    exact binOf_eq_encodeNat_of_pos (Nat.succ_pos v)

theorem polyTime_unaryToEncodeNat : _root_.Complexity.PolyTime unaryToEncodeNatWord :=
  _root_.Complexity.polyTime_congr (fun x => by cases x <;> simp [unaryToEncodeNatWord])
    (polyTime_ite polyTime_isEmpty (polyTime_const [false]) polyTime_unaryToBin)

private theorem dropWhile_not_eq_of_prefix_false (l : Word) (i : ℕ) (hi : i < l.length)
    (hall : ∀ k < i, l[k]? = some false) (ht : l[i] = true) :
    l.dropWhile (fun b => !b) = true :: l.drop (i + 1) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons b bs =>
      simp only [List.getElem_cons_zero] at ht
      subst b
      simp [List.dropWhile]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons b bs =>
      have hb := hall 0 (Nat.succ_pos i)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst b
      simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte, List.drop_succ_cons]
      exact ih bs (by simpa using hi) (fun k hk => hall (k + 1) (by omega)) (by simpa using ht)

private theorem dropWhile_not_eq_nil_of_all_false (l : Word)
    (hall : ∀ k < l.length, l[k]? = some false) :
    l.dropWhile (fun b => !b) = [] := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    have hb := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst b
    simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte]
    exact ih (fun k hk => hall (k + 1) (by simp at hk ⊢; omega))

private theorem dropWhile_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.dropWhile_cons]
    split_ifs <;> simp; omega

/-- Removing trailing `false` digits (`Binary.norm`) equals `(bs.reverse.dropWhile (!·)).reverse`. -/
theorem norm_eq_reverse_dropWhile_reverse (bs : Word) :
    _root_.Complexity.Binary.norm bs = (bs.reverse.dropWhile (fun b => !b)).reverse := by
  induction bs with
  | nil => simp [_root_.Complexity.Binary.norm]
  | cons b bs ih =>
    have hrev : (b :: bs).reverse.dropWhile (fun x => !x) =
        if (bs.reverse.dropWhile (fun x => !x)).isEmpty && !b then []
        else (bs.reverse.dropWhile (fun x => !x)) ++ [b] := by
      simp only [List.reverse_cons]
      induction bs.reverse with
      | nil => cases b <;> simp
      | cons c cs ihc =>
        cases c <;> simp only [List.cons_append, Bool.not_false, Bool.not_true, List.dropWhile_cons]
        · exact ihc
        · simp
    rw [hrev]
    cases b
    · simp only [_root_.Complexity.Binary.norm, ih, Bool.not_false, Bool.and_true]
      cases h : (bs.reverse.dropWhile (fun x => !x)).isEmpty <;> simp [h]
    · simp [_root_.Complexity.Binary.norm, ih]

private theorem polyTime_id_fun : _root_.Complexity.PolyTime (fun w : Word => w) := by
  refine polyTime_of_program (stop 0 true) Encoding.unit
    (_root_.Complexity.powerBound 2 1) (_root_.Complexity.PolynomialBound.power 2 1) ?_
  intro w
  refine ⟨1, _, ?_, exec_stop 0 true _, rfl⟩
  simp [_root_.Complexity.powerBound_eq, pow_one]; omega

theorem norm_eq_encodeNat_of_pos {bs : Word} (hpos : 0 < bitsToNat bs) :
    _root_.Complexity.Binary.norm bs = encodeNat (bitsToNat bs) := by
  have hval : _root_.Complexity.SAT.binaryValue (_root_.Complexity.Binary.norm bs) = bitsToNat bs := by
    rw [_root_.Complexity.Binary.binaryValue_norm, binaryValue_eq_bitsToNat]
  rw [binaryValue_eq_bitsToNat] at hval
  have hne : _root_.Complexity.Binary.norm bs ≠ [] := by
    intro he
    rw [he] at hval
    simp [bitsToNat] at hval
    omega
  have hlast : (_root_.Complexity.Binary.norm bs).getLast? = some true := by
    rw [norm_eq_reverse_dropWhile_reverse]
    have hd_ne : bs.reverse.dropWhile (fun b => !b) ≠ [] := by
      intro he
      rw [norm_eq_reverse_dropWhile_reverse, he] at hne
      simp at hne
    cases hhd : bs.reverse.dropWhile (fun b => !b) with
    | nil => exact (hd_ne hhd).elim
    | cons d ds =>
      have hd_true : d = true := by
        have hnt : ∀ (l : Word), ∀ a as, l.dropWhile (fun b => !b) = a :: as → a = true := by
          intro l a as hl
          induction l with
          | nil => simp at hl
          | cons c cs ihc =>
            cases c <;> simp [List.dropWhile_cons] at hl
            · exact ihc hl
            · exact hl.1
        exact hnt bs.reverse d ds hhd
      subst d
      simp [List.getLast?_reverse]
  rw [← hval]
  exact encodeNat_eq_of_getLast_true (_root_.Complexity.Binary.norm bs) hlast

theorem polyTime_norm : _root_.Complexity.PolyTime _root_.Complexity.Binary.norm := by
  let step : Word → Word := fun acc => if !(match acc with | true :: _ => [true] | _ => []).isEmpty then acc else acc.tail
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_ite polyTime_headIsTrue polyTime_id_fun polyTime_tail
  obtain ⟨cr, kr, hlr⟩ := _root_.Complexity.polyTime_output_length polyTime_reverse
  let B : Nat → Nat := fun n => _root_.Complexity.powerBound cr kr n
  have hB : _root_.Complexity.PolynomialBound B := _root_.Complexity.PolynomialBound.power cr kr
  have hstep_drop : ∀ (l : Word) (i : ℕ), (step^[i]) l = if ∀ k < min i l.length, l[k]? = some false then l.drop i else l.dropWhile (fun b => !b) := by
    intro l i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hall : ∀ k < min i l.length, l[k]? = some false
      · rw [if_pos hall]
        by_cases hi : i < l.length
        · have hmin : min i l.length = i := Nat.min_eq_left (Nat.le_of_lt hi)
          have hmin' : min (i + 1) l.length = i + 1 := Nat.min_eq_left hi
          have hdrop : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
          cases hb : l[i]
          · have hall' : ∀ k < min (i + 1) l.length, l[k]? = some false := by
              intro k hk
              rw [hmin'] at hk
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl
              · exact hall k (by omega)
              · simp [List.getElem?_eq_getElem hi, hb]
            rw [if_pos hall']
            dsimp only [step]
            rw [hdrop, hb]
            simp
          · have hnot : ¬ ∀ k < min (i + 1) l.length, l[k]? = some false := by
              intro h
              have := h i (by rw [hmin']; omega)
              simp [List.getElem?_eq_getElem hi, hb] at this
            rw [if_neg hnot]
            dsimp only [step]
            rw [hdrop, hb]
            simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
            exact (dropWhile_not_eq_of_prefix_false l i hi (fun k hk => hall k (by rw [hmin]; exact hk)) hb).symm
        · have hd_nil : l.drop i = [] := List.drop_eq_nil_of_le (by omega)
          have hd_nil' : l.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have hmin : min i l.length = l.length := Nat.min_eq_right (by omega)
          have hmin' : min (i + 1) l.length = l.length := Nat.min_eq_right (by omega)
          have hall' : ∀ k < min (i + 1) l.length, l[k]? = some false := by
            intro k hk; exact hall k (by omega)
          rw [if_pos hall']
          dsimp only [step]
          rw [hd_nil, hd_nil']
          simp
      · rw [if_neg hall]
        have hnot : ¬ ∀ k < min (i + 1) l.length, l[k]? = some false := by
          intro h; apply hall; intro k hk; exact h k (by omega)
        rw [if_neg hnot]
        cases hdw : l.dropWhile (fun b => !b) with
        | nil => simp [step]
        | cons d ds =>
          have hd_true : d = true := by
            have hnt : ∀ (l : Word), ∀ a as, l.dropWhile (fun b => !b) = a :: as → a = true := by
              intro l a as hl
              induction l with
              | nil => simp at hl
              | cons c cs ihc =>
                cases c <;> simp [List.dropWhile_cons] at hl
                · exact ihc hl
                · exact hl.1
            exact hnt l d ds hdw
          subst d
          simp [step]
  have hlen : ∀ (x : Word), ∀ i ≤ x.length, ((step^[i]) x.reverse).length ≤ B x.length := by
    intro (x : Word) i _
    rw [hstep_drop]
    have hrx' : x.length ≤ B x.length := by simpa [B] using hlr x
    split_ifs
    · simp only [List.length_drop, List.length_reverse]; omega
    · have : (x.reverse.dropWhile (fun b => !b)).length ≤ x.reverse.length := dropWhile_length_le _ _
      exact this.trans (by simpa [B] using hrx')
  have hloop := polyTime_boundedLoop polyTime_reverse hstep polyTime_unaryLen hB hlen
  refine _root_.Complexity.polyTime_congr (fun x => ?_) (_root_.Complexity.polyTime_comp polyTime_reverse hloop)
  rw [norm_eq_reverse_dropWhile_reverse, hstep_drop]
  split_ifs with hall
  · have hnil : x.reverse.drop x.length = [] := List.drop_eq_nil_of_le (by simp)
    have hdw : x.reverse.dropWhile (fun b => !b) = [] :=
      dropWhile_not_eq_nil_of_all_false x.reverse (fun k hk => hall k (by simpa using hk))
    rw [hnil, hdw]
  · rfl

/-- Check whether `w` is a canonical `encodeNat` word (`(decodeNat w).isSome`). -/
def isValidEncodeNatWord (w : Word) : Word :=
  if (decodeNat w).isSome then [true] else []

theorem polyTime_isValidEncodeNat : _root_.Complexity.PolyTime isValidEncodeNatWord := by
  have hnotEmpty : _root_.Complexity.PolyTime (fun w => if !w.isEmpty then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun w => by cases w <;> simp)
      (polyTime_ite polyTime_isEmpty (polyTime_const []) (polyTime_const [true]))
  have hlastTrue : _root_.Complexity.PolyTime (fun w => if !w.isEmpty && ((w.reverse).head? == some true) then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun w => by
      cases w with
      | nil => simp
      | cons b bs =>
        cases hrev : (b :: bs).reverse with
        | nil => simp at hrev
        | cons d ds => cases d <;> simp [hrev])
      (polyTime_ite hnotEmpty (_root_.Complexity.polyTime_comp polyTime_headIsTrue polyTime_reverse) (polyTime_const []))
  have hcomb := polyTime_ite (polyTime_wordEq polyTime_id_fun (polyTime_const [false])) (polyTime_const [true]) hlastTrue
  refine _root_.Complexity.polyTime_congr (fun w => ?_) hcomb
  simp only [isValidEncodeNatWord, decodeNat_isSome_iff]
  by_cases h0 : w = [false]
  · simp [h0]
  · cases w with
    | nil => simp [h0]
    | cons b bs =>
      have hne : (b :: bs) ≠ [] := by simp
      have hlast_iff : (b :: bs).getLast? = some true ↔ (b :: bs).reverse.head? = some true := by
        rw [List.head?_reverse]
      cases hr : (b :: bs).reverse.head? with
      | none =>
        have hnil : (b :: bs).reverse = [] := List.head?_eq_none_iff.mp hr
        simp at hnil
      | some d =>
        cases d
        · have hnot : (b :: bs).getLast? ≠ some true := by
            intro ht; rw [hlast_iff, hr] at ht; simp at ht
          have h0' : ¬ (b = false ∧ bs = []) := by
            rintro ⟨rfl, rfl⟩; exact h0 rfl
          simp [h0', hr, hnot]
        · rw [← hlast_iff] at hr
          simp [h0, hne, hr]

private theorem bitsToNat_append (xs ys : Word) :
    bitsToNat (xs ++ ys) = bitsToNat xs + 2 ^ xs.length * bitsToNat ys := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    cases b <;> simp [bitsToNat, ih, pow_succ] <;> ring

/-- MSB-first lexicographic comparison on equal-length words. -/
def lexLt : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | b :: us, c :: vs => if b = c then lexLt us vs else !b && c

theorem bitsToNat_lt_iff_lexLt (a b : Word) (hlen : a.length = b.length) :
    bitsToNat a < bitsToNat b ↔ lexLt a.reverse b.reverse = true := by
  induction a using List.reverseRecOn generalizing b with
  | nil =>
    cases b with
    | nil => simp [bitsToNat, lexLt]
    | cons _ _ => simp at hlen
  | append_singleton a' x ih =>
    cases b using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton b' y =>
      have hlen' : a'.length = b'.length := by simp at hlen; omega
      have ha : bitsToNat (a' ++ [x]) = bitsToNat a' + x.toNat * 2 ^ a'.length := by
        cases x <;> simp [bitsToNat_append, bitsToNat]
      have hb : bitsToNat (b' ++ [y]) = bitsToNat b' + y.toNat * 2 ^ b'.length := by
        cases y <;> simp [bitsToNat_append, bitsToNat]
      have ha_lt : bitsToNat a' < 2 ^ a'.length := bitsToNat_lt_two_pow a'
      have hb_lt : bitsToNat b' < 2 ^ b'.length := bitsToNat_lt_two_pow b'
      rw [ha, hb, hlen']
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, lexLt]
      cases x <;> cases y
      · simp only [Bool.toNat_false, zero_mul, add_zero, lexLt, ↓reduceIte]
        exact ih b' hlen'
      · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, lexLt,
          Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
        exact ⟨fun _ => by simp, fun _ => ha_lt.trans_le (by rw [hlen']; exact Nat.le_add_left _ _)⟩
      · simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, lexLt,
          Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      · simp only [Bool.toNat_true, one_mul, lexLt, ↓reduceIte, Nat.add_lt_add_iff_right]
        exact ih b' hlen'

theorem polyTime_lexLt {f g : Word → Word} (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => if lexLt (f x) (g x) then [true] else []) := by
  let step : Word → Word := fun st =>
    let dec := fst st
    let uv := sndWord st
    let u := fst uv
    let v := sndWord uv
    if !dec.isEmpty then st
    else if !u.isEmpty then
      if !v.isEmpty then
        if !((if (match u with | true :: _ => [true] | _ => []) == (match v with | true :: _ => [true] | _ => []) then [true] else []).isEmpty) then
          pair [] (pair u.tail v.tail)
        else if !((if (match v with | true :: _ => [true] | _ => []) == [true] then [true] else []).isEmpty) then
          pair [true, true] (pair [] [])
        else
          pair [false] (pair [] [])
      else pair [false] (pair [] [])
    else pair [false] (pair [] [])
  let init : Word → Word := fun x => pair [] (pair (f x) (g x))
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun (polyTime_const []) (polyTime_pair_fun hf hg)
  have h_u : _root_.Complexity.PolyTime (fun s => fst (sndWord s)) :=
    _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have h_v : _root_.Complexity.PolyTime (fun s => sndWord (sndWord s)) :=
    _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have h_hu : _root_.Complexity.PolyTime (fun s => match fst (sndWord s) with | true :: _ => [true] | _ => []) :=
    _root_.Complexity.polyTime_comp polyTime_headIsTrue h_u
  have h_hv : _root_.Complexity.PolyTime (fun s => match sndWord (sndWord s) with | true :: _ => [true] | _ => []) :=
    _root_.Complexity.polyTime_comp polyTime_headIsTrue h_v
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_ite polyTime_fst polyTime_id_fun
      (polyTime_ite h_u
        (polyTime_ite h_v
          (polyTime_ite (polyTime_wordEq h_hu h_hv)
            (polyTime_pair_fun (polyTime_const []) (polyTime_pair_fun (_root_.Complexity.polyTime_comp polyTime_tail h_u) (_root_.Complexity.polyTime_comp polyTime_tail h_v)))
            (polyTime_ite (polyTime_wordEq h_hv (polyTime_const [true]))
              (polyTime_const (pair [true, true] (pair [] [])))
              (polyTime_const (pair [false] (pair [] [])))))
          (polyTime_const (pair [false] (pair [] []))))
        (polyTime_const (pair [false] (pair [] []))))
  have hcount : _root_.Complexity.PolyTime (fun x => List.replicate ((f x).length + 1) true) :=
    _root_.Complexity.polyTime_comp (polyTime_cons true) (_root_.Complexity.polyTime_comp polyTime_unaryLen hf)
  obtain ⟨cf, kf, hlf⟩ := _root_.Complexity.polyTime_output_length hf
  obtain ⟨cg, kg, hlg⟩ := _root_.Complexity.polyTime_output_length hg
  let B : Nat → Nat := fun n => 2 * _root_.Complexity.powerBound cf kf n + _root_.Complexity.powerBound cg kg n + 12
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power cf kf)).add
      (_root_.Complexity.PolynomialBound.power cg kg)).add (_root_.Complexity.PolynomialBound.constant 12)
  have hstep_nil : ∀ u v : Word,
      step (pair [] (pair u v)) =
        match u, v with
        | b :: us, c :: vs =>
          if b = c then pair [] (pair us vs)
          else if !b && c then pair [true, true] (pair [] [])
          else pair [false] (pair [] [])
        | _, _ => pair [false] (pair [] []) := by
    intro u v
    dsimp only [step]
    simp only [fst_pair, sndWord_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases u with
    | nil => simp
    | cons b us =>
      cases v with
      | nil => simp
      | cons c vs => cases b <;> cases c <;> simp
  have hstep_dec : ∀ d : Bool, ∀ ds u v : Word,
      step (pair (d :: ds) (pair u v)) = pair (d :: ds) (pair u v) := by
    intro d ds u v
    dsimp only [step]
    simp only [fst_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
  have hiter : ∀ (u v : Word) (i : ℕ),
      (step^[i]) (pair [] (pair u v)) =
        if u.length < i ∨ v.length < i ∨ (∃ k < i, u.take k = v.take k ∧ u[k]? ≠ v[k]?) then
          pair (if lexLt (u.take i) (v.take i) then [true, true] else [false]) (pair [] [])
        else
          pair [] (pair (u.drop i) (v.drop i)) := by
    intro u v i
    induction i generalizing u v with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ, Function.comp_apply]
      cases u with
      | nil =>
        rw [hstep_nil]
        have hfix : ∀ k, (step^[k]) (pair [false] (pair [] [])) = pair [false] (pair [] []) := by
          intro k; induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk, hstep_dec]
        rw [hfix i]
        simp [lexLt]
      | cons b us =>
        cases v with
        | nil =>
          rw [hstep_nil]
          have hfix : ∀ k, (step^[k]) (pair [false] (pair [] [])) = pair [false] (pair [] []) := by
            intro k; induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk, hstep_dec]
          rw [hfix i]
          simp [lexLt]
        | cons c vs =>
          rw [hstep_nil]
          dsimp only
          by_cases hbc : b = c
          · subst c
            rw [if_pos rfl, ih us vs]
            by_cases h1 : us.length < i ∨ vs.length < i ∨ ∃ k < i, us.take k = vs.take k ∧ us[k]? ≠ vs[k]?
            · have h2 : (b :: us).length < i + 1 ∨ (b :: vs).length < i + 1 ∨
                  ∃ k < i + 1, (b :: us).take k = (b :: vs).take k ∧ (b :: us)[k]? ≠ (b :: vs)[k]? := by
                rcases h1 with hlt | hlt | ⟨k, hk, htk, hne⟩
                · left; simp; omega
                · right; left; simp; omega
                · right; right; refine ⟨k + 1, by omega, ?_, ?_⟩
                  · simp [htk]
                  · simpa using hne
              rw [if_pos h1, if_pos h2]
              simp [lexLt]
            · have h2 : ¬ ((b :: us).length < i + 1 ∨ (b :: vs).length < i + 1 ∨
                  ∃ k < i + 1, (b :: us).take k = (b :: vs).take k ∧ (b :: us)[k]? ≠ (b :: vs)[k]?) := by
                intro hh; apply h1
                rcases hh with hlt | hlt | ⟨k, hk, htk, hne⟩
                · left; simp at hlt; omega
                · right; left; simp at hlt; omega
                · right; right
                  cases k with
                  | zero => simp at hne
                  | succ k =>
                    refine ⟨k, by omega, ?_, ?_⟩
                    · simp at htk; exact htk
                    · simpa using hne
              rw [if_neg h1, if_neg h2]
              simp
          · rw [if_neg hbc]
            have hfix : ∀ s : Word, step s = s → ∀ k, (step^[k]) s = s := by
              intro s hs k
              induction k with
              | zero => rfl
              | succ k ihk => rw [Function.iterate_succ_apply', ihk, hs]
            have hcond : (b :: us).length < i + 1 ∨ (c :: vs).length < i + 1 ∨
                ∃ k < i + 1, (b :: us).take k = (c :: vs).take k ∧ (b :: us)[k]? ≠ (c :: vs)[k]? := by
              right; right; refine ⟨0, Nat.succ_pos i, rfl, ?_⟩; simp [hbc]
            rw [if_pos hcond]
            cases b <;> cases c
            · exact absurd rfl hbc
            · simp only [Bool.not_false, Bool.and_true, ↓reduceIte]
              rw [hfix _ (hstep_dec true [true] [] [])]
              simp [lexLt]
            · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [hfix _ (hstep_dec false [] [] [])]
              simp [lexLt]
            · exact absurd rfl hbc
  have hlen : ∀ x i, i ≤ (f x).length + 1 → ((step^[i]) (init x)).length ≤ B x.length := by
    intro x i _
    dsimp only [init]
    rw [hiter]
    have hf_le := hlf x
    have hg_le := hlg x
    split_ifs <;> simp only [length_pair, List.length_cons, List.length_nil, List.length_drop, B] <;> omega
  have hloop := polyTime_boundedLoop hinit hstep hcount hB hlen
  refine _root_.Complexity.polyTime_congr (fun x => ?_) (_root_.Complexity.polyTime_comp polyTime_headIsTrue (_root_.Complexity.polyTime_comp polyTime_fst hloop))
  dsimp only [init]
  rw [hiter]
  have hcond : (f x).length < (f x).length + 1 ∨ (g x).length < (f x).length + 1 ∨
      ∃ k < (f x).length + 1, (f x).take k = (g x).take k ∧ (f x)[k]? ≠ (g x)[k]? := Or.inl (by omega)
  rw [if_pos hcond, fst_pair]
  have htake_f : (f x).take ((f x).length + 1) = f x := List.take_of_length_le (by omega)
  have hlex_eq : lexLt ((f x).take ((f x).length + 1)) ((g x).take ((f x).length + 1)) = lexLt (f x) (g x) := by
    rw [htake_f]
    suffices h : ∀ (u v : Word) (n : ℕ), u.length < n → lexLt u (v.take n) = lexLt u v from h (f x) (g x) ((f x).length + 1) (by omega)
    intro u v n hu
    induction u generalizing v n with
    | nil => cases v <;> cases n <;> simp [lexLt]
    | cons b us ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
        cases v with
        | nil => simp [lexLt]
        | cons c vs =>
          simp only [List.take_succ_cons, lexLt]
          by_cases hbc : b = c
          · simp [hbc, ih vs n (by simp at hu; omega)]
          · simp [hbc]
  rw [hlex_eq]
  cases lexLt (f x) (g x) <;> simp

/-- Strict inequality on valid `encodeNat` words (`bitsToNat a < bitsToNat b`), returned as `[true]` or `[]`. -/
def binLtWord (a b : Word) : Word :=
  if a.length < b.length ∨ (a.length = b.length ∧ lexLt a.reverse b.reverse) then [true] else []

theorem binLtWord_encodeNat_iff (m n : ℕ) :
    binLtWord (encodeNat m) (encodeNat n) = [true] ↔ m < n := by
  have hm : bitsToNat (encodeNat m) = m := natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ m)
  have hn : bitsToNat (encodeNat n) = n := natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ n)
  have hlen_m : (encodeNat m).length = m.log2 + 1 := length_encodeNat m
  have hlen_n : (encodeNat n).length = n.log2 + 1 := length_encodeNat n
  have hlt_iff : (encodeNat m).length < (encodeNat n).length ∨
      ((encodeNat m).length = (encodeNat n).length ∧ lexLt (encodeNat m).reverse (encodeNat n).reverse = true) ↔ m < n := by
    constructor
    · rintro (hlt | ⟨heq, hlex⟩)
      · rw [hlen_m, hlen_n] at hlt
        have hn_pos : 0 < n := by
          by_contra hz
          have : n = 0 := by omega
          subst n; simp at hlt
        have hm_lt : m < 2 ^ (m.log2 + 1) := lt_two_pow_log2_succ m
        have hpow : 2 ^ (m.log2 + 1) ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        have hn_ge : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn_pos.ne'
        omega
      · rw [← hm, ← hn]
        exact (bitsToNat_lt_iff_lexLt _ _ heq).mpr hlex
    · intro hmn
      have hlog : m.log2 ≤ n.log2 := by
        by_cases hm0 : m = 0
        · simp [hm0]
        · have h1 : 2 ^ m.log2 ≤ m := Nat.log2_self_le hm0
          have h2 : 2 ^ m.log2 ≤ n := h1.trans hmn.le
          exact (Nat.le_log2 (by omega)).mpr h2
      rcases Nat.lt_or_eq_of_le hlog with hlt | heq
      · left; omega
      · right
        have hlen_eq : (encodeNat m).length = (encodeNat n).length := by omega
        refine ⟨hlen_eq, (bitsToNat_lt_iff_lexLt _ _ hlen_eq).mp ?_⟩
        rw [hm, hn]; exact hmn
  dsimp only [binLtWord]
  split_ifs with h
  · simp [hlt_iff.mp h]
  · simp [mt hlt_iff.mpr h]

theorem polyTime_binLt {f g : Word → Word} (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => binLtWord (f x) (g x)) := by
  have hltLen : _root_.Complexity.PolyTime (fun x => if (f x).length < (g x).length then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun x => by simp [Nat.succ_le_iff])
      (polyTime_lenLe (_root_.Complexity.polyTime_comp (polyTime_cons true) hf) hg)
  have heqLen : _root_.Complexity.PolyTime (fun x => if (f x).length = (g x).length then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun x => by
      by_cases h1 : (f x).length ≤ (g x).length <;> by_cases h2 : (g x).length ≤ (f x).length <;>
        simp [h1, h2, show (f x).length = (g x).length ↔ (f x).length ≤ (g x).length ∧ (g x).length ≤ (f x).length by omega])
      (polyTime_ite (polyTime_lenLe hf hg) (polyTime_lenLe hg hf) (polyTime_const []))
  have hlex : _root_.Complexity.PolyTime (fun x => if lexLt (f x).reverse (g x).reverse then [true] else []) :=
    polyTime_lexLt (_root_.Complexity.polyTime_comp polyTime_reverse hf) (_root_.Complexity.polyTime_comp polyTime_reverse hg)
  refine _root_.Complexity.polyTime_congr (fun x => ?_)
    (polyTime_ite hltLen (polyTime_const [true]) (polyTime_ite heqLen hlex (polyTime_const [])))
  dsimp only [binLtWord]
  by_cases h1 : (f x).length < (g x).length <;>
    by_cases h2 : (f x).length = (g x).length <;>
    by_cases h3 : lexLt (f x).reverse (g x).reverse = true <;>
    simp [h1, h2, h3]

end BinaryHelpers

/-! ## 4. Cook–Levin Transfer: `_root_.Complexity.SAT.ExactThreeSAT` → `AlgebraicOrbits.threeSATLang` -/

section ExactThreeSATToThreeSAT

open SLC.Complexity.AlgebraicOrbits
open SLC.Periodic

/-- Fixed unsatisfiable 3-SAT word used as the image of malformed / non-Exact3SAT inputs. -/
def badThreeSATWord : Word :=
  encodeFormula3SAT ⟨1, 2, dummyFalseFormula⟩

/-- Pop one `_root_.Complexity.SAT.Literal` from `r`, returning
`pair [true] (pair (encodeLiteral (v, p)) (pair (unary (v + 1)) rest'))` or `[]`. -/
def popOneLitWord (r : Word) : Word :=
  match _root_.Complexity.SAT.readLiteral r with
  | some (l, rest') =>
    pair [true] (pair (encodeLiteral (l.var, l.positive)) (pair (unary (l.var + 1)) rest'))
  | none => []

theorem polyTime_popOneLit : _root_.Complexity.PolyTime popOneLitWord := by
  let pPop : Word → Word := fun r => popUnaryWord r.tail
  let hpPop : _root_.Complexity.PolyTime pPop :=
    _root_.Complexity.polyTime_comp polyTime_popUnary polyTime_tail
  let vUnary : Word → Word := fun r => fst (sndWord (pPop r))
  let rRest : Word → Word := fun r => sndWord (sndWord (pPop r))
  have hvUnary : _root_.Complexity.PolyTime vUnary :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hpPop)
  have hrRest : _root_.Complexity.PolyTime rRest :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hpPop)
  let vBin : Word → Word := fun r => unaryToEncodeNatWord (vUnary r)
  have hvBin : _root_.Complexity.PolyTime vBin :=
    _root_.Complexity.polyTime_comp polyTime_unaryToEncodeNat hvUnary
  let litCode : Word → Word := fun r =>
    if !(match r with | true :: _ => [true] | _ => []).isEmpty then true :: vBin r else false :: vBin r
  have hlitCode : _root_.Complexity.PolyTime litCode :=
    polyTime_ite polyTime_headIsTrue
      (_root_.Complexity.polyTime_comp (polyTime_cons true) hvBin)
      (_root_.Complexity.polyTime_comp (polyTime_cons false) hvBin)
  have hokRes : _root_.Complexity.PolyTime (fun r => pair [true] (pair (litCode r) (pair (true :: vUnary r) (rRest r)))) :=
    polyTime_pair_fun (polyTime_const [true])
      (polyTime_pair_fun hlitCode
        (polyTime_pair_fun (_root_.Complexity.polyTime_comp (polyTime_cons true) hvUnary) hrRest))
  have hfull := polyTime_ite polyTime_id_fun
    (polyTime_ite hpPop hokRes (polyTime_const []))
    (polyTime_const [])
  refine _root_.Complexity.polyTime_congr (fun r => ?_) hfull
  cases r with
  | nil => simp [popOneLitWord, _root_.Complexity.SAT.readLiteral]
  | cons b tail =>
    dsimp only [popOneLitWord, _root_.Complexity.SAT.readLiteral, pPop, vUnary, rRest, litCode, vBin]
    simp only [List.tail_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    cases hn : _root_.Complexity.SAT.readNat tail with
    | none =>
      simp only [hn, popUnaryWord, Option.bind_eq_bind, Option.bind_none, List.isEmpty_nil,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    | some p =>
      rcases p with ⟨v, rest'⟩
      simp only [hn, popUnaryWord, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        fst_pair, sndWord_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      have hu : unaryToEncodeNatWord (List.replicate v true) = encodeNat v :=
        unaryToEncodeNatWord_unary v
      cases b <;> simp [encodeLiteral, hu, List.replicate_succ, unary]

private theorem log2_le_self (n : ℕ) : n.log2 ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 2 ≤ n
    · have hd : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have := ih (n / 2) hd
      rw [Nat.log2_def, if_pos h]
      omega
    · rw [Nat.log2_def, if_neg h]
      omega

/-- Parse one exact-3-SAT clause with distinct variables from the front of `rest`.
Returns `pair [true] (pair r3 (pair (unary maxVar) cl3))` or `[]`. -/
def parseOneClauseWord (rest : Word) : Word :=
  match _root_.Complexity.SAT.readNat rest with
  | some (3, r0) =>
    match _root_.Complexity.SAT.readLiteral r0 with
    | some (l0, r1) =>
      match _root_.Complexity.SAT.readLiteral r1 with
      | some (l1, r2) =>
        match _root_.Complexity.SAT.readLiteral r2 with
        | some (l2, r3) =>
          if l0.var ≠ l1.var ∧ l0.var ≠ l2.var ∧ l1.var ≠ l2.var then
            let m := max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))
            let cl3 := encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))
            pair [true] (pair r3 (pair (unary m) cl3))
          else []
        | none => []
      | none => []
    | none => []
  | _ => []

private theorem polyTime_maxUnary {f g : Word → Word} (hf : _root_.Complexity.PolyTime f) (hg : _root_.Complexity.PolyTime g) :
    _root_.Complexity.PolyTime (fun x => if (f x).length ≤ (g x).length then g x else f x) :=
  _root_.Complexity.polyTime_congr
    (fun x => by by_cases h : (f x).length ≤ (g x).length <;> simp [h])
    (polyTime_ite (polyTime_lenLe hf hg) hg hf)

theorem polyTime_parseOneClause : _root_.Complexity.PolyTime parseOneClauseWord := by
  let pLen := popUnaryWord
  let r0 : Word → Word := fun w => sndWord (sndWord (pLen w))
  let q0 : Word → Word := fun w => popOneLitWord (r0 w)
  let e0 : Word → Word := fun w => fst (sndWord (q0 w))
  let u0 : Word → Word := fun w => fst (sndWord (sndWord (q0 w)))
  let r1 : Word → Word := fun w => sndWord (sndWord (sndWord (q0 w)))
  let q1 : Word → Word := fun w => popOneLitWord (r1 w)
  let e1 : Word → Word := fun w => fst (sndWord (q1 w))
  let u1 : Word → Word := fun w => fst (sndWord (sndWord (q1 w)))
  let r2 : Word → Word := fun w => sndWord (sndWord (sndWord (q1 w)))
  let q2 : Word → Word := fun w => popOneLitWord (r2 w)
  let e2 : Word → Word := fun w => fst (sndWord (q2 w))
  let u2 : Word → Word := fun w => fst (sndWord (sndWord (q2 w)))
  let r3 : Word → Word := fun w => sndWord (sndWord (sndWord (q2 w)))
  have hpLen : _root_.Complexity.PolyTime pLen := polyTime_popUnary
  have hr0 : _root_.Complexity.PolyTime r0 :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hpLen)
  have hq0 : _root_.Complexity.PolyTime q0 := _root_.Complexity.polyTime_comp polyTime_popOneLit hr0
  have he0 : _root_.Complexity.PolyTime e0 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hq0)
  have hu0 : _root_.Complexity.PolyTime u0 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq0))
  have hr1 : _root_.Complexity.PolyTime r1 :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq0))
  have hq1 : _root_.Complexity.PolyTime q1 := _root_.Complexity.polyTime_comp polyTime_popOneLit hr1
  have he1 : _root_.Complexity.PolyTime e1 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hq1)
  have hu1 : _root_.Complexity.PolyTime u1 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq1))
  have hr2 : _root_.Complexity.PolyTime r2 :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq1))
  have hq2 : _root_.Complexity.PolyTime q2 := _root_.Complexity.polyTime_comp polyTime_popOneLit hr2
  have he2 : _root_.Complexity.PolyTime e2 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hq2)
  have hu2 : _root_.Complexity.PolyTime u2 :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq2))
  have hr3 : _root_.Complexity.PolyTime r3 :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hq2))
  let m01 : Word → Word := fun w => if (u1 w).length ≤ (u2 w).length then u2 w else u1 w
  let mAll : Word → Word := fun w => if (u0 w).length ≤ (m01 w).length then m01 w else u0 w
  have hm01 : _root_.Complexity.PolyTime m01 := polyTime_maxUnary hu1 hu2
  have hmAll : _root_.Complexity.PolyTime mAll := polyTime_maxUnary hu0 hm01
  let okOut : Word → Word := fun w =>
    pair [true] (pair (r3 w) (pair (mAll w) (pair (e0 w) (pair (e1 w) (e2 w)))))
  have hokOut : _root_.Complexity.PolyTime okOut :=
    polyTime_pair_fun (polyTime_const [true])
      (polyTime_pair_fun hr3 (polyTime_pair_fun hmAll (polyTime_pair_fun he0 (polyTime_pair_fun he1 he2))))
  let lenIs3 : Word → Word := fun w => if fst (sndWord (pLen w)) == [true, true, true] then [true] else []
  have hlenIs3 : _root_.Complexity.PolyTime lenIs3 :=
    polyTime_wordEq (_root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hpLen))
      (polyTime_const [true, true, true])
  let body :=
    polyTime_ite hpLen
      (polyTime_ite hlenIs3
        (polyTime_ite hq0
          (polyTime_ite hq1
            (polyTime_ite hq2
              (polyTime_ite (polyTime_wordEq hu0 hu1) (polyTime_const [])
                (polyTime_ite (polyTime_wordEq hu0 hu2) (polyTime_const [])
                  (polyTime_ite (polyTime_wordEq hu1 hu2) (polyTime_const []) hokOut)))
              (polyTime_const []))
            (polyTime_const []))
          (polyTime_const []))
        (polyTime_const []))
      (polyTime_const [])
  refine _root_.Complexity.polyTime_congr (fun w => ?_) body
  dsimp only [parseOneClauseWord]
  cases hn : _root_.Complexity.SAT.readNat w with
  | none =>
    simp only [pLen, popUnaryWord, hn, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | some p =>
    rcases p with ⟨k, r0w⟩
    have hpLen_eq : pLen w = pair [true] (pair (List.replicate k true) r0w) := by
      simp [pLen, popUnaryWord, hn]
    have hr0_eq : r0 w = r0w := by
      dsimp only [r0]; rw [hpLen_eq, sndWord_pair, sndWord_pair]
    by_cases hk3 : k = 3
    · subst k
      have hlen3_eq : lenIs3 w = [true] := by
        dsimp only [lenIs3]; rw [hpLen_eq, sndWord_pair, fst_pair]; rfl
      simp only [hpLen_eq, hlen3_eq, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      cases hl0 : _root_.Complexity.SAT.readLiteral r0w with
      | none =>
        have hq0_eq : q0 w = [] := by simp [q0, hr0_eq, popOneLitWord, hl0]
        simp [hq0_eq, hl0]
      | some p0 =>
        rcases p0 with ⟨l0, r1w⟩
        have hq0_eq : q0 w = pair [true] (pair (encodeLiteral (l0.var, l0.positive)) (pair (unary (l0.var + 1)) r1w)) := by
          simp [q0, hr0_eq, popOneLitWord, hl0]
        have he0_eq : e0 w = encodeLiteral (l0.var, l0.positive) := by
          dsimp only [e0]; rw [hq0_eq, sndWord_pair, fst_pair]
        have hu0_eq : u0 w = unary (l0.var + 1) := by
          dsimp only [u0]; rw [hq0_eq, sndWord_pair, sndWord_pair, fst_pair]
        have hr1_eq : r1 w = r1w := by
          dsimp only [r1]; rw [hq0_eq, sndWord_pair, sndWord_pair, sndWord_pair]
        simp only [hq0_eq, hl0, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
        cases hl1 : _root_.Complexity.SAT.readLiteral r1w with
        | none =>
          have hq1_eq : q1 w = [] := by simp [q1, hr1_eq, popOneLitWord, hl1]
          simp [hq1_eq, hl1]
        | some p1 =>
          rcases p1 with ⟨l1, r2w⟩
          have hq1_eq : q1 w = pair [true] (pair (encodeLiteral (l1.var, l1.positive)) (pair (unary (l1.var + 1)) r2w)) := by
            simp [q1, hr1_eq, popOneLitWord, hl1]
          have he1_eq : e1 w = encodeLiteral (l1.var, l1.positive) := by
            dsimp only [e1]; rw [hq1_eq, sndWord_pair, fst_pair]
          have hu1_eq : u1 w = unary (l1.var + 1) := by
            dsimp only [u1]; rw [hq1_eq, sndWord_pair, sndWord_pair, fst_pair]
          have hr2_eq : r2 w = r2w := by
            dsimp only [r2]; rw [hq1_eq, sndWord_pair, sndWord_pair, sndWord_pair]
          simp only [hq1_eq, hl1, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
          cases hl2 : _root_.Complexity.SAT.readLiteral r2w with
          | none =>
            have hq2_eq : q2 w = [] := by simp [q2, hr2_eq, popOneLitWord, hl2]
            simp [hq2_eq, hl2]
          | some p2 =>
            rcases p2 with ⟨l2, r3w⟩
            have hq2_eq : q2 w = pair [true] (pair (encodeLiteral (l2.var, l2.positive)) (pair (unary (l2.var + 1)) r3w)) := by
              simp [q2, hr2_eq, popOneLitWord, hl2]
            have he2_eq : e2 w = encodeLiteral (l2.var, l2.positive) := by
              dsimp only [e2]; rw [hq2_eq, sndWord_pair, fst_pair]
            have hu2_eq : u2 w = unary (l2.var + 1) := by
              dsimp only [u2]; rw [hq2_eq, sndWord_pair, sndWord_pair, fst_pair]
            have hr3_eq : r3 w = r3w := by
              dsimp only [r3]; rw [hq2_eq, sndWord_pair, sndWord_pair, sndWord_pair]
            simp only [hq2_eq, hl2, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
            rw [hu0_eq, hu1_eq, hu2_eq]
            have heq01 : (unary (l0.var + 1) == unary (l1.var + 1)) = decide (l0.var = l1.var) := by
              by_cases h : l0.var = l1.var <;> simp [h, unary_injective.eq_iff]
            have heq02 : (unary (l0.var + 1) == unary (l2.var + 1)) = decide (l0.var = l2.var) := by
              by_cases h : l0.var = l2.var <;> simp [h, unary_injective.eq_iff]
            have heq12 : (unary (l1.var + 1) == unary (l2.var + 1)) = decide (l1.var = l2.var) := by
              by_cases h : l1.var = l2.var <;> simp [h, unary_injective.eq_iff]
            rw [heq01, heq02, heq12]
            by_cases h01 : l0.var = l1.var
            · simp [h01]
            · by_cases h02 : l0.var = l2.var
              · simp [h01, h02]
              · by_cases h12 : l1.var = l2.var
                · simp [h01, h02, h12]
                · simp only [h01, h02, h12, decide_false, Bool.false_eq_true, ↓reduceIte,
                    List.isEmpty_nil, Bool.not_true, ne_eq, not_false_eq_true, and_self]
                  simp only [okOut, mAll, m01, hr3_eq, he0_eq, he1_eq, he2_eq, hu0_eq, hu1_eq, hu2_eq,
                    length_unary, encodeClause3]
                  congr 3
                  simp only [unary]
                  by_cases hA : l1.var + 1 ≤ l2.var + 1 <;> by_cases hB : l0.var + 1 ≤ max (l1.var + 1) (l2.var + 1) <;>
                    simp [hA, hB, Nat.max_def] <;> split_ifs <;> congr 1
    · have hk_ne : List.replicate k true ≠ [true, true, true] := by
        intro h
        have hl := congrArg List.length h
        simp at hl
        exact hk3 hl
      have hlen3_eq : lenIs3 w = [] := by
        dsimp only [lenIs3]; rw [hpLen_eq, sndWord_pair, fst_pair]; simp [hk_ne]
      have hk3_match : (match some (k, r0w) with
          | some (3, r0) =>
            match _root_.Complexity.SAT.readLiteral r0 with
            | some (l0, r1) =>
              match _root_.Complexity.SAT.readLiteral r1 with
              | some (l1, r2) =>
                match _root_.Complexity.SAT.readLiteral r2 with
                | some (l2, r3) =>
                  if l0.var ≠ l1.var ∧ l0.var ≠ l2.var ∧ l1.var ≠ l2.var then
                    let m := max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))
                    let cl3 := encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))
                    pair [true] (pair r3 (pair (unary m) cl3))
                  else []
                | none => []
              | none => []
            | none => []
          | _ => []) = [] := by
        cases k with
        | zero => rfl
        | succ k => cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => cases k with | zero => exact (hk3 rfl).elim | succ k => rfl
      simp only [hpLen_eq, hlen3_eq, List.isEmpty_cons, List.isEmpty_nil, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, hk3_match]
      split_ifs <;> rfl

/-- Pure recursive clause-list parser for `exact3SATTo3SAT`. -/
def parseClauses3 : ℕ → Word → ℕ → List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) →
    Option (ℕ × List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
  | 0, rest, maxVar, acc => if rest = [] then some (maxVar, acc) else none
  | c + 1, rest, maxVar, acc =>
    match _root_.Complexity.SAT.readNat rest with
    | some (3, r0) =>
      match _root_.Complexity.SAT.readLiteral r0 with
      | some (l0, r1) =>
        match _root_.Complexity.SAT.readLiteral r1 with
        | some (l1, r2) =>
          match _root_.Complexity.SAT.readLiteral r2 with
          | some (l2, r3) =>
            if l0.var ≠ l1.var ∧ l0.var ≠ l2.var ∧ l1.var ≠ l2.var then
              let m := max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))
              let cl := ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))
              parseClauses3 c r3 m (cl :: acc)
            else none
          | none => none
        | none => none
      | none => none
    | _ => none

private theorem parseClauses3_bounds (c : ℕ) (rest : Word) (maxVar : ℕ)
    (acc : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    {sBound : ℕ} {cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))}
    (h : parseClauses3 c rest maxVar acc = some (sBound, cls))
    (hacc : ∀ cl ∈ acc, cl.1.1 < maxVar ∧ cl.2.1.1 < maxVar ∧ cl.2.2.1 < maxVar) :
    maxVar ≤ sBound ∧ ∀ cl ∈ cls, cl.1.1 < sBound ∧ cl.2.1.1 < sBound ∧ cl.2.2.1 < sBound := by
  induction c generalizing rest maxVar acc with
  | zero =>
    simp only [parseClauses3] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact ⟨le_rfl, hacc⟩
    · simp at h
  | succ c ih =>
    unfold parseClauses3 at h
    cases hn : _root_.Complexity.SAT.readNat rest with
    | none => simp [hn] at h
    | some p =>
      rcases p with ⟨k, r0⟩
      cases k with
      | zero => simp [hn] at h
      | succ k => cases k with
        | zero => simp [hn] at h
        | succ k => cases k with
          | zero => simp [hn] at h
          | succ k => cases k with
            | succ k => simp [hn] at h
            | zero =>
              simp only [hn] at h
              cases hl0 : _root_.Complexity.SAT.readLiteral r0 with
              | none => simp [hl0] at h
              | some p0 =>
                rcases p0 with ⟨l0, r1⟩
                simp only [hl0] at h
                cases hl1 : _root_.Complexity.SAT.readLiteral r1 with
                | none => simp [hl1] at h
                | some p1 =>
                  rcases p1 with ⟨l1, r2⟩
                  simp only [hl1] at h
                  cases hl2 : _root_.Complexity.SAT.readLiteral r2 with
                  | none => simp [hl2] at h
                  | some p2 =>
                    rcases p2 with ⟨l2, r3⟩
                    simp only [hl2] at h
                    split at h
                    · rename_i hdist
                      set m := max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))
                      have hm_ge : maxVar ≤ m := le_max_left _ _
                      have hacc' : ∀ cl ∈ (((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive)) :: acc),
                          cl.1.1 < m ∧ cl.2.1.1 < m ∧ cl.2.2.1 < m := by
                        intro cl hcl
                        rcases List.mem_cons.mp hcl with rfl | hcl
                        · dsimp only; refine ⟨?_, ?_, ?_⟩ <;> omega
                        · exact ⟨lt_of_lt_of_le (hacc cl hcl).1 hm_ge,
                            lt_of_lt_of_le (hacc cl hcl).2.1 hm_ge,
                            lt_of_lt_of_le (hacc cl hcl).2.2 hm_ge⟩
                      obtain ⟨hle, hcls⟩ := ih r3 m _ h hacc'
                      exact ⟨hm_ge.trans hle, hcls⟩
                    · simp at h

private def clsToFormula {s : ℕ} (cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    (hb : ∀ cl ∈ cls, cl.1.1 < s ∧ cl.2.1.1 < s ∧ cl.2.2.1 < s) :
    Periodic.Formula s cls.length where
  var j l :=
    match l with
    | ⟨0, _⟩ => ⟨cls[j.val].1.1, (hb cls[j.val] (List.getElem_mem j.isLt)).1⟩
    | ⟨1, _⟩ => ⟨cls[j.val].2.1.1, (hb cls[j.val] (List.getElem_mem j.isLt)).2.1⟩
    | ⟨2, _⟩ => ⟨cls[j.val].2.2.1, (hb cls[j.val] (List.getElem_mem j.isLt)).2.2⟩
  goal j l :=
    match l with
    | ⟨0, _⟩ => cls[j.val].1.2
    | ⟨1, _⟩ => cls[j.val].2.1.2
    | ⟨2, _⟩ => cls[j.val].2.2.2

private theorem encodeFormula3SAT_clsToFormula {s : ℕ}
    (cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    (hb : ∀ cl ∈ cls, cl.1.1 < s ∧ cl.2.1.1 < s ∧ cl.2.2.1 < s) :
    encodeFormula3SAT ⟨s, cls.length, clsToFormula cls hb⟩ =
      pair (unary s) (encodeList encodeClause3 cls) := by
  unfold encodeFormula3SAT
  congr 1
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [clsToFormula]

/-- Total polynomial-time reduction `_root_.Complexity.SAT.ExactThreeSAT` → `AlgebraicOrbits.threeSATLang`. -/
def exact3SATTo3SAT (w : Word) : Word :=
  match _root_.Complexity.SAT.readNat w with
  | some (c, rest0) =>
    match parseClauses3 c rest0 0 [] with
    | some (sBound, cls) => pair (unary (max sBound 1)) (encodeList encodeClause3 cls)
    | none => badThreeSATWord
  | none => badThreeSATWord

private theorem parseClauses3_step_length {rest r3 : Word} {m : ℕ} {cl3 : Word}
    (h : parseOneClauseWord rest = pair [true] (pair r3 (pair (unary m) cl3))) :
    r3.length + 10 ≤ rest.length ∧ m ≤ rest.length - r3.length ∧ cl3.length ≤ 2 * (rest.length - r3.length) := by
  dsimp only [parseOneClauseWord] at h
  cases hn : _root_.Complexity.SAT.readNat rest with
  | none => simp [hn] at h
  | some p =>
    rcases p with ⟨k, r0⟩
    cases k with
    | zero => simp [hn] at h
    | succ k => cases k with
      | zero => simp [hn] at h
      | succ k => cases k with
        | zero => simp [hn] at h
        | succ k => cases k with
          | succ k => simp [hn] at h
          | zero =>
            simp only [hn] at h
            cases hl0 : _root_.Complexity.SAT.readLiteral r0 with
            | none => simp [hl0] at h
            | some p0 =>
              rcases p0 with ⟨l0, r1⟩
              simp only [hl0] at h
              cases hl1 : _root_.Complexity.SAT.readLiteral r1 with
              | none => simp [hl1] at h
              | some p1 =>
                rcases p1 with ⟨l1, r2⟩
                simp only [hl1] at h
                cases hl2 : _root_.Complexity.SAT.readLiteral r2 with
                | none => simp [hl2] at h
                | some p2 =>
                  rcases p2 with ⟨l2, r3'⟩
                  simp only [hl2] at h
                  split at h
                  · rename_i hdist
                    have hrest := _root_.Complexity.SAT.readNat_eq_some hn
                    have hr0 := _root_.Complexity.SAT.readLiteral_eq_some hl0
                    have hr1 := _root_.Complexity.SAT.readLiteral_eq_some hl1
                    have hr2 := _root_.Complexity.SAT.readLiteral_eq_some hl2
                    have hlen_sum : rest.length = 4 + (l0.var + 2) + (l1.var + 2) + (l2.var + 2) + r3'.length := by
                      have h1 := congrArg List.length hrest
                      have h2 := congrArg List.length hr0
                      have h3 := congrArg List.length hr1
                      have h4 := congrArg List.length hr2
                      simp only [List.length_append, _root_.Complexity.SATBounds.writeNat_length,
                        _root_.Complexity.SAT.encodeLiteral, List.length_cons] at h1 h2 h3 h4
                      omega
                    have h_unpair1 : ∀ {a1 b1 a2 b2 : Word}, pair a1 b1 = pair a2 b2 → a1 = a2 ∧ b1 = b2 := by
                      intro a1 b1 a2 b2 heq
                      have := congrArg unpair heq
                      simpa using this
                    have hp_eq := h_unpair1 h
                    have hr3_eq : r3 = r3' := (h_unpair1 hp_eq.2).1.symm
                    have hm_eq : m = max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)) :=
                      (unary_injective (h_unpair1 (h_unpair1 hp_eq.2).2).1).symm
                    have hcl_eq : cl3 = encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive)) :=
                      (h_unpair1 (h_unpair1 hp_eq.2).2).2.symm
                    subst hr3_eq; subst hm_eq; subst hcl_eq
                    have hlog0 : l0.var.log2 ≤ l0.var := log2_le_self _
                    have hlog1 : l1.var.log2 ≤ l1.var := log2_le_self _
                    have hlog2 : l2.var.log2 ≤ l2.var := log2_le_self _
                    have hcl_len : (encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))).length =
                        2 * (l0.var.log2 + 2) + 2 + (2 * (l1.var.log2 + 2) + 2 + (l2.var.log2 + 2)) := by
                      simp [encodeClause3, encodeLiteral, length_pair]; omega
                    refine ⟨by omega, by omega, by omega⟩
                  · simp at h

theorem polyTime_exact3SATTo3SAT : _root_.Complexity.PolyTime exact3SATTo3SAT := by
  let step : Word → Word := fun st =>
    let ok := fst st
    let rest := fst (sndWord st)
    let maxVar := fst (sndWord (sndWord st))
    let revCls := sndWord (sndWord (sndWord st))
    let failSt := pair [] (pair [] (pair [] []))
    if !ok.isEmpty then
      let p := parseOneClauseWord rest
      if !p.isEmpty then
        let r3 := fst (sndWord p)
        let mCl := fst (sndWord (sndWord p))
        let cl3 := sndWord (sndWord (sndWord p))
        let maxVar' := if maxVar.length ≤ mCl.length then mCl else maxVar
        pair [true] (pair r3 (pair maxVar' (pair cl3 revCls)))
      else failSt
    else failSt
  have h_rest : _root_.Complexity.PolyTime (fun st => fst (sndWord st)) :=
    _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have h_maxVar : _root_.Complexity.PolyTime (fun st => fst (sndWord (sndWord st))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd polyTime_snd)
  have h_revCls : _root_.Complexity.PolyTime (fun st => sndWord (sndWord (sndWord st))) :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd polyTime_snd)
  have h_p : _root_.Complexity.PolyTime (fun st => parseOneClauseWord (fst (sndWord st))) :=
    _root_.Complexity.polyTime_comp polyTime_parseOneClause h_rest
  have h_r3 : _root_.Complexity.PolyTime (fun st => fst (sndWord (parseOneClauseWord (fst (sndWord st))))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd h_p)
  have h_mCl : _root_.Complexity.PolyTime (fun st => fst (sndWord (sndWord (parseOneClauseWord (fst (sndWord st)))))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd h_p))
  have h_cl3 : _root_.Complexity.PolyTime (fun st => sndWord (sndWord (sndWord (parseOneClauseWord (fst (sndWord st)))))) :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd h_p))
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_ite polyTime_fst
      (polyTime_ite h_p
        (polyTime_pair_fun (polyTime_const [true])
          (polyTime_pair_fun h_r3
            (polyTime_pair_fun (polyTime_maxUnary h_maxVar h_mCl) (polyTime_pair_fun h_cl3 h_revCls))))
        (polyTime_const (pair [] (pair [] (pair [] [])))))
      (polyTime_const (pair [] (pair [] (pair [] []))))
  let p0 := popUnaryWord
  let cUnary : Word → Word := fun w => fst (sndWord (p0 w))
  let rest0 : Word → Word := fun w => sndWord (sndWord (p0 w))
  let init : Word → Word := fun w => pair [true] (pair (rest0 w) (pair [] []))
  let count : Word → ℕ := fun w => (cUnary w).length
  have hp0 : _root_.Complexity.PolyTime p0 := polyTime_popUnary
  have hcUnary : _root_.Complexity.PolyTime cUnary :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hp0)
  have hrest0 : _root_.Complexity.PolyTime rest0 :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hp0)
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun (polyTime_const [true]) (polyTime_pair_fun hrest0 (polyTime_const (pair [] [])))
  have hcount : _root_.Complexity.PolyTime (fun w => List.replicate (count w) true) := by
    refine _root_.Complexity.polyTime_congr (fun w => ?_) hcUnary
    dsimp only [count, cUnary, p0, popUnaryWord]
    cases _root_.Complexity.SAT.readNat w with
    | none => simp [sndWord, unpair, fst]
    | some p => simp only [fst_pair, sndWord_pair, List.length_replicate]
  let B : Nat → Nat := fun n => 12 * n + 30
  have hB : _root_.Complexity.PolynomialBound B :=
    ((_root_.Complexity.PolynomialBound.constant 12).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 30)
  have hstep_ok : ∀ (r m rv : Word),
      step (pair [true] (pair r (pair m rv))) =
        if parseOneClauseWord r = [] then pair [] (pair [] (pair [] []))
        else
          let p := parseOneClauseWord r
          let r3 := fst (sndWord p)
          let mCl := fst (sndWord (sndWord p))
          let cl3 := sndWord (sndWord (sndWord p))
          let maxVar' := if m.length ≤ mCl.length then mCl else m
          pair [true] (pair r3 (pair maxVar' (pair cl3 rv))) := by
    intro r m rv
    dsimp only [step]
    simp only [fst_pair, sndWord_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    cases hp : parseOneClauseWord r with
    | nil => simp
    | cons b bs => simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.cons_ne_nil]
  have hstep_fail : step (pair [] (pair [] (pair [] []))) = pair [] (pair [] (pair [] [])) := by
    dsimp only [step]; simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hinv : ∀ (r0 : Word) (i : ℕ),
      ((step^[i]) (pair [true] (pair r0 (pair [] [])))) = pair [] (pair [] (pair [] [])) ∨
      (∃ r m rv, (step^[i]) (pair [true] (pair r0 (pair [] []))) = pair [true] (pair r (pair m rv)) ∧
        r.length ≤ r0.length ∧ m.length ≤ r0.length ∧ rv.length ≤ 5 * (r0.length - r.length)) := by
    intro r0 i
    induction i with
    | zero =>
      right; refine ⟨r0, [], [], rfl, le_rfl, Nat.zero_le _, by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hfail | ⟨r, m, rv, hst, hr, hm, hrv⟩
      · left; rw [hfail, hstep_fail]
      · rw [hst, hstep_ok]
        cases hp : parseOneClauseWord r with
        | nil => left; rfl
        | cons b bs =>
          simp only [List.cons_ne_nil, ↓reduceIte]
          have hpop_eq : ∃ r3 mNat cl3, b :: bs = pair [true] (pair r3 (pair (unary mNat) cl3)) := by
            have hp' : parseOneClauseWord r = b :: bs := hp
            dsimp only [parseOneClauseWord] at hp'
            cases hn : _root_.Complexity.SAT.readNat r with
            | none => simp [hn] at hp'
            | some p =>
              rcases p with ⟨k, r0w⟩
              cases k with
              | zero => simp [hn] at hp'
              | succ k => cases k with
                | zero => simp [hn] at hp'
                | succ k => cases k with
                  | zero => simp [hn] at hp'
                  | succ k => cases k with
                    | succ k => simp [hn] at hp'
                    | zero =>
                      simp only [hn] at hp'
                      cases hl0 : _root_.Complexity.SAT.readLiteral r0w with
                      | none => simp [hl0] at hp'
                      | some p0 =>
                        rcases p0 with ⟨l0, r1w⟩
                        simp only [hl0] at hp'
                        cases hl1 : _root_.Complexity.SAT.readLiteral r1w with
                        | none => simp [hl1] at hp'
                        | some p1 =>
                          rcases p1 with ⟨l1, r2w⟩
                          simp only [hl1] at hp'
                          cases hl2 : _root_.Complexity.SAT.readLiteral r2w with
                          | none => simp [hl2] at hp'
                          | some p2 =>
                            rcases p2 with ⟨l2, r3w⟩
                            simp only [hl2] at hp'
                            split at hp'
                            · exact ⟨r3w, _, _, hp'.symm⟩
                            · simp at hp'
          obtain ⟨r3, mNat, cl3, hshape⟩ := hpop_eq
          have hstep_b := parseClauses3_step_length (hp.trans hshape)
          rw [hshape]
          simp only [fst_pair, sndWord_pair]
          right
          refine ⟨r3, _, pair cl3 rv, rfl, by omega, ?_, ?_⟩
          · split_ifs <;> (try simp only [length_unary]) <;> omega
          · simp only [length_pair]
            omega
  have hlen : ∀ w i, i ≤ count w → ((step^[i]) (init w)).length ≤ B w.length := by
    intro w i _
    dsimp only [init]
    have hrest_le : (rest0 w).length ≤ w.length := by
      dsimp only [rest0, p0, popUnaryWord]
      cases hn : _root_.Complexity.SAT.readNat w with
      | none => simp only [sndWord, unpair, Option.elim_none, List.length_nil, Nat.zero_le]
      | some p =>
        rcases p with ⟨c, r0⟩
        have hw := congrArg List.length (_root_.Complexity.SAT.readNat_eq_some hn)
        simp only [List.length_append, _root_.Complexity.SATBounds.writeNat_length, fst_pair, sndWord_pair] at hw ⊢
        omega
    rcases hinv (rest0 w) i with hfail | ⟨r, m, rv, hst, hr, hm, hrv⟩
    · rw [hfail]; simp [length_pair, B]
    · rw [hst]; simp only [length_pair, List.length_cons, List.length_nil, B]; omega
  have hloop := polyTime_boundedLoop hinit hstep hcount hB hlen
  have hstep_fix : ∀ k, (step^[k]) (pair [] (pair [] (pair [] []))) = pair [] (pair [] (pair [] [])) := by
    intro k; induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, hstep_fail]
  have hloop_some : ∀ (c : ℕ) (r : Word) (maxVar : ℕ)
      (acc : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) {sBound cls},
      parseClauses3 c r maxVar acc = some (sBound, cls) →
      (step^[c]) (pair [true] (pair r (pair (unary maxVar) (encodeList encodeClause3 acc)))) =
        pair [true] (pair [] (pair (unary sBound) (encodeList encodeClause3 cls))) := by
    intro c
    induction c with
    | zero =>
      intro r maxVar acc sBound cls h
      simp only [parseClauses3] at h
      split at h
      · rename_i hr; subst hr
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        rfl
      · simp at h
    | succ c ih =>
      intro r maxVar acc sBound cls h
      rw [Function.iterate_succ, Function.comp_apply, hstep_ok]
      unfold parseClauses3 at h
      cases hn : _root_.Complexity.SAT.readNat r with
      | none => simp [hn] at h
      | some p =>
        rcases p with ⟨k, r0w⟩
        cases k with
        | zero => simp [hn] at h
        | succ k => cases k with
          | zero => simp [hn] at h
          | succ k => cases k with
            | zero => simp [hn] at h
            | succ k => cases k with
              | succ k => simp [hn] at h
              | zero =>
                simp only [hn] at h
                cases hl0 : _root_.Complexity.SAT.readLiteral r0w with
                | none => simp [hl0] at h
                | some p0 =>
                  rcases p0 with ⟨l0, r1w⟩
                  simp only [hl0] at h
                  cases hl1 : _root_.Complexity.SAT.readLiteral r1w with
                  | none => simp [hl1] at h
                  | some p1 =>
                    rcases p1 with ⟨l1, r2w⟩
                    simp only [hl1] at h
                    cases hl2 : _root_.Complexity.SAT.readLiteral r2w with
                    | none => simp [hl2] at h
                    | some p2 =>
                      rcases p2 with ⟨l2, r3w⟩
                      simp only [hl2] at h
                      split at h
                      · rename_i hdist
                        have hp_eq : parseOneClauseWord r =
                            pair [true] (pair r3w (pair (unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))))
                              (encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))))) := by
                          simp [parseOneClauseWord, hn, hl0, hl1, hl2, hdist]
                        rw [hp_eq, if_neg (pair_ne_nil _ _)]
                        simp only [fst_pair, sndWord_pair]
                        have hmax_eq : (if (unary maxVar).length ≤ (unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))).length then
                              unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))) else unary maxVar) =
                            unary (max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))) := by
                          simp only [length_unary]
                          by_cases hmax : maxVar ≤ max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))
                          · rw [if_pos hmax, Nat.max_eq_right hmax]
                          · rw [if_neg hmax, Nat.max_eq_left (Nat.le_of_not_ge hmax)]
                        rw [hmax_eq, ← encodeList_cons]
                        exact ih r3w _ _ h
                      · simp at h
  have hloop_none : ∀ (c : ℕ) (r : Word) (maxVar : ℕ)
      (acc : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))),
      parseClauses3 c r maxVar acc = none →
      let st := (step^[c]) (pair [true] (pair r (pair (unary maxVar) (encodeList encodeClause3 acc))))
      fst st = [] ∨ fst (sndWord st) ≠ [] := by
    intro c
    induction c with
    | zero =>
      intro r maxVar acc h
      simp only [parseClauses3] at h
      split at h
      · simp at h
      · rename_i hr
        right
        simp only [Function.iterate_zero_apply, fst_pair, sndWord_pair]
        exact hr
    | succ c ih =>
      intro r maxVar acc h
      dsimp only
      rw [Function.iterate_succ, Function.comp_apply, hstep_ok]
      unfold parseClauses3 at h
      cases hn : _root_.Complexity.SAT.readNat r with
      | none =>
        have hp_nil : parseOneClauseWord r = [] := by simp [parseOneClauseWord, hn]
        rw [hp_nil, if_pos rfl, hstep_fix]
        left; simp only [fst_pair]
      | some p =>
        rcases p with ⟨k, r0w⟩
        have hbad_k : k ≠ 3 → parseOneClauseWord r = [] := by
          intro hk3
          dsimp only [parseOneClauseWord]
          rw [hn]
          cases k with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ k => cases k with
              | zero => rfl
              | succ k => cases k with
                | zero => exact (hk3 rfl).elim
                | succ k => rfl
        by_cases hk3 : k = 3
        · subst k
          simp only [hn] at h
          cases hl0 : _root_.Complexity.SAT.readLiteral r0w with
          | none =>
            have hp_nil : parseOneClauseWord r = [] := by simp [parseOneClauseWord, hn, hl0]
            rw [hp_nil, if_pos rfl, hstep_fix]; left; simp only [fst_pair]
          | some p0 =>
            rcases p0 with ⟨l0, r1w⟩
            simp only [hl0] at h
            cases hl1 : _root_.Complexity.SAT.readLiteral r1w with
            | none =>
              have hp_nil : parseOneClauseWord r = [] := by simp [parseOneClauseWord, hn, hl0, hl1]
              rw [hp_nil, if_pos rfl, hstep_fix]; left; simp only [fst_pair]
            | some p1 =>
              rcases p1 with ⟨l1, r2w⟩
              simp only [hl1] at h
              cases hl2 : _root_.Complexity.SAT.readLiteral r2w with
              | none =>
                have hp_nil : parseOneClauseWord r = [] := by simp [parseOneClauseWord, hn, hl0, hl1, hl2]
                rw [hp_nil, if_pos rfl, hstep_fix]; left; simp only [fst_pair]
              | some p2 =>
                rcases p2 with ⟨l2, r3w⟩
                simp only [hl2] at h
                by_cases hdist : l0.var ≠ l1.var ∧ l0.var ≠ l2.var ∧ l1.var ≠ l2.var
                · rw [if_pos hdist] at h
                  have hp_eq : parseOneClauseWord r =
                      pair [true] (pair r3w (pair (unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))))
                        (encodeClause3 ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))))) := by
                    simp [parseOneClauseWord, hn, hl0, hl1, hl2, hdist]
                  rw [hp_eq, if_neg (pair_ne_nil _ _)]
                  simp only [fst_pair, sndWord_pair]
                  have hmax_eq : (if (unary maxVar).length ≤ (unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))).length then
                        unary (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))) else unary maxVar) =
                      unary (max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))) := by
                    simp only [length_unary]
                    by_cases hmax : maxVar ≤ max (l0.var + 1) (max (l1.var + 1) (l2.var + 1))
                    · rw [if_pos hmax, Nat.max_eq_right hmax]
                    · rw [if_neg hmax, Nat.max_eq_left (Nat.le_of_not_ge hmax)]
                  rw [hmax_eq, ← encodeList_cons]
                  exact ih r3w _ _ h
                · have hp_nil : parseOneClauseWord r = [] := by simp [parseOneClauseWord, hn, hl0, hl1, hl2, hdist]
                  rw [hp_nil, if_pos rfl, hstep_fix]; left; simp only [fst_pair]
        · rw [hbad_k hk3, if_pos rfl, hstep_fix]; left; simp only [fst_pair]
  let loopOut : Word → Word := fun w => (step^[count w]) (init w)
  let okFin : Word → Word := fun w =>
    if !(fst (loopOut w)).isEmpty then
      if (fst (sndWord (loopOut w))).isEmpty then [true] else []
    else []
  let maxVarFin : Word → Word := fun w =>
    let mv := fst (sndWord (sndWord (loopOut w)))
    if mv.isEmpty then [true] else mv
  let clsFin : Word → Word := fun w => sndWord (sndWord (sndWord (loopOut w)))
  have hokFin : _root_.Complexity.PolyTime okFin :=
    polyTime_ite (_root_.Complexity.polyTime_comp polyTime_fst hloop)
      (_root_.Complexity.polyTime_comp polyTime_isEmpty (_root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hloop)))
      (polyTime_const [])
  have hmvRaw : _root_.Complexity.PolyTime (fun w => fst (sndWord (sndWord (loopOut w)))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hloop))
  have hmaxVarFin : _root_.Complexity.PolyTime maxVarFin :=
    _root_.Complexity.polyTime_congr
      (fun w => by dsimp only [maxVarFin]; cases fst (sndWord (sndWord (loopOut w))) <;> simp)
      (polyTime_ite (_root_.Complexity.polyTime_comp polyTime_isEmpty hmvRaw) (polyTime_const [true]) hmvRaw)
  have hclsFin : _root_.Complexity.PolyTime clsFin :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hloop))
  have hfull := polyTime_ite hp0
    (polyTime_ite hokFin (polyTime_pair_fun hmaxVarFin hclsFin) (polyTime_const badThreeSATWord))
    (polyTime_const badThreeSATWord)
  refine _root_.Complexity.polyTime_congr (fun w => ?_) hfull
  dsimp only [exact3SATTo3SAT]
  cases hn : _root_.Complexity.SAT.readNat w with
  | none =>
    simp only [p0, popUnaryWord, hn, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | some p =>
    rcases p with ⟨c, rest0w⟩
    have hp0_eq : p0 w = pair [true] (pair (List.replicate c true) rest0w) := by
      simp only [p0, popUnaryWord, hn]
    have hinit_eq : init w = pair [true] (pair rest0w (pair (unary 0) (encodeList encodeClause3 []))) := by
      dsimp only [init, rest0]
      rw [hp0_eq, sndWord_pair, sndWord_pair]
      rfl
    have hcnt_eq : count w = c := by
      dsimp only [count, cUnary]
      rw [hp0_eq, sndWord_pair, fst_pair, List.length_replicate]
    have hne_p0 : (p0 w).isEmpty = false := by
      rw [hp0_eq]; simp [List.isEmpty_iff, pair_ne_nil]
    simp only [hne_p0, Bool.not_false, ↓reduceIte]
    cases hp : parseClauses3 c rest0w 0 [] with
    | none =>
      have hnone := hloop_none c rest0w 0 [] hp
      rw [← hinit_eq, ← hcnt_eq] at hnone
      have hok_empty : okFin w = [] := by
        dsimp only [okFin, loopOut]
        rcases hnone with h1 | h2
        · simp [h1]
        · by_cases h1 : (fst ((step^[count w]) (init w))).isEmpty
          · simp [h1]
          · simp [h1, h2]
      simp [hok_empty, hp]
    | some q =>
      rcases q with ⟨sBound, cls⟩
      have hsome := hloop_some c rest0w 0 [] hp
      rw [← hinit_eq, ← hcnt_eq] at hsome
      have hok_true : okFin w = [true] := by
        simp only [okFin, loopOut, hsome, fst_pair, sndWord_pair, List.isEmpty_cons, List.isEmpty_nil,
          Bool.not_false, ↓reduceIte]
      have hmv_eq : maxVarFin w = unary (max sBound 1) := by
        simp only [maxVarFin, loopOut, hsome, fst_pair, sndWord_pair]
        cases sBound with
        | zero => rfl
        | succ n => simp [unary]
      have hcls_eq : clsFin w = encodeList encodeClause3 cls := by
        simp only [clsFin, loopOut, hsome, fst_pair, sndWord_pair]
      simp only [hok_true, hmv_eq, hcls_eq, hp, List.isEmpty_cons, Bool.not_false, ↓reduceIte]

private theorem evalLiteral_eq_iff (a : ℕ → Bool) (l : _root_.Complexity.SAT.Literal) :
    _root_.Complexity.SAT.evalLiteral a l = true ↔ a l.var = l.positive := by
  cases h : l.positive <;> simp [_root_.Complexity.SAT.evalLiteral, h]

private theorem parseClauses3_of_exactThreeCNF (f : _root_.Complexity.SAT.CNF)
    (hf : _root_.Complexity.SAT.IsExactThreeCNF f)
    (maxVar : ℕ) (acc : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) :
    ∃ cls,
      parseClauses3 f.length (_root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f) maxVar acc =
        some (max maxVar (_root_.Complexity.SAT.variableBound f), cls) ∧
      (∀ cl ∈ acc, cl ∈ cls) ∧
      (∀ cl ∈ cls, cl ∈ acc ∨ ∃ c ∈ f, ∃ l0 l1 l2, c = [l0, l1, l2] ∧
        cl = ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))) ∧
      (∀ c ∈ f, ∃ l0 l1 l2, c = [l0, l1, l2] ∧
        ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive)) ∈ cls) := by
  induction f generalizing maxVar acc with
  | nil =>
    refine ⟨acc, ?_, fun _ h => h, fun _ h => Or.inl h, fun _ h => by simp at h⟩
    simp [parseClauses3, _root_.Complexity.SAT.variableBound, _root_.Complexity.SAT.writeValues]
  | cons c f ih =>
    have hc_exact := hf c (by simp)
    have hf_rest : _root_.Complexity.SAT.IsExactThreeCNF f := fun c' hc' => hf c' (by simp [hc'])
    rcases hc_exact with ⟨hlen3, hnodup⟩
    rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩ <;> try (simp at hlen3; done)
    have h01 : l0.var ≠ l1.var := by intro heq; simp [heq] at hnodup
    have h02 : l0.var ≠ l2.var := by intro heq; simp [heq] at hnodup
    have h12 : l1.var ≠ l2.var := by intro heq; simp [heq] at hnodup
    have hw_eq : _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause ([l0, l1, l2] :: f) =
        _root_.Complexity.SAT.writeNat 3 ++
          (_root_.Complexity.SAT.encodeLiteral l0 ++
            (_root_.Complexity.SAT.encodeLiteral l1 ++
              (_root_.Complexity.SAT.encodeLiteral l2 ++
                _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f))) := by
      simp [_root_.Complexity.SAT.writeValues, _root_.Complexity.SAT.encodeClause,
        _root_.Complexity.SAT.writeList, List.append_assoc]
    have hl0_eq : _root_.Complexity.SAT.readLiteral (_root_.Complexity.SAT.encodeLiteral l0 ++
        (_root_.Complexity.SAT.encodeLiteral l1 ++
          (_root_.Complexity.SAT.encodeLiteral l2 ++
            _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f))) =
        some (l0, _root_.Complexity.SAT.encodeLiteral l1 ++
          (_root_.Complexity.SAT.encodeLiteral l2 ++
            _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f)) := by
      simp [List.append_assoc]
    have hl1_eq : _root_.Complexity.SAT.readLiteral (_root_.Complexity.SAT.encodeLiteral l1 ++
        (_root_.Complexity.SAT.encodeLiteral l2 ++
          _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f)) =
        some (l1, _root_.Complexity.SAT.encodeLiteral l2 ++
          _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f) := by
      simp [List.append_assoc]
    have hl2_eq : _root_.Complexity.SAT.readLiteral (_root_.Complexity.SAT.encodeLiteral l2 ++
        _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f) =
        some (l2, _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f) := by
      simp [List.append_assoc]
    set cl := ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))
    set m := max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))
    obtain ⟨cls, hparse, hsub, hcl1, hcl2⟩ := ih hf_rest m (cl :: acc)
    have hcb : _root_.Complexity.SAT.clauseBound [l0, l1, l2] =
        max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)) := by
      simp [_root_.Complexity.SAT.clauseBound]
    have hvb : max m (_root_.Complexity.SAT.variableBound f) =
        max maxVar (_root_.Complexity.SAT.variableBound ([l0, l1, l2] :: f)) := by
      simp only [_root_.Complexity.SAT.variableBound, hcb, m]
      omega
    refine ⟨cls, ?_, fun x hx => hsub x (by simp [hx]), ?_, ?_⟩
    · simp only [List.length_cons, parseClauses3, hw_eq, _root_.Complexity.SAT.readNat_writeNat,
        hl0_eq, hl1_eq, hl2_eq, h01, h02, h12, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← hvb]
      exact hparse
    · intro x hx
      rcases hcl1 x hx with hmem | ⟨c', hc', l0', l1', l2', rfl, rfl⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · right; exact ⟨[l0, l1, l2], by simp, l0, l1, l2, rfl, rfl⟩
        · left; exact hmem
      · right; exact ⟨[l0', l1', l2'], by simp [hc'], l0', l1', l2', rfl, rfl⟩
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨l0, l1, l2, rfl, hsub cl (by simp)⟩
      · exact hcl2 c' hc'

private theorem parseClauses3_sound (c : ℕ) (rest : Word) (maxVar : ℕ)
    (acc : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    {sBound : ℕ} {cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))}
    (h : parseClauses3 c rest maxVar acc = some (sBound, cls)) :
    ∃ f : _root_.Complexity.SAT.CNF,
      _root_.Complexity.SAT.IsExactThreeCNF f ∧
      f.length = c ∧
      rest = _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f ∧
      (∀ cl ∈ acc, cl ∈ cls) ∧
      (∀ cl ∈ cls, cl ∈ acc ∨ ∃ c' ∈ f, ∃ l0 l1 l2, c' = [l0, l1, l2] ∧
        cl = ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))) ∧
      (∀ c' ∈ f, ∃ l0 l1 l2, c' = [l0, l1, l2] ∧
        ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive)) ∈ cls) := by
  induction c generalizing rest maxVar acc with
  | zero =>
    simp only [parseClauses3] at h
    split at h
    · rename_i hr; subst hr
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      refine ⟨[], fun _ hc => by simp at hc, rfl, rfl, fun _ hx => hx,
        fun _ hx => Or.inl hx, fun _ hc => by simp at hc⟩
    · simp at h
  | succ c ih =>
    unfold parseClauses3 at h
    cases hn : _root_.Complexity.SAT.readNat rest with
    | none => simp [hn] at h
    | some p =>
      rcases p with ⟨k, r0⟩
      cases k with
      | zero => simp [hn] at h
      | succ k => cases k with
        | zero => simp [hn] at h
        | succ k => cases k with
          | zero => simp [hn] at h
          | succ k => cases k with
            | succ k => simp [hn] at h
            | zero =>
              simp only [hn] at h
              cases hl0 : _root_.Complexity.SAT.readLiteral r0 with
              | none => simp [hl0] at h
              | some p0 =>
                rcases p0 with ⟨l0, r1⟩
                simp only [hl0] at h
                cases hl1 : _root_.Complexity.SAT.readLiteral r1 with
                | none => simp [hl1] at h
                | some p1 =>
                  rcases p1 with ⟨l1, r2⟩
                  simp only [hl1] at h
                  cases hl2 : _root_.Complexity.SAT.readLiteral r2 with
                  | none => simp [hl2] at h
                  | some p2 =>
                    rcases p2 with ⟨l2, r3⟩
                    simp only [hl2] at h
                    split at h
                    · rename_i hdist
                      set cl := ((l0.var, l0.positive), (l1.var, l1.positive), (l2.var, l2.positive))
                      set m := max maxVar (max (l0.var + 1) (max (l1.var + 1) (l2.var + 1)))
                      obtain ⟨f, hf_exact, hflen, hr3_eq, hsub, hcl1, hcl2⟩ := ih r3 m (cl :: acc) h
                      have hrest_eq : rest = _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause ([l0, l1, l2] :: f) := by
                        rw [_root_.Complexity.SAT.readNat_eq_some hn,
                          _root_.Complexity.SAT.readLiteral_eq_some hl0,
                          _root_.Complexity.SAT.readLiteral_eq_some hl1,
                          _root_.Complexity.SAT.readLiteral_eq_some hl2, hr3_eq]
                        simp [_root_.Complexity.SAT.writeValues, _root_.Complexity.SAT.encodeClause,
                          _root_.Complexity.SAT.writeList, List.append_assoc]
                      have h3_exact : _root_.Complexity.SAT.IsExactThreeCNF ([l0, l1, l2] :: f) := by
                        intro c' hc'
                        rcases List.mem_cons.mp hc' with rfl | hc'
                        · refine ⟨rfl, ?_⟩
                          simp [hdist]
                        · exact hf_exact c' hc'
                      refine ⟨[l0, l1, l2] :: f, h3_exact, by simp [hflen], hrest_eq,
                        fun x hx => hsub x (by simp [hx]), ?_, ?_⟩
                      · intro x hx
                        rcases hcl1 x hx with hmem | ⟨c', hc', l0', l1', l2', rfl, rfl⟩
                        · rcases List.mem_cons.mp hmem with rfl | hmem
                          · right; exact ⟨[l0, l1, l2], by simp, l0, l1, l2, rfl, rfl⟩
                          · left; exact hmem
                        · right; exact ⟨[l0', l1', l2'], by simp [hc'], l0', l1', l2', rfl, rfl⟩
                      · intro c' hc'
                        rcases List.mem_cons.mp hc' with rfl | hc'
                        · exact ⟨l0, l1, l2, rfl, hsub cl (by simp)⟩
                        · exact hcl2 c' hc'
                    · simp at h

private theorem sigma_formula_satisfiable_cast {s1 c1 s2 c2 : ℕ}
    {F1 : Periodic.Formula s1 c1} {F2 : Periodic.Formula s2 c2}
    (h : (⟨s1, c1, F1⟩ : Σ s c : ℕ, Periodic.Formula s c) = ⟨s2, c2, F2⟩)
    (hs : F1.Satisfiable) : F2.Satisfiable := by
  cases h; exact hs

theorem exact3SATTo3SAT_iff (w : Word) :
    _root_.Complexity.SAT.ExactThreeSAT w ↔ threeSATLang (exact3SATTo3SAT w) := by
  constructor
  · rintro ⟨f, rfl, hf, a, ha⟩
    obtain ⟨cls, hparse, _, hcl1, hcl2⟩ := parseClauses3_of_exactThreeCNF f hf 0 []
    have hw_read : _root_.Complexity.SAT.readNat (_root_.Complexity.SAT.encode f) =
        some (f.length, _root_.Complexity.SAT.writeValues _root_.Complexity.SAT.encodeClause f) := by
      simp [_root_.Complexity.SAT.encode, _root_.Complexity.SAT.writeList]
    have hred : exact3SATTo3SAT (_root_.Complexity.SAT.encode f) =
        pair (unary (max (_root_.Complexity.SAT.variableBound f) 1)) (encodeList encodeClause3 cls) := by
      simp [exact3SATTo3SAT, hw_read, hparse]
    have hbounds : ∀ cl ∈ cls,
        cl.1.1 < max (_root_.Complexity.SAT.variableBound f) 1 ∧
        cl.2.1.1 < max (_root_.Complexity.SAT.variableBound f) 1 ∧
        cl.2.2.1 < max (_root_.Complexity.SAT.variableBound f) 1 := by
      have hb := (parseClauses3_bounds f.length _ 0 [] hparse (fun _ h => by simp at h)).2
      intro cl hcl
      have h1 := hb cl hcl
      simp only [Nat.zero_max] at h1
      omega
    let F := clsToFormula cls hbounds
    have hF_enc : exact3SATTo3SAT (_root_.Complexity.SAT.encode f) =
        encodeFormula3SAT ⟨max (_root_.Complexity.SAT.variableBound f) 1, cls.length, F⟩ := by
      rw [hred, encodeFormula3SAT_clsToFormula]
    refine ⟨max (_root_.Complexity.SAT.variableBound f) 1, cls.length, F, ?_, ?_⟩
    · rw [hF_enc, decodeFormula3SAT_encodeFormula3SAT]
    · refine ⟨fun i => a i.val, fun j => ?_⟩
      have hmem := List.getElem_mem j.isLt
      rcases hcl1 cls[j.val] hmem with hnil | ⟨c, hc, l0, l1, l2, rfl, hcl_eq⟩
      · simp at hnil
      · have heval_c : _root_.Complexity.SAT.evalClause a [l0, l1, l2] = true := by
          simp only [_root_.Complexity.SAT.evalCNF, List.all_eq_true] at ha
          exact ha [l0, l1, l2] hc
        simp only [_root_.Complexity.SAT.evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at heval_c
        rcases heval_c with hl | hl | hl
        · refine ⟨0, ?_⟩
          simp [F, clsToFormula, hcl_eq, (evalLiteral_eq_iff a l0).mp hl]
        · refine ⟨1, ?_⟩
          simp [F, clsToFormula, hcl_eq, (evalLiteral_eq_iff a l1).mp hl]
        · refine ⟨2, ?_⟩
          simp [F, clsToFormula, hcl_eq, (evalLiteral_eq_iff a l2).mp hl]
  · intro h3
    obtain ⟨s, c, F, hdec, hsat⟩ := h3
    dsimp only [exact3SATTo3SAT] at hdec
    cases hn : _root_.Complexity.SAT.readNat w with
    | none =>
      simp only [hn, badThreeSATWord, decodeFormula3SAT_encodeFormula3SAT, Option.some.injEq] at hdec
      exact (dummyFalseFormula_unsat (sigma_formula_satisfiable_cast hdec.symm hsat)).elim
    | some p =>
      rcases p with ⟨cnt, rest0⟩
      simp only [hn] at hdec
      cases hp : parseClauses3 cnt rest0 0 [] with
      | none =>
        simp only [hp, badThreeSATWord, decodeFormula3SAT_encodeFormula3SAT, Option.some.injEq] at hdec
        exact (dummyFalseFormula_unsat (sigma_formula_satisfiable_cast hdec.symm hsat)).elim
      | some q =>
        rcases q with ⟨sBound, cls⟩
        simp only [hp] at hdec
        obtain ⟨f, hf_exact, hflen, hrest_eq, _, hcl1, hcl2⟩ := parseClauses3_sound cnt rest0 0 [] hp
        have hw_enc : _root_.Complexity.SAT.encode f = w := by
          rw [_root_.Complexity.SAT.readNat_eq_some hn, hrest_eq, ← hflen]
          rfl
        have hbounds : ∀ cl ∈ cls,
            cl.1.1 < max sBound 1 ∧ cl.2.1.1 < max sBound 1 ∧ cl.2.2.1 < max sBound 1 := by
          have hb := (parseClauses3_bounds cnt rest0 0 [] hp (fun _ h => by simp at h)).2
          intro cl hcl
          have h1 := hb cl hcl
          omega
        let F' := clsToFormula cls hbounds
        have hdec' : decodeFormula3SAT (pair (unary (max sBound 1)) (encodeList encodeClause3 cls)) =
            some ⟨max sBound 1, cls.length, F'⟩ := by
          rw [← encodeFormula3SAT_clsToFormula cls hbounds, decodeFormula3SAT_encodeFormula3SAT]
        rw [hdec', Option.some.injEq] at hdec
        obtain ⟨x, hx⟩ := sigma_formula_satisfiable_cast hdec.symm hsat
        let a : _root_.Complexity.SAT.Assignment := fun v => if hv : v < max sBound 1 then x ⟨v, hv⟩ else false
        refine ⟨f, hw_enc, hf_exact, a, ?_⟩
        simp only [_root_.Complexity.SAT.evalCNF, List.all_eq_true]
        intro clause hclause
        obtain ⟨l0, l1, l2, rfl, hmem⟩ := hcl2 clause hclause
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
        obtain ⟨l, hl⟩ := hx ⟨j, hj⟩
        fin_cases l
        · have hl0_eq : a l0.var = l0.positive := by
            have hb0 : l0.var < max sBound 1 := by simpa [hj_eq] using (hbounds cls[j] (List.getElem_mem hj)).1
            dsimp only [a]; rw [dif_pos hb0]; simpa [F', clsToFormula, hj_eq] using hl
          simp [_root_.Complexity.SAT.evalClause, (evalLiteral_eq_iff a l0).mpr hl0_eq]
        · have hl1_eq : a l1.var = l1.positive := by
            have hb1 : l1.var < max sBound 1 := by simpa [hj_eq] using (hbounds cls[j] (List.getElem_mem hj)).2.1
            dsimp only [a]; rw [dif_pos hb1]; simpa [F', clsToFormula, hj_eq] using hl
          simp [_root_.Complexity.SAT.evalClause, (evalLiteral_eq_iff a l1).mpr hl1_eq]
        · have hl2_eq : a l2.var = l2.positive := by
            have hb2 : l2.var < max sBound 1 := by simpa [hj_eq] using (hbounds cls[j] (List.getElem_mem hj)).2.2
            dsimp only [a]; rw [dif_pos hb2]; simpa [F', clsToFormula, hj_eq] using hl
          simp [_root_.Complexity.SAT.evalClause, (evalLiteral_eq_iff a l2).mpr hl2_eq]

theorem threeSATLang_polyRed_from_exactThreeSAT :
    _root_.Complexity.PolyRed _root_.Complexity.SAT.ExactThreeSAT threeSATLang :=
  ⟨exact3SATTo3SAT, polyTime_exact3SATTo3SAT, exact3SATTo3SAT_iff⟩

theorem threeSATLang_npHard : _root_.Complexity.NPHard threeSATLang :=
  _root_.Complexity.exactThreeSAT_np_complete.npHard.of_reduction threeSATLang_polyRed_from_exactThreeSAT

end ExactThreeSATToThreeSAT

/-! ## 5. Base-8 Carry-Free `threeSATLang` → `SubsetSumLang SLC.Master.encodeSSInstance` -/

section Base8SubsetSumMath

open SLC.Complexity.AlgebraicOrbits
open SLC.Periodic

/-- Evaluate a base-8 digit vector `d : Fin m → ℕ`. -/
def evalBase8 (m : ℕ) (d : Fin m → ℕ) : ℕ :=
  ∑ k : Fin m, d k * 8 ^ k.val

/-- Uniqueness of base-8 representations with digits `< 8`. -/
theorem evalBase8_injective (m : ℕ) (u v : Fin m → ℕ)
    (hu : ∀ k, u k < 8) (hv : ∀ k, v k < 8)
    (heq : evalBase8 m u = evalBase8 m v) : u = v := by
  induction m with
  | zero => funext k; exact Fin.elim0 k
  | succ m ih =>
    have hu_split : evalBase8 (m + 1) u = u 0 + 8 * evalBase8 m (fun k => u k.succ) := by
      simp only [evalBase8, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    have hv_split : evalBase8 (m + 1) v = v 0 + 8 * evalBase8 m (fun k => v k.succ) := by
      simp only [evalBase8, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hu_split, hv_split] at heq
    have h0 : u 0 = v 0 := by
      have hm := congrArg (· % 8) heq
      have hu0 := hu 0
      have hv0 := hv 0
      omega
    have htail : evalBase8 m (fun k => u k.succ) = evalBase8 m (fun k => v k.succ) := by omega
    have hsub := ih (fun k => u k.succ) (fun k => v k.succ) (fun k => hu k.succ) (fun k => hv k.succ) htail
    funext k
    refine Fin.cases h0 (fun k' => congrFun hsub k') k

/-- Bitstring of length `3 * m` representing `evalBase8 m d` when every digit is `< 8`. -/
def base8Bits (m : ℕ) (d : Fin m → ℕ) : Word :=
  (List.ofFn fun k : Fin m => natToBits 3 (d k)).flatten

theorem bitsToNat_base8Bits (m : ℕ) (d : Fin m → ℕ) (hd : ∀ k, d k < 8) :
    bitsToNat (base8Bits m d) = evalBase8 m d := by
  induction m with
  | zero => simp [base8Bits, evalBase8, bitsToNat]
  | succ m ih =>
    have hflat : base8Bits (m + 1) d = natToBits 3 (d 0) ++ base8Bits m (fun k => d k.succ) := by
      simp [base8Bits, List.ofFn_succ]
    have hmod : d 0 % 2 ^ 3 = d 0 := Nat.mod_eq_of_lt (hd 0)
    rw [hflat, bitsToNat_append, length_natToBits, bitsToNat_natToBits, hmod,
      ih (fun k => d k.succ) (fun k => hd k.succ)]
    simp only [evalBase8, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, pow_succ']
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

/-- Digit `(0/1)` of item `r : Fin (2 * s + 2 * c)` in column `k : Fin (s + c)`.
Items `0 .. 2*s - 1` are `(i, val)` pairs (`2*i` for `val = true`, `2*i + 1` for `val = false`).
Items `2*s .. 2*s + 2*c - 1` are two slack items `(2*s + 2*j, 2*s + 2*j + 1)` per clause `j`. -/
def ssDigit {s c : ℕ} (F : Formula s c) (r : Fin (2 * s + 2 * c)) (k : Fin (s + c)) : ℕ :=
  if hk : k.val < s then
    if r.val < 2 * s ∧ r.val / 2 = k.val then 1 else 0
  else
    let j : Fin c := ⟨k.val - s, by omega⟩
    if hr : r.val < 2 * s then
      let i : Fin s := ⟨r.val / 2, by omega⟩
      let val : Bool := decide (r.val % 2 = 0)
      if (F.var j 0 = i ∧ F.goal j 0 = val) ∨
         (F.var j 1 = i ∧ F.goal j 1 = val) ∨
         (F.var j 2 = i ∧ F.goal j 2 = val) then 1 else 0
    else
      if (r.val - 2 * s) / 2 = j.val then 1 else 0

/-- Target digit at column `k : Fin (s + c)`: `1` for variable columns, `3` for clause columns. -/
def ssTargetDigit (s c : ℕ) (k : Fin (s + c)) : ℕ :=
  if k.val < s then 1 else 3

/-- Subset-Sum item `r : Fin (2 * s + 2 * c)`. -/
def ssItem {s c : ℕ} (F : Formula s c) (r : Fin (2 * s + 2 * c)) : ℕ :=
  evalBase8 (s + c) (ssDigit F r)

/-- Subset-Sum target for `(s, c)`. -/
def ssTarget (s c : ℕ) : ℕ :=
  evalBase8 (s + c) (ssTargetDigit s c)

/-- Base-8 Subset-Sum instance associated with `F : Formula s c`. -/
def ssInstanceOfFormula {s c : ℕ} (F : Formula s c) : SSInstance where
  n := 2 * s + 2 * c
  a := ssItem F
  target := ssTarget s c

private theorem ssDigit_le_one {s c : ℕ} (F : Formula s c) (r : Fin (2 * s + 2 * c)) (k : Fin (s + c)) :
    ssDigit F r k ≤ 1 := by
  dsimp only [ssDigit]
  split_ifs <;> omega

private theorem ssDigit_clause_var {s c : ℕ} (F : Formula s c) (r : Fin (2 * s + 2 * c))
    (hr : r.val < 2 * s) (j : Fin c) :
    ssDigit F r ⟨s + j.val, by omega⟩ =
      if (F.var j 0 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 0 = decide (r.val % 2 = 0)) ∨
         (F.var j 1 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 1 = decide (r.val % 2 = 0)) ∨
         (F.var j 2 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 2 = decide (r.val % 2 = 0)) then 1 else 0 := by
  have hk : ¬ (⟨s + j.val, by omega⟩ : Fin (s + c)).val < s := by simp
  dsimp only [ssDigit]
  rw [dif_neg hk, dif_pos hr]
  have hj : (⟨(⟨s + j.val, by omega⟩ : Fin (s + c)).val - s, by omega⟩ : Fin c) = j := by
    ext; simp
  rw [hj]

private theorem ssDigit_clause_slack {s c : ℕ} (F : Formula s c) (r : Fin (2 * s + 2 * c))
    (hr : ¬ r.val < 2 * s) (j : Fin c) :
    ssDigit F r ⟨s + j.val, by omega⟩ = if (r.val - 2 * s) / 2 = j.val then 1 else 0 := by
  have hk : ¬ (⟨s + j.val, by omega⟩ : Fin (s + c)).val < s := by simp
  dsimp only [ssDigit]
  rw [dif_neg hk, dif_neg hr]
  simp [Nat.add_sub_cancel_left]

private theorem ssColSum_lt_eight {s c : ℕ} (F : Formula s c) (b : Fin (2 * s + 2 * c) → ℕ)
    (hb : ∀ r, b r = 0 ∨ b r = 1) (k : Fin (s + c)) :
    (∑ r : Fin (2 * s + 2 * c), ssDigit F r k * b r) < 8 := by
  have hle : ∑ r : Fin (2 * s + 2 * c), ssDigit F r k * b r ≤ ∑ r : Fin (2 * s + 2 * c), ssDigit F r k := by
    refine Finset.sum_le_sum fun r _ => ?_
    rcases hb r with h0 | h1
    · simp [h0]
    · simp [h1]
  refine lt_of_le_of_lt hle ?_
  by_cases hk : k.val < s
  · let S : Finset (Fin (2 * s + 2 * c)) :=
      {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}
    have hzero : ∀ r : Fin (2 * s + 2 * c), r ∉ S → ssDigit F r k = 0 := by
      intro r hr
      dsimp only [ssDigit]
      rw [dif_pos hk]
      split_ifs with hcond
      · exfalso; apply hr
        have hcases : r.val = 2 * k.val ∨ r.val = 2 * k.val + 1 := by omega
        rcases hcases with h | h <;> simp [S, Fin.ext_iff, h]
      · rfl
    have hsum_sub : ∑ r : Fin (2 * s + 2 * c), ssDigit F r k = ∑ r ∈ S, ssDigit F r k := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro r _ hr; exact hzero r hr
    rw [hsum_sub]
    have hcard : S.card ≤ 2 := Finset.card_le_two
    have hbound : ∑ r ∈ S, ssDigit F r k ≤ ∑ _r ∈ S, 1 :=
      Finset.sum_le_sum fun r _ => ssDigit_le_one F r k
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hbound
    omega
  · let j : Fin c := ⟨k.val - s, by omega⟩
    have hk_eq : k = ⟨s + j.val, by omega⟩ := by ext; simp [j]; omega
    rw [hk_eq]
    let idxOf (l : Fin 3) : Fin (2 * s + 2 * c) :=
      ⟨2 * (F.var j l).val + (if F.goal j l then 0 else 1), by
        have := (F.var j l).isLt; cases F.goal j l <;> simp <;> omega⟩
    let S : Finset (Fin (2 * s + 2 * c)) :=
      {idxOf 0, idxOf 1, idxOf 2, ⟨2 * s + 2 * j.val, by omega⟩, ⟨2 * s + 2 * j.val + 1, by omega⟩}
    have hzero : ∀ r : Fin (2 * s + 2 * c), r ∉ S → ssDigit F r ⟨s + j.val, by omega⟩ = 0 := by
      intro r hr
      by_cases hvs : r.val < 2 * s
      · rw [ssDigit_clause_var F r hvs j]
        split_ifs with hor
        · exfalso; apply hr
          have hmem : ∀ l : Fin 3, F.var j l = ⟨r.val / 2, by omega⟩ ∧ F.goal j l = decide (r.val % 2 = 0) →
              r = idxOf l := by
            intro l ⟨hv, hg⟩
            ext
            dsimp only [idxOf]
            have hv' : (F.var j l).val = r.val / 2 := congrArg Fin.val hv
            rw [hv', hg]
            by_cases hmod : r.val % 2 = 0 <;> simp [hmod] <;> omega
          rcases hor with h0 | h1 | h2
          · simp [S, hmem 0 h0]
          · simp [S, hmem 1 h1]
          · simp [S, hmem 2 h2]
        · rfl
      · rw [ssDigit_clause_slack F r hvs j]
        split_ifs with hdiv
        · exfalso; apply hr
          have hdiv' : (r.val - 2 * s) / 2 = j.val := by simpa using hdiv
          have hcases : r.val = 2 * s + 2 * j.val ∨ r.val = 2 * s + 2 * j.val + 1 := by omega
          rcases hcases with h | h <;> simp [S, Fin.ext_iff, h]
        · rfl
    have hsum_sub : ∑ r : Fin (2 * s + 2 * c), ssDigit F r ⟨s + j.val, by omega⟩ =
        ∑ r ∈ S, ssDigit F r ⟨s + j.val, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro r _ hr; exact hzero r hr
    rw [hsum_sub]
    have hcard : S.card ≤ 5 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))))
    have hbound : ∑ r ∈ S, ssDigit F r ⟨s + j.val, by omega⟩ ≤ ∑ _r ∈ S, 1 :=
      Finset.sum_le_sum fun r _ => ssDigit_le_one F r ⟨s + j.val, by omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hbound
    omega

theorem ssInstanceOfFormula_yes_iff {s c : ℕ} (F : Formula s c) :
    (ssInstanceOfFormula F).Yes ↔ F.Satisfiable := by
  have hsum_eq : ∀ (b : Fin (2 * s + 2 * c) → ℕ),
      (∑ r : Fin (2 * s + 2 * c), ssItem F r * b r) =
        evalBase8 (s + c) (fun k => ∑ r : Fin (2 * s + 2 * c), ssDigit F r k * b r) := by
    intro b
    simp only [ssItem, evalBase8]
    conv_lhs =>
      arg 2; ext r
      rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  constructor
  · rintro ⟨b0, hb0, htarget⟩
    let b : Fin (2 * s + 2 * c) → ℕ := b0
    have hb : ∀ r : Fin (2 * s + 2 * c), b r = 0 ∨ b r = 1 := hb0
    change ∑ r, ssItem F r * b r = ssTarget s c at htarget
    rw [hsum_eq b, ssTarget] at htarget
    have hcol : (fun k => ∑ r : Fin (2 * s + 2 * c), ssDigit F r k * b r) = ssTargetDigit s c :=
      evalBase8_injective (s + c) _ _ (ssColSum_lt_eight F b hb)
        (fun k => by dsimp only [ssTargetDigit]; split_ifs <;> omega) htarget
    have hvar_eq : ∀ i : Fin s,
        b ⟨2 * i.val, by omega⟩ + b ⟨2 * i.val + 1, by omega⟩ = 1 := by
      intro i
      have hi := congrFun hcol ⟨i.val, by omega⟩
      have hk : (⟨i.val, by omega⟩ : Fin (s + c)).val < s := i.isLt
      let S : Finset (Fin (2 * s + 2 * c)) := {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
      have hzero : ∀ r, r ∉ S → ssDigit F r ⟨i.val, by omega⟩ * b r = 0 := by
        intro r hr
        have hd0 : ssDigit F r ⟨i.val, by omega⟩ = 0 := by
          dsimp only [ssDigit]
          rw [dif_pos hk]
          split_ifs with hc
          · exfalso; apply hr
            have hcases : r.val = 2 * i.val ∨ r.val = 2 * i.val + 1 := by omega
            rcases hcases with h | h <;> simp [S, Fin.ext_iff, h]
          · rfl
        simp [hd0]
      have hsub : ∑ r, ssDigit F r ⟨i.val, by omega⟩ * b r = ∑ r ∈ S, ssDigit F r ⟨i.val, by omega⟩ * b r := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro r _ hr; exact hzero r hr
      have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * s + 2 * c)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      have hd1 : ssDigit F ⟨2 * i.val, by omega⟩ ⟨i.val, by omega⟩ = 1 := by
        dsimp only [ssDigit]; rw [dif_pos hk, if_pos ⟨by omega, by omega⟩]
      have hd2 : ssDigit F ⟨2 * i.val + 1, by omega⟩ ⟨i.val, by omega⟩ = 1 := by
        dsimp only [ssDigit]; rw [dif_pos hk, if_pos ⟨by omega, by omega⟩]
      rw [hsub, Finset.sum_pair hne, hd1, hd2, one_mul, one_mul] at hi
      simpa [ssTargetDigit, hk] using hi
    let x : Fin s → Bool := fun i => decide (b ⟨2 * i.val, by omega⟩ = 1)
    refine ⟨x, fun j => ?_⟩
    have hj := congrFun hcol ⟨s + j.val, by omega⟩
    have hk_not : ¬ (⟨s + j.val, by omega⟩ : Fin (s + c)).val < s := by simp
    have htar : ssTargetDigit s c ⟨s + j.val, by omega⟩ = 3 := by
      simp [ssTargetDigit, hk_not]
    rw [htar] at hj
    have hslack_le :
        b ⟨2 * s + 2 * j.val, by omega⟩ + b ⟨2 * s + 2 * j.val + 1, by omega⟩ ≤ 2 := by
      have h1 := hb ⟨2 * s + 2 * j.val, by omega⟩
      have h2 := hb ⟨2 * s + 2 * j.val + 1, by omega⟩
      omega
    have hex : ∃ r : Fin (2 * s + 2 * c), r.val < 2 * s ∧
        ssDigit F r ⟨s + j.val, by omega⟩ = 1 ∧ b r = 1 := by
      by_contra hnone
      push Not at hnone
      let Sslack : Finset (Fin (2 * s + 2 * c)) :=
        {⟨2 * s + 2 * j.val, by omega⟩, ⟨2 * s + 2 * j.val + 1, by omega⟩}
      have hzero : ∀ r, r ∉ Sslack → ssDigit F r ⟨s + j.val, by omega⟩ * b r = 0 := by
        intro r hr
        by_cases hrs : r.val < 2 * s
        · have hd0 : ssDigit F r ⟨s + j.val, by omega⟩ = 0 ∨ b r = 0 := by
            by_cases hd1 : ssDigit F r ⟨s + j.val, by omega⟩ = 1
            · right
              have hne1 := hnone r hrs hd1
              rcases hb r with h0 | h1
              · exact h0
              · exact (hne1 h1).elim
            · left
              have hle1 := ssDigit_le_one F r ⟨s + j.val, by omega⟩
              omega
          rcases hd0 with h | h <;> simp [h]
        · have hd0 : ssDigit F r ⟨s + j.val, by omega⟩ = 0 := by
            rw [ssDigit_clause_slack F r hrs j]
            split_ifs with hdiv
            · exfalso; apply hr
              have hcases : r.val = 2 * s + 2 * j.val ∨ r.val = 2 * s + 2 * j.val + 1 := by omega
              rcases hcases with h | h <;> simp [Sslack, Fin.ext_iff, h]
            · rfl
          simp [hd0]
      have hsub : ∑ r, ssDigit F r ⟨s + j.val, by omega⟩ * b r =
          ∑ r ∈ Sslack, ssDigit F r ⟨s + j.val, by omega⟩ * b r := by
        rw [← Finset.sum_subset (Finset.subset_univ Sslack)]
        intro r _ hr; exact hzero r hr
      have hne : (⟨2 * s + 2 * j.val, by omega⟩ : Fin (2 * s + 2 * c)) ≠ ⟨2 * s + 2 * j.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      rw [hsub, Finset.sum_pair hne] at hj
      have h1_le : ssDigit F ⟨2 * s + 2 * j.val, by omega⟩ ⟨s + j.val, by omega⟩ * b ⟨2 * s + 2 * j.val, by omega⟩ ≤
          b ⟨2 * s + 2 * j.val, by omega⟩ := by
        have := ssDigit_le_one F ⟨2 * s + 2 * j.val, by omega⟩ ⟨s + j.val, by omega⟩
        nlinarith
      have h2_le : ssDigit F ⟨2 * s + 2 * j.val + 1, by omega⟩ ⟨s + j.val, by omega⟩ * b ⟨2 * s + 2 * j.val + 1, by omega⟩ ≤
          b ⟨2 * s + 2 * j.val + 1, by omega⟩ := by
        have := ssDigit_le_one F ⟨2 * s + 2 * j.val + 1, by omega⟩ ⟨s + j.val, by omega⟩
        nlinarith
      omega
    obtain ⟨r, hrs, hd1, hbr⟩ := hex
    rw [ssDigit_clause_var F r hrs j] at hd1
    by_cases hor : (F.var j 0 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 0 = decide (r.val % 2 = 0)) ∨
        (F.var j 1 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 1 = decide (r.val % 2 = 0)) ∨
        (F.var j 2 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 2 = decide (r.val % 2 = 0))
    · have hx_val : x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0) := by
        dsimp only [x]
        by_cases hmod : r.val % 2 = 0
        · have hre : (⟨2 * (⟨r.val / 2, by omega⟩ : Fin s).val, by dsimp; omega⟩ : Fin (2 * s + 2 * c)) = r := by
            ext; dsimp; omega
          rw [hre, hbr]
          simp [hmod]
        · have hre : (⟨2 * (⟨r.val / 2, by omega⟩ : Fin s).val + 1, by dsimp; omega⟩ : Fin (2 * s + 2 * c)) = r := by
            ext; dsimp; omega
          have hsum := hvar_eq ⟨r.val / 2, by omega⟩
          rw [hre, hbr] at hsum
          have hb0 : b ⟨2 * (⟨r.val / 2, by omega⟩ : Fin s).val, by dsimp; omega⟩ = 0 := by omega
          simp [hb0, hmod]
      rcases hor with ⟨hv, hg⟩ | ⟨hv, hg⟩ | ⟨hv, hg⟩
      · refine ⟨0, ?_⟩; rw [hv, hg]; exact hx_val
      · refine ⟨1, ?_⟩; rw [hv, hg]; exact hx_val
      · refine ⟨2, ?_⟩; rw [hv, hg]; exact hx_val
    · rw [if_neg hor] at hd1
      omega
  · rintro ⟨x, hx⟩
    let kSat (j : Fin c) : ℕ :=
      ∑ _r ∈ (Finset.univ.filter fun r : Fin (2 * s + 2 * c) =>
        ∃ _hr : r.val < 2 * s, ssDigit F r ⟨s + j.val, by omega⟩ = 1 ∧
          x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0)), 1
    have hkSat_bounds : ∀ j : Fin c, 1 ≤ kSat j ∧ kSat j ≤ 3 := by
      intro j
      let Sfilt := Finset.univ.filter fun r : Fin (2 * s + 2 * c) =>
        ∃ _hr : r.val < 2 * s, ssDigit F r ⟨s + j.val, by omega⟩ = 1 ∧
          x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0)
      have hcard_eq : kSat j = Sfilt.card := by simp [kSat, Sfilt]
      rw [hcard_eq]
      constructor
      · obtain ⟨l, hl⟩ := hx j
        let r0 : Fin (2 * s + 2 * c) :=
          ⟨2 * (F.var j l).val + (if F.goal j l then 0 else 1), by
            have := (F.var j l).isLt; cases F.goal j l <;> simp <;> omega⟩
        have hrs : r0.val < 2 * s := by
          dsimp only [r0]; have := (F.var j l).isLt; cases F.goal j l <;> (simp; try omega)
        have hdiv : (⟨r0.val / 2, by omega⟩ : Fin s) = F.var j l := by
          ext; dsimp only [r0]; cases F.goal j l <;> (simp; try omega)
        have hmod : decide (r0.val % 2 = 0) = F.goal j l := by
          have hval : (2 * (F.var j l).val + (if F.goal j l then 0 else 1)) % 2 =
              if F.goal j l then 0 else 1 := by
            cases F.goal j l <;> simp
          dsimp only [r0]
          rw [hval]
          cases F.goal j l <;> simp
        have hr0_mem : r0 ∈ Sfilt := by
          simp only [Sfilt, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hrs, ?_, ?_⟩
          · rw [ssDigit_clause_var F r0 hrs j]
            have hor : (F.var j 0 = ⟨r0.val / 2, by omega⟩ ∧ F.goal j 0 = decide (r0.val % 2 = 0)) ∨
                (F.var j 1 = ⟨r0.val / 2, by omega⟩ ∧ F.goal j 1 = decide (r0.val % 2 = 0)) ∨
                (F.var j 2 = ⟨r0.val / 2, by omega⟩ ∧ F.goal j 2 = decide (r0.val % 2 = 0)) := by
              fin_cases l
              · left; exact ⟨hdiv.symm, hmod.symm⟩
              · right; left; exact ⟨hdiv.symm, hmod.symm⟩
              · right; right; exact ⟨hdiv.symm, hmod.symm⟩
            rw [if_pos hor]
          · rw [hdiv, hmod, hl]
        exact Finset.card_pos.mpr ⟨r0, hr0_mem⟩
      · let idxOf (l : Fin 3) : Fin (2 * s + 2 * c) :=
          ⟨2 * (F.var j l).val + (if F.goal j l then 0 else 1), by
            have := (F.var j l).isLt; cases F.goal j l <;> simp <;> omega⟩
        let S3 : Finset (Fin (2 * s + 2 * c)) := {idxOf 0, idxOf 1, idxOf 2}
        have hsub : Sfilt ⊆ S3 := by
          intro r hr
          simp only [Sfilt, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          obtain ⟨hrs, hd1, _⟩ := hr
          rw [ssDigit_clause_var F r hrs j] at hd1
          by_cases hor : (F.var j 0 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 0 = decide (r.val % 2 = 0)) ∨
              (F.var j 1 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 1 = decide (r.val % 2 = 0)) ∨
              (F.var j 2 = ⟨r.val / 2, by omega⟩ ∧ F.goal j 2 = decide (r.val % 2 = 0))
          · have hmem : ∀ l : Fin 3, F.var j l = ⟨r.val / 2, by omega⟩ ∧ F.goal j l = decide (r.val % 2 = 0) →
                r = idxOf l := by
              intro l ⟨hv, hg⟩
              ext; dsimp only [idxOf]
              have hv' : (F.var j l).val = r.val / 2 := congrArg Fin.val hv
              rw [hv', hg]
              by_cases hmod : r.val % 2 = 0 <;> simp [hmod] <;> omega
            rcases hor with h0 | h1 | h2
            · simp [S3, hmem 0 h0]
            · simp [S3, hmem 1 h1]
            · simp [S3, hmem 2 h2]
          · rw [if_neg hor] at hd1; omega
        have hle3 : S3.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        exact (Finset.card_le_card hsub).trans hle3
    let b : Fin (2 * s + 2 * c) → ℕ := fun r =>
      if hr : r.val < 2 * s then
        if x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0) then 1 else 0
      else
        let j : Fin c := ⟨(r.val - 2 * s) / 2, by omega⟩
        if r.val % 2 = 0 then (if kSat j ≤ 2 then 1 else 0)
        else (if kSat j ≤ 1 then 1 else 0)
    have hb_01 : ∀ r, b r = 0 ∨ b r = 1 := by
      intro r; dsimp only [b]; split_ifs <;> simp
    refine ⟨b, hb_01, ?_⟩
    change ∑ r, ssItem F r * b r = ssTarget s c
    rw [hsum_eq b, ssTarget]
    congr 1
    funext k
    by_cases hk : k.val < s
    · let i : Fin s := ⟨k.val, hk⟩
      let S : Finset (Fin (2 * s + 2 * c)) := {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
      have hzero : ∀ r, r ∉ S → ssDigit F r k * b r = 0 := by
        intro r hr
        have hd0 : ssDigit F r k = 0 := by
          dsimp only [ssDigit]; rw [dif_pos hk]
          split_ifs with hcond
          · exfalso; apply hr
            have hi_eq : i.val = k.val := rfl
            have hcases : r.val = 2 * i.val ∨ r.val = 2 * i.val + 1 := by omega
            rcases hcases with h | h <;> simp [S, Fin.ext_iff, h]
          · rfl
        simp [hd0]
      have hsub : ∑ r, ssDigit F r k * b r = ∑ r ∈ S, ssDigit F r k * b r := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro r _ hr; exact hzero r hr
      have hne : (⟨2 * i.val, by omega⟩ : Fin (2 * s + 2 * c)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      have hd1 : ssDigit F ⟨2 * i.val, by omega⟩ k = 1 := by
        dsimp only [ssDigit]; rw [dif_pos hk, if_pos ⟨by simp [i]; omega, by simp [i]⟩]
      have hd2 : ssDigit F ⟨2 * i.val + 1, by omega⟩ k = 1 := by
        dsimp only [ssDigit]; rw [dif_pos hk, if_pos ⟨by simp [i]; omega, by simp [i]; omega⟩]
      have hb1 : b ⟨2 * i.val, by omega⟩ = if x i = true then 1 else 0 := by
        have hlt1 : (⟨2 * i.val, by omega⟩ : Fin (2 * s + 2 * c)).val < 2 * s := by dsimp; omega
        dsimp only [b]; rw [dif_pos hlt1]
        have hdiv : (⟨(⟨2 * i.val, by omega⟩ : Fin (2 * s + 2 * c)).val / 2, by omega⟩ : Fin s) = i := by
          ext; dsimp; omega
        have hmod : decide ((⟨2 * i.val, by omega⟩ : Fin (2 * s + 2 * c)).val % 2 = 0) = true := by simp
        rw [hdiv, hmod]
      have hb2 : b ⟨2 * i.val + 1, by omega⟩ = if x i = false then 1 else 0 := by
        have hlt2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * s + 2 * c)).val < 2 * s := by dsimp; omega
        dsimp only [b]; rw [dif_pos hlt2]
        have hdiv : (⟨(⟨2 * i.val + 1, by omega⟩ : Fin (2 * s + 2 * c)).val / 2, by omega⟩ : Fin s) = i := by
          ext; dsimp; omega
        have hmod : decide ((⟨2 * i.val + 1, by omega⟩ : Fin (2 * s + 2 * c)).val % 2 = 0) = false := by
          rw [decide_eq_false_iff_not]; dsimp; omega
        rw [hdiv, hmod]
      rw [hsub, Finset.sum_pair hne, hd1, hd2, one_mul, one_mul, hb1, hb2]
      simp only [ssTargetDigit, hk, ↓reduceIte]
      cases x i <;> simp
    · let j : Fin c := ⟨k.val - s, by omega⟩
      have hk_eq : k = ⟨s + j.val, by omega⟩ := by ext; simp [j]; omega
      rw [hk_eq]
      have hvar_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * s + 2 * c) => r.val < 2 * s),
          ssDigit F r ⟨s + j.val, by omega⟩ * b r = kSat j := by
        have hfilt_eq : ∀ r : Fin (2 * s + 2 * c),
            (if r.val < 2 * s then ssDigit F r ⟨s + j.val, by omega⟩ * b r else 0) =
              if (∃ _hr : r.val < 2 * s, ssDigit F r ⟨s + j.val, by omega⟩ = 1 ∧
                x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0)) then 1 else 0 := by
          intro r
          by_cases hrs : r.val < 2 * s
          · rw [if_pos hrs]
            dsimp only [b]
            rw [dif_pos hrs]
            have hd_le := ssDigit_le_one F r ⟨s + j.val, by omega⟩
            by_cases hd1 : ssDigit F r ⟨s + j.val, by omega⟩ = 1
            · by_cases hx1 : x ⟨r.val / 2, by omega⟩ = decide (r.val % 2 = 0)
              · simp [hrs, hd1, hx1]
              · simp [hrs, hd1, hx1]
            · have hd0 : ssDigit F r ⟨s + j.val, by omega⟩ = 0 := by omega
              simp [hrs, hd0, hd1]
          · simp [hrs]
        rw [Finset.sum_filter]
        simp_rw [hfilt_eq, ← Finset.sum_filter]
        rfl
      have hslack_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * s + 2 * c) => ¬ r.val < 2 * s),
          ssDigit F r ⟨s + j.val, by omega⟩ * b r =
            (if kSat j ≤ 2 then 1 else 0) + (if kSat j ≤ 1 then 1 else 0) := by
        let r1 : Fin (2 * s + 2 * c) := ⟨2 * s + 2 * j.val, by omega⟩
        let r2 : Fin (2 * s + 2 * c) := ⟨2 * s + 2 * j.val + 1, by omega⟩
        let Sslack : Finset (Fin (2 * s + 2 * c)) := {r1, r2}
        have hzero : ∀ r, r ∉ Sslack →
            (if ¬ r.val < 2 * s then ssDigit F r ⟨s + j.val, by omega⟩ * b r else 0) = 0 := by
          intro r hr
          by_cases hrs : r.val < 2 * s
          · rw [if_neg (not_not.mpr hrs)]
          · rw [if_pos hrs]
            have hd0 : ssDigit F r ⟨s + j.val, by omega⟩ = 0 := by
              rw [ssDigit_clause_slack F r hrs j]
              split_ifs with hdiv
              · exfalso; apply hr
                have hdiv' : (r.val - 2 * s) / 2 = j.val := by simpa using hdiv
                have hcases : r.val = 2 * s + 2 * j.val ∨ r.val = 2 * s + 2 * j.val + 1 := by omega
                rcases hcases with h | h <;> simp [Sslack, r1, r2, Fin.ext_iff, h]
              · rfl
            simp [hd0]
        have hsub : ∑ r, (if ¬ r.val < 2 * s then ssDigit F r ⟨s + j.val, by omega⟩ * b r else 0) =
            ∑ r ∈ Sslack, (if ¬ r.val < 2 * s then ssDigit F r ⟨s + j.val, by omega⟩ * b r else 0) := by
          rw [← Finset.sum_subset (Finset.subset_univ Sslack)]
          intro r _ hr; exact hzero r hr
        have hne : r1 ≠ r2 := by simp [r1, r2, Fin.ext_iff]
        rw [Finset.sum_filter, hsub, Finset.sum_pair hne]
        have hs1 : ¬ r1.val < 2 * s := by dsimp [r1]; omega
        have hs2 : ¬ r2.val < 2 * s := by dsimp [r2]; omega
        have hd1 : ssDigit F r1 ⟨s + j.val, by omega⟩ = 1 := by
          rw [ssDigit_clause_slack F r1 hs1 j, if_pos (by dsimp [r1]; omega)]
        have hd2 : ssDigit F r2 ⟨s + j.val, by omega⟩ = 1 := by
          rw [ssDigit_clause_slack F r2 hs2 j, if_pos (by dsimp [r2]; omega)]
        have hb1 : b r1 = if kSat j ≤ 2 then 1 else 0 := by
          dsimp only [b]; rw [dif_neg hs1]
          have hmod : r1.val % 2 = 0 := by dsimp [r1]; omega
          have hj1 : (⟨(r1.val - 2 * s) / 2, by omega⟩ : Fin c) = j := by ext; dsimp [r1]; omega
          rw [if_pos hmod, hj1]
        have hb2 : b r2 = if kSat j ≤ 1 then 1 else 0 := by
          dsimp only [b]; rw [dif_neg hs2]
          have hmod : r2.val % 2 ≠ 0 := by dsimp [r2]; omega
          have hj2 : (⟨(r2.val - 2 * s) / 2, by omega⟩ : Fin c) = j := by ext; dsimp [r2]; omega
          rw [if_neg hmod, hj2]
        rw [if_pos hs1, if_pos hs2, hd1, hd2, hb1, hb2, one_mul, one_mul]
      have hsplit : ∑ r : Fin (2 * s + 2 * c), ssDigit F r ⟨s + j.val, by omega⟩ * b r =
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * s + 2 * c) => r.val < 2 * s),
            ssDigit F r ⟨s + j.val, by omega⟩ * b r) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin (2 * s + 2 * c) => ¬ r.val < 2 * s),
            ssDigit F r ⟨s + j.val, by omega⟩ * b r) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (2 * s + 2 * c) => r.val < 2 * s)]
      rw [hsplit, hvar_sum, hslack_sum]
      simp only [ssTargetDigit, show ¬ (⟨s + j.val, by omega⟩ : Fin (s + c)).val < s by simp, ↓reduceIte]
      have ⟨hlo, hhi⟩ := hkSat_bounds j
      by_cases h1 : kSat j ≤ 1 <;> by_cases h2 : kSat j ≤ 2
      · simp [h1, h2]; omega
      · omega
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

end Base8SubsetSumMath

/-! ## 5B. Polynomial-Time Reduction `threeSATLang` → `SubsetSumLang SLC.Master.encodeSSInstance` -/

section ThreeSATToSubsetSum

open SLC.Complexity.AlgebraicOrbits
open SLC.Periodic

private theorem polyTime_and {c1 c2 : Word → Word}
    (h1 : _root_.Complexity.PolyTime c1) (h2 : _root_.Complexity.PolyTime c2) :
    _root_.Complexity.PolyTime (fun x => if !(c1 x).isEmpty && !(c2 x).isEmpty then [true] else []) :=
  _root_.Complexity.polyTime_congr
    (fun x => by cases h1x : (c1 x).isEmpty <;> cases h2x : (c2 x).isEmpty <;> simp)
    (polyTime_ite h1 (polyTime_ite h2 (polyTime_const [true]) (polyTime_const [])) (polyTime_const []))

private theorem polyTime_or {c1 c2 : Word → Word}
    (h1 : _root_.Complexity.PolyTime c1) (h2 : _root_.Complexity.PolyTime c2) :
    _root_.Complexity.PolyTime (fun x => if !(c1 x).isEmpty || !(c2 x).isEmpty then [true] else []) :=
  _root_.Complexity.polyTime_congr
    (fun x => by cases h1x : (c1 x).isEmpty <;> cases h2x : (c2 x).isEmpty <;> simp)
    (polyTime_ite h1 (polyTime_const [true]) (polyTime_ite h2 (polyTime_const [true]) (polyTime_const [])))

/-- Fixed unsatisfiable Subset-Sum word (`0` items, target `1`). -/
def badSSWord : Word :=
  SLC.Master.encodeSSInstance ⟨0, Fin.elim0, 1⟩

/-- Fixed satisfiable Subset-Sum word (`0` items, target `0`). -/
def trueSSWord : Word :=
  SLC.Master.encodeSSInstance ⟨0, Fin.elim0, 0⟩

private theorem not_subsetSumLang_badSSWord :
    ¬ SubsetSumLang SLC.Master.encodeSSInstance badSSWord := by
  intro h
  rw [badSSWord, subsetSumLang_iff SLC.Master.encodeSSInstance_injective] at h
  obtain ⟨b, _, hsum⟩ := h
  simp at hsum

private theorem subsetSumLang_trueSSWord :
    SubsetSumLang SLC.Master.encodeSSInstance trueSSWord := by
  rw [trueSSWord, subsetSumLang_iff SLC.Master.encodeSSInstance_injective]
  exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩

/-- Check whether `cl` encodes a 3-SAT clause with all 3 variables `< bitsToNat sBin`,
given packed input `p = pair sBin cl`. -/
def checkClause3Word (p : Word) : Word :=
  let sBin := fst p
  let cl := sndWord p
  if (unpair cl).isSome then
    let w0 := fst cl
    let r1 := sndWord cl
    if (unpair r1).isSome then
      let w1 := fst r1
      let w2 := sndWord r1
      if !w0.isEmpty && !w1.isEmpty && !w2.isEmpty then
        if !(isValidEncodeNatWord w0.tail).isEmpty &&
           !(isValidEncodeNatWord w1.tail).isEmpty &&
           !(isValidEncodeNatWord w2.tail).isEmpty &&
           !(binLtWord w0.tail sBin).isEmpty &&
           !(binLtWord w1.tail sBin).isEmpty &&
           !(binLtWord w2.tail sBin).isEmpty then [true] else []
      else []
    else []
  else []

theorem polyTime_checkClause3 : _root_.Complexity.PolyTime checkClause3Word := by
  let sBin : Word → Word := fst
  let cl : Word → Word := sndWord
  let w0 : Word → Word := fun p => fst (cl p)
  let r1 : Word → Word := fun p => sndWord (cl p)
  let w1 : Word → Word := fun p => fst (r1 p)
  let w2 : Word → Word := fun p => sndWord (r1 p)
  have hsBin : _root_.Complexity.PolyTime sBin := polyTime_fst
  have hcl : _root_.Complexity.PolyTime cl := polyTime_snd
  have hw0 : _root_.Complexity.PolyTime w0 := _root_.Complexity.polyTime_comp polyTime_fst hcl
  have hr1 : _root_.Complexity.PolyTime r1 := _root_.Complexity.polyTime_comp polyTime_snd hcl
  have hw1 : _root_.Complexity.PolyTime w1 := _root_.Complexity.polyTime_comp polyTime_fst hr1
  have hw2 : _root_.Complexity.PolyTime w2 := _root_.Complexity.polyTime_comp polyTime_snd hr1
  have hw0t : _root_.Complexity.PolyTime (fun p => (w0 p).tail) := _root_.Complexity.polyTime_comp polyTime_tail hw0
  have hw1t : _root_.Complexity.PolyTime (fun p => (w1 p).tail) := _root_.Complexity.polyTime_comp polyTime_tail hw1
  have hw2t : _root_.Complexity.PolyTime (fun p => (w2 p).tail) := _root_.Complexity.polyTime_comp polyTime_tail hw2
  have hc_pair1 : _root_.Complexity.PolyTime (fun p => if (unpair (cl p)).isSome then [true] else []) :=
    _root_.Complexity.polyTime_comp polyTime_isPair hcl
  have hc_pair2 : _root_.Complexity.PolyTime (fun p => if (unpair (r1 p)).isSome then [true] else []) :=
    _root_.Complexity.polyTime_comp polyTime_isPair hr1
  have hc_nonempty : _root_.Complexity.PolyTime (fun p => if !(w0 p).isEmpty && !(w1 p).isEmpty && !(w2 p).isEmpty then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun p => by
      cases (w0 p).isEmpty <;> cases (w1 p).isEmpty <;> cases (w2 p).isEmpty <;> simp)
      (polyTime_and (polyTime_and hw0 hw1) hw2)
  have hc_v0 := _root_.Complexity.polyTime_comp polyTime_isValidEncodeNat hw0t
  have hc_v1 := _root_.Complexity.polyTime_comp polyTime_isValidEncodeNat hw1t
  have hc_v2 := _root_.Complexity.polyTime_comp polyTime_isValidEncodeNat hw2t
  have hc_l0 := polyTime_binLt hw0t hsBin
  have hc_l1 := polyTime_binLt hw1t hsBin
  have hc_l2 := polyTime_binLt hw2t hsBin
  have hc_vals : _root_.Complexity.PolyTime (fun p =>
      if !(isValidEncodeNatWord (w0 p).tail).isEmpty &&
         !(isValidEncodeNatWord (w1 p).tail).isEmpty &&
         !(isValidEncodeNatWord (w2 p).tail).isEmpty &&
         !(binLtWord (w0 p).tail (sBin p)).isEmpty &&
         !(binLtWord (w1 p).tail (sBin p)).isEmpty &&
         !(binLtWord (w2 p).tail (sBin p)).isEmpty then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun p => by
      cases (isValidEncodeNatWord (w0 p).tail).isEmpty <;>
      cases (isValidEncodeNatWord (w1 p).tail).isEmpty <;>
      cases (isValidEncodeNatWord (w2 p).tail).isEmpty <;>
      cases (binLtWord (w0 p).tail (sBin p)).isEmpty <;>
      cases (binLtWord (w1 p).tail (sBin p)).isEmpty <;>
      cases (binLtWord (w2 p).tail (sBin p)).isEmpty <;> simp)
      (polyTime_and (polyTime_and (polyTime_and (polyTime_and (polyTime_and hc_v0 hc_v1) hc_v2) hc_l0) hc_l1) hc_l2)
  refine _root_.Complexity.polyTime_congr (fun p => ?_)
    (polyTime_ite hc_pair1 (polyTime_ite hc_pair2 (polyTime_ite hc_nonempty hc_vals (polyTime_const [])) (polyTime_const [])) (polyTime_const []))
  dsimp only [checkClause3Word, sBin, cl, w0, r1, w1, w2]
  by_cases h1 : (unpair (sndWord p)).isSome
  · rw [if_pos h1, if_pos h1]
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    by_cases h2 : (unpair (sndWord (sndWord p))).isSome
    · rw [if_pos h2, if_pos h2]
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      by_cases h3 : !(fst (sndWord p)).isEmpty && !(fst (sndWord (sndWord p))).isEmpty &&
          !(sndWord (sndWord (sndWord p))).isEmpty
      · rw [if_pos h3, if_pos h3]; simp
      · rw [if_neg h3, if_neg h3]; simp
    · rw [if_neg h2, if_neg h2]; simp
  · rw [if_neg h1, if_neg h1]; simp

private theorem checkClause3Word_eq_iff (s : ℕ) (cl : Word) :
    checkClause3Word (pair (encodeNat s) cl) = [true] ↔
      ∃ c3 : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool),
        decodeClause3 cl = some c3 ∧ c3.1.1 < s ∧ c3.2.1.1 < s ∧ c3.2.2.1 < s := by
  constructor
  · intro h
    dsimp only [checkClause3Word] at h
    simp only [fst_pair, sndWord_pair] at h
    split_ifs at h with h1 h2 h3 h4
    · cases hu1 : unpair cl with
      | none => simp [hu1] at h1
      | some p1 =>
        rcases p1 with ⟨w0, r1⟩
        have hcl_eq := pair_of_unpair hu1
        have hw0_eq : fst cl = w0 := by rw [hcl_eq, fst_pair]
        have hr1_eq : sndWord cl = r1 := by rw [hcl_eq, sndWord_pair]
        rw [hr1_eq] at h2
        cases hu2 : unpair r1 with
        | none => simp [hu2] at h2
        | some p2 =>
          rcases p2 with ⟨w1, w2⟩
          have hr1_eq2 := pair_of_unpair hu2
          have hw1_eq : fst (sndWord cl) = w1 := by rw [hr1_eq, hr1_eq2, fst_pair]
          have hw2_eq : sndWord (sndWord cl) = w2 := by rw [hr1_eq, hr1_eq2, sndWord_pair]
          rw [hw0_eq, hw1_eq, hw2_eq] at h3 h4
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h3 h4
          obtain ⟨⟨hne0, hne1⟩, hne2⟩ := h3
          obtain ⟨⟨⟨⟨⟨hv0, hv1⟩, hv2⟩, hl0⟩, hl1⟩, hl2⟩ := h4
          cases w0 with
          | nil => contradiction
          | cons b0 t0 =>
            cases w1 with
            | nil => contradiction
            | cons b1 t1 =>
              cases w2 with
              | nil => contradiction
              | cons b2 t2 =>
                simp only [List.tail_cons] at hv0 hv1 hv2 hl0 hl1 hl2
                have hd0 : (decodeNat t0).isSome := by
                  dsimp only [isValidEncodeNatWord] at hv0; split_ifs at hv0 with hs <;> simp_all
                have hd1 : (decodeNat t1).isSome := by
                  dsimp only [isValidEncodeNatWord] at hv1; split_ifs at hv1 with hs <;> simp_all
                have hd2 : (decodeNat t2).isSome := by
                  dsimp only [isValidEncodeNatWord] at hv2; split_ifs at hv2 with hs <;> simp_all
                obtain ⟨v0, hv0_some⟩ := Option.isSome_iff_exists.mp hd0
                obtain ⟨v1, hv1_some⟩ := Option.isSome_iff_exists.mp hd1
                obtain ⟨v2, hv2_some⟩ := Option.isSome_iff_exists.mp hd2
                have ht0 : t0 = encodeNat v0 := (decodeNat_eq_some_iff t0 v0).mp hv0_some
                have ht1 : t1 = encodeNat v1 := (decodeNat_eq_some_iff t1 v1).mp hv1_some
                have ht2 : t2 = encodeNat v2 := (decodeNat_eq_some_iff t2 v2).mp hv2_some
                have hlt0 : v0 < s := by
                  rw [ht0] at hl0
                  have : binLtWord (encodeNat v0) (encodeNat s) = [true] := by
                    dsimp only [binLtWord] at hl0 ⊢; split_ifs at hl0 ⊢ <;> simp_all
                  exact (binLtWord_encodeNat_iff v0 s).mp this
                have hlt1 : v1 < s := by
                  rw [ht1] at hl1
                  have : binLtWord (encodeNat v1) (encodeNat s) = [true] := by
                    dsimp only [binLtWord] at hl1 ⊢; split_ifs at hl1 ⊢ <;> simp_all
                  exact (binLtWord_encodeNat_iff v1 s).mp this
                have hlt2 : v2 < s := by
                  rw [ht2] at hl2
                  have : binLtWord (encodeNat v2) (encodeNat s) = [true] := by
                    dsimp only [binLtWord] at hl2 ⊢; split_ifs at hl2 ⊢ <;> simp_all
                  exact (binLtWord_encodeNat_iff v2 s).mp this
                refine ⟨((v0, b0), (v1, b1), (v2, b2)), ?_, hlt0, hlt1, hlt2⟩
                rw [hcl_eq, hr1_eq2, ht0, ht1, ht2]
                change decodeClause3 (encodeClause3 ((v0, b0), (v1, b1), (v2, b2))) = _
                simp
  · rintro ⟨⟨⟨v0, b0⟩, ⟨v1, b1⟩, ⟨v2, b2⟩⟩, hdec, hv0, hv1, hv2⟩
    have hcl := (decodeClause3_eq_some_iff cl _).mp hdec
    rw [hcl]
    dsimp only [checkClause3Word, encodeClause3, encodeLiteral]
    simp only [fst_pair, sndWord_pair, unpair_pair, Option.isSome_some, ↓reduceIte,
      List.isEmpty_cons, Bool.not_false, Bool.and_self, List.tail_cons]
    have hok0 : isValidEncodeNatWord (encodeNat v0) = [true] := by simp [isValidEncodeNatWord]
    have hok1 : isValidEncodeNatWord (encodeNat v1) = [true] := by simp [isValidEncodeNatWord]
    have hok2 : isValidEncodeNatWord (encodeNat v2) = [true] := by simp [isValidEncodeNatWord]
    have hlt0 : binLtWord (encodeNat v0) (encodeNat s) = [true] := (binLtWord_encodeNat_iff v0 s).mpr hv0
    have hlt1 : binLtWord (encodeNat v1) (encodeNat s) = [true] := (binLtWord_encodeNat_iff v1 s).mpr hv1
    have hlt2 : binLtWord (encodeNat v2) (encodeNat s) = [true] := (binLtWord_encodeNat_iff v2 s).mpr hv2
    simp [hok0, hok1, hok2, hlt0, hlt1, hlt2]

private def check3SATStep (st : Word) : Word :=
  let head := fst st
  let ok := fst head
  let sBin := sndWord head
  let body := sndWord st
  let cur := fst body
  let cUnary := sndWord body
  if !ok.isEmpty then
    if !cur.isEmpty then
      if (unpair cur).isSome then
        let cl := fst cur
        let rest := sndWord cur
        if !(checkClause3Word (pair sBin cl)).isEmpty then
          pair (pair [true] sBin) (pair rest (true :: cUnary))
        else pair (pair [] sBin) (pair [] [])
      else pair (pair [] sBin) (pair [] [])
    else st
  else st

private theorem polyTime_check3SATStep : _root_.Complexity.PolyTime check3SATStep := by
  let ok : Word → Word := fun st => fst (fst st)
  let sBin : Word → Word := fun st => sndWord (fst st)
  let cur : Word → Word := fun st => fst (sndWord st)
  let cUnary : Word → Word := fun st => sndWord (sndWord st)
  have hok : _root_.Complexity.PolyTime ok := _root_.Complexity.polyTime_comp polyTime_fst polyTime_fst
  have hsBin : _root_.Complexity.PolyTime sBin := _root_.Complexity.polyTime_comp polyTime_snd polyTime_fst
  have hcur : _root_.Complexity.PolyTime cur := _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have hcUnary : _root_.Complexity.PolyTime cUnary := _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have hcl : _root_.Complexity.PolyTime (fun st => fst (cur st)) := _root_.Complexity.polyTime_comp polyTime_fst hcur
  have hrest : _root_.Complexity.PolyTime (fun st => sndWord (cur st)) := _root_.Complexity.polyTime_comp polyTime_snd hcur
  have hc_pair : _root_.Complexity.PolyTime (fun st => if (unpair (cur st)).isSome then [true] else []) :=
    _root_.Complexity.polyTime_comp polyTime_isPair hcur
  have hc_cl : _root_.Complexity.PolyTime (fun st => checkClause3Word (pair (sBin st) (fst (cur st)))) :=
    _root_.Complexity.polyTime_comp polyTime_checkClause3 (polyTime_pair_fun hsBin hcl)
  let failSt : Word → Word := fun st => pair (pair [] (sBin st)) (pair [] [])
  have hfail : _root_.Complexity.PolyTime failSt :=
    polyTime_pair_fun (polyTime_pair_fun (polyTime_const []) hsBin) (polyTime_const (pair [] []))
  let nextSt : Word → Word := fun st =>
    pair (pair [true] (sBin st)) (pair (sndWord (cur st)) (true :: cUnary st))
  have hnext : _root_.Complexity.PolyTime nextSt :=
    polyTime_pair_fun (polyTime_pair_fun (polyTime_const [true]) hsBin)
      (polyTime_pair_fun hrest (_root_.Complexity.polyTime_comp (polyTime_cons true) hcUnary))
  refine _root_.Complexity.polyTime_congr (fun st => ?_)
    (polyTime_ite hok (polyTime_ite hcur (polyTime_ite hc_pair (polyTime_ite hc_cl hnext hfail) hfail) polyTime_id_fun) polyTime_id_fun)
  dsimp only [check3SATStep, ok, sBin, cur, cUnary, failSt, nextSt]
  by_cases h1 : (fst (fst st)).isEmpty
  · simp [h1]
  · simp only [h1, Bool.not_false, ↓reduceIte]
    by_cases h2 : (fst (sndWord st)).isEmpty
    · simp [h2]
    · simp only [h2, Bool.not_false, ↓reduceIte]
      by_cases h3 : (unpair (fst (sndWord st))).isSome
      · simp [h3]
      · simp [h3]

/-- Validate and parse a `threeSATLang` input `w`.
Returns `pair [true] (pair (unary s) (pair (unary c) wcls))` if `decodeFormula3SAT w = some ⟨s, c, F⟩`, else `[]`. -/
def check3SATWord (w : Word) : Word :=
  if (unpair w).isSome then
    let ws := fst w
    let wcls := sndWord w
    if ws == List.replicate ws.length true then
      let sBin := unaryToEncodeNatWord ws
      let finSt := (check3SATStep^[w.length]) (pair (pair [true] sBin) (pair wcls []))
      let ok := fst (fst finSt)
      let cur := fst (sndWord finSt)
      let cUnary := sndWord (sndWord finSt)
      if !ok.isEmpty && cur.isEmpty then
        pair [true] (pair ws (pair cUnary wcls))
      else []
    else []
  else []

theorem polyTime_check3SAT : _root_.Complexity.PolyTime check3SATWord := by
  let ws : Word → Word := fst
  let wcls : Word → Word := sndWord
  let sBin : Word → Word := fun w => unaryToEncodeNatWord (ws w)
  have hsBin : _root_.Complexity.PolyTime sBin :=
    _root_.Complexity.polyTime_comp polyTime_unaryToEncodeNat polyTime_fst
  let init : Word → Word := fun w => pair (pair [true] (sBin w)) (pair (wcls w) [])
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun (polyTime_pair_fun (polyTime_const [true]) hsBin) (polyTime_pair_fun polyTime_snd (polyTime_const []))
  obtain ⟨cs, ks, hls⟩ := _root_.Complexity.polyTime_output_length hsBin
  let B : ℕ → ℕ := fun n => 4 * _root_.Complexity.powerBound cs ks n + 4 * n + 20
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 4).mul (_root_.Complexity.PolynomialBound.power cs ks)).add
      ((_root_.Complexity.PolynomialBound.constant 4).mul _root_.Complexity.PolynomialBound.identity)).add
      (_root_.Complexity.PolynomialBound.constant 20)
  have hinv : ∀ (sb cur0 : Word) (i : ℕ),
      (∃ cur cU, (check3SATStep^[i]) (pair (pair [true] sb) (pair cur0 [])) =
          pair (pair [true] sb) (pair cur cU) ∧ cur.length + 2 * cU.length ≤ cur0.length) ∨
        (check3SATStep^[i]) (pair (pair [true] sb) (pair cur0 [])) = pair (pair [] sb) (pair [] []) := by
    intro sb cur0 i
    induction i with
    | zero => left; exact ⟨cur0, [], rfl, by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨cur, cU, hst, hle⟩ | hfail
      · rw [hst]
        dsimp only [check3SATStep]
        simp only [fst_pair, sndWord_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
        by_cases hemp : cur.isEmpty
        · rw [if_neg (by simp [hemp])]
          left; exact ⟨cur, cU, rfl, hle⟩
        · rw [if_pos (by simp [hemp])]
          by_cases hup : (unpair cur).isSome
          · rw [if_pos hup]
            obtain ⟨⟨cl, rest⟩, hup_eq⟩ := Option.isSome_iff_exists.mp hup
            have hcur_eq := pair_of_unpair hup_eq
            have hlen_cur : 2 * cl.length + 2 + rest.length = cur.length := by rw [hcur_eq, length_pair]
            have hrest_eq : sndWord cur = rest := by rw [hcur_eq, sndWord_pair]
            rw [hrest_eq]
            by_cases hchk : !(checkClause3Word (pair sb (fst cur))).isEmpty
            · rw [if_pos hchk]
              left; exact ⟨rest, true :: cU, rfl, by simp; omega⟩
            · rw [if_neg hchk]; right; rfl
          · rw [if_neg hup]; right; rfl
      · rw [hfail]
        right
        dsimp only [check3SATStep]
        simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hlen : ∀ w i, i ≤ w.length → ((check3SATStep^[i]) (init w)).length ≤ B w.length := by
    intro w i _
    dsimp only [init]
    have hsb_le := hls w
    have hwcls_le : (wcls w).length ≤ w.length := by
      dsimp only [wcls, sndWord]
      cases hu : unpair w with
      | none => simp
      | some p =>
        have hp := pair_of_unpair hu
        have hl := congrArg List.length hp
        simp only [length_pair] at hl
        simp only [Option.elim_some]
        omega
    rcases hinv (sBin w) (wcls w) i with ⟨cur, cU, hst, hle⟩ | hfail
    · rw [hst]
      simp only [length_pair, List.length_cons, List.length_nil, B]
      omega
    · rw [hfail]
      simp only [length_pair, List.length_nil, B]
      omega
  have hloop : _root_.Complexity.PolyTime (fun w => (check3SATStep^[w.length]) (init w)) :=
    polyTime_boundedLoop hinit polyTime_check3SATStep polyTime_unaryLen hB hlen
  let finSt : Word → Word := fun w => (check3SATStep^[w.length]) (init w)
  have hfin : _root_.Complexity.PolyTime finSt := hloop
  have h_ok : _root_.Complexity.PolyTime (fun w => fst (fst (finSt w))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_fst hfin)
  have h_cur : _root_.Complexity.PolyTime (fun w => fst (sndWord (finSt w))) :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hfin)
  have h_cU : _root_.Complexity.PolyTime (fun w => sndWord (sndWord (finSt w))) :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd hfin)
  have h_isP : _root_.Complexity.PolyTime (fun w => if (unpair w).isSome then [true] else []) := polyTime_isPair
  have h_allT : _root_.Complexity.PolyTime (fun w => if ws w == List.replicate (ws w).length true then [true] else []) :=
    polyTime_wordEq polyTime_fst (_root_.Complexity.polyTime_comp polyTime_unaryLen polyTime_fst)
  have h_curNil : _root_.Complexity.PolyTime (fun w => if (fst (sndWord (finSt w))).isEmpty then [true] else []) :=
    _root_.Complexity.polyTime_congr (fun w => by cases (fst (sndWord (finSt w))).isEmpty <;> simp)
      (polyTime_ite h_cur (polyTime_const []) (polyTime_const [true]))
  have h_finCond := polyTime_and h_ok h_curNil
  have h_out : _root_.Complexity.PolyTime (fun w => pair [true] (pair (ws w) (pair (sndWord (sndWord (finSt w))) (wcls w)))) :=
    polyTime_pair_fun (polyTime_const [true])
      (polyTime_pair_fun polyTime_fst (polyTime_pair_fun h_cU polyTime_snd))
  refine _root_.Complexity.polyTime_congr (fun w => ?_)
    (polyTime_ite h_isP (polyTime_ite h_allT (polyTime_ite h_finCond h_out (polyTime_const [])) (polyTime_const [])) (polyTime_const []))
  dsimp only [check3SATWord]
  by_cases h1 : (unpair w).isSome
  · rw [if_pos h1, if_pos h1]
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    by_cases h2 : (fst w == List.replicate (fst w).length true) = true
    · rw [if_pos h2]
      dsimp only [ws]
      rw [if_pos h2]
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      dsimp only [ws, wcls, finSt, init, sBin]
      cases hok_e : (fst (fst ((check3SATStep^[w.length]) (pair (pair [true] (unaryToEncodeNatWord (fst w))) (pair (sndWord w) []))))).isEmpty <;>
        cases hcur_e : (fst (sndWord ((check3SATStep^[w.length]) (pair (pair [true] (unaryToEncodeNatWord (fst w))) (pair (sndWord w) []))))).isEmpty <;>
        simp [hok_e, hcur_e]
    · rw [if_neg h2]
      dsimp only [ws]
      rw [if_neg h2]
      simp
  · rw [if_neg h1, if_neg h1]
    simp

private theorem check3SATStep_sound (s : ℕ) :
    ∀ (i : ℕ) (cur : Word) (k : ℕ) (cU : Word),
      (check3SATStep^[i]) (pair (pair [true] (encodeNat s)) (pair cur (unary k))) =
        pair (pair [true] (encodeNat s)) (pair [] cU) →
      ∃ cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)),
        decodeList decodeClause3 cur = some cls ∧
        (∀ j : Fin cls.length, cls[j.val].1.1 < s ∧ cls[j.val].2.1.1 < s ∧ cls[j.val].2.2.1 < s) ∧
        cU = unary (k + cls.length) := by
  intro i
  induction i with
  | zero =>
    intro cur k cU h
    simp only [Function.iterate_zero, id_eq] at h
    have h1 := congrArg (fun z => sndWord (sndWord z)) h
    have h2 := congrArg (fun z => fst (sndWord z)) h
    simp only [fst_pair, sndWord_pair] at h1 h2
    subst h2
    refine ⟨[], ?_, fun j => Fin.elim0 j, ?_⟩
    · simp [decodeList]
    · simpa using h1.symm
  | succ i ih =>
    intro cur k cU h
    rw [Function.iterate_succ_apply] at h
    dsimp only [check3SATStep] at h
    simp only [fst_pair, sndWord_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at h
    by_cases hemp : cur.isEmpty
    · rw [if_neg (by simp [hemp])] at h
      have hcur_nil : cur = [] := List.isEmpty_iff.mp hemp
      subst hcur_nil
      have h1 := ih [] k cU h
      exact h1
    · rw [if_pos (by simp [hemp])] at h
      by_cases hup : (unpair cur).isSome
      · rw [if_pos hup] at h
        obtain ⟨⟨cl, rest⟩, hu⟩ := Option.isSome_iff_exists.mp hup
        have hcur_eq := pair_of_unpair hu
        have hcl_eq : fst cur = cl := by rw [hcur_eq, fst_pair]
        have hrest_eq : sndWord cur = rest := by rw [hcur_eq, sndWord_pair]
        rw [hcl_eq, hrest_eq] at h
        by_cases hchk : !(checkClause3Word (pair (encodeNat s) cl)).isEmpty
        · rw [if_pos hchk] at h
          have hchk_true : checkClause3Word (pair (encodeNat s) cl) = [true] := by
            dsimp only [checkClause3Word] at hchk ⊢
            split_ifs at hchk ⊢ <;> simp_all
          obtain ⟨c3, hc3_dec, hb0, hb1, hb2⟩ := (checkClause3Word_eq_iff s cl).mp hchk_true
          have hnext_u : true :: unary k = unary (k + 1) := by simp [unary, List.replicate_succ]
          rw [hnext_u] at h
          obtain ⟨cls, hcls_dec, hcls_b, hcU_eq⟩ := ih rest (k + 1) cU h
          refine ⟨c3 :: cls, ?_, ?_, ?_⟩
          · rw [hcur_eq, decodeList, if_neg (pair_ne_nil _ _)]
            split <;> simp_all [unpair_pair]
          · intro j
            rcases j with ⟨_ | j', hjlt⟩
            · exact ⟨hb0, hb1, hb2⟩
            · exact hcls_b ⟨j', by simp at hjlt; omega⟩
          · rw [hcU_eq]; simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 cls.length]
        · rw [if_neg hchk] at h
          have hfail_fix : ∀ m, (check3SATStep^[m]) (pair (pair [] (encodeNat s)) (pair [] [])) =
              pair (pair [] (encodeNat s)) (pair [] []) := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              rw [Function.iterate_succ_apply', ihm]
              dsimp only [check3SATStep]
              simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hfail_fix] at h
          have hbad := congrArg (fun z => fst (fst z)) h
          simp only [fst_pair] at hbad
          cases hbad
      · rw [if_neg hup] at h
        have hfail_fix : ∀ m, (check3SATStep^[m]) (pair (pair [] (encodeNat s)) (pair [] [])) =
            pair (pair [] (encodeNat s)) (pair [] []) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply', ihm]
            dsimp only [check3SATStep]
            simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hfail_fix] at h
        have hbad := congrArg (fun z => fst (fst z)) h
        simp only [fst_pair] at hbad
        cases hbad

private theorem check3SATStep_nil (sb cU : Word) :
    check3SATStep (pair (pair [true] sb) (pair [] cU)) = pair (pair [true] sb) (pair [] cU) := by
  dsimp only [check3SATStep]
  simp only [fst_pair, sndWord_pair, List.isEmpty_cons, List.isEmpty_nil,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem check3SATStep_cons (sb cl rest cU : Word) :
    check3SATStep (pair (pair [true] sb) (pair (pair cl rest) cU)) =
      if !(checkClause3Word (pair sb cl)).isEmpty then
        pair (pair [true] sb) (pair rest (true :: cU))
      else pair (pair [] sb) (pair [] []) := by
  dsimp only [check3SATStep]
  have hne : ¬ (pair cl rest).isEmpty = true := by simp [pair_ne_nil]
  simp only [fst_pair, sndWord_pair, unpair_pair, Option.isSome_some,
    List.isEmpty_cons, Bool.not_false, ↓reduceIte, hne]

private theorem check3SATStep_complete (s : ℕ) :
    ∀ (i : ℕ) (cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) (k : ℕ),
      cls.length ≤ i →
      (∀ j : Fin cls.length, cls[j.val].1.1 < s ∧ cls[j.val].2.1.1 < s ∧ cls[j.val].2.2.1 < s) →
      (check3SATStep^[i]) (pair (pair [true] (encodeNat s)) (pair (encodeList encodeClause3 cls) (unary k))) =
        pair (pair [true] (encodeNat s)) (pair [] (unary (k + cls.length))) := by
  intro i
  induction i with
  | zero =>
    intro cls k hlen _
    have hnil : cls = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [encodeList]
  | succ i ih =>
    intro cls k hlen hbounds
    cases cls with
    | nil =>
      rw [Function.iterate_succ_apply, encodeList_nil, check3SATStep_nil]
      simpa using ih [] k (by simp) (fun j => Fin.elim0 j)
    | cons c3 cls =>
      rw [Function.iterate_succ_apply, encodeList_cons, check3SATStep_cons]
      have h0 := hbounds ⟨0, by simp⟩
      simp only [List.getElem_cons_zero] at h0
      have hchk : checkClause3Word (pair (encodeNat s) (encodeClause3 c3)) = [true] :=
        (checkClause3Word_eq_iff s (encodeClause3 c3)).mpr ⟨c3, by simp, h0.1, h0.2.1, h0.2.2⟩
      rw [if_pos (by simp [hchk])]
      have hu : true :: unary k = unary (k + 1) := by simp [unary, List.replicate_succ]
      rw [hu]
      have hsub := ih cls (k + 1) (by simp at hlen; omega) (fun j => hbounds ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      rw [hsub]
      simp [Nat.add_assoc, Nat.add_comm 1 cls.length]

private theorem check3SATStep_inv (sb cur0 : Word) (i : ℕ) :
    (∃ cur cU, (check3SATStep^[i]) (pair (pair [true] sb) (pair cur0 [])) =
        pair (pair [true] sb) (pair cur cU) ∧ cur.length + 2 * cU.length ≤ cur0.length) ∨
      (check3SATStep^[i]) (pair (pair [true] sb) (pair cur0 [])) = pair (pair [] sb) (pair [] []) := by
  induction i with
  | zero => left; exact ⟨cur0, [], rfl, by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨cur, cU, hst, hle⟩ | hfail
    · rw [hst]
      dsimp only [check3SATStep]
      simp only [fst_pair, sndWord_pair, List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      by_cases hemp : cur.isEmpty
      · rw [if_neg (by simp [hemp])]; left; exact ⟨cur, cU, rfl, hle⟩
      · rw [if_pos (by simp [hemp])]
        by_cases hup : (unpair cur).isSome
        · rw [if_pos hup]
          obtain ⟨⟨cl, rest⟩, hu'⟩ := Option.isSome_iff_exists.mp hup
          have hcur' := pair_of_unpair hu'
          have hlen' : 2 * cl.length + 2 + rest.length = cur.length := by rw [hcur', length_pair]
          rw [show sndWord cur = rest by rw [hcur', sndWord_pair]]
          by_cases hchk : !(checkClause3Word (pair sb (fst cur))).isEmpty
          · rw [if_pos hchk]; left; exact ⟨rest, true :: cU, rfl, by simp; omega⟩
          · rw [if_neg hchk]; right; rfl
        · rw [if_neg hup]; right; rfl
    · rw [hfail]; right
      dsimp only [check3SATStep]
      simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem check3SATWord_spec (w : Word) :
    (check3SATWord w = [] ↔ decodeFormula3SAT w = none) ∧
    (∀ s c (F : Formula s c), decodeFormula3SAT w = some ⟨s, c, F⟩ →
      check3SATWord w = pair [true] (pair (unary s) (pair (unary c)
        (encodeList encodeClause3 (List.ofFn fun j : Fin c =>
          ((F.var j 0 |>.val, F.goal j 0),
           (F.var j 1 |>.val, F.goal j 1),
           (F.var j 2 |>.val, F.goal j 2))))))) := by
  have hcomplete : ∀ s c (F : Formula s c), decodeFormula3SAT w = some ⟨s, c, F⟩ →
      check3SATWord w = pair [true] (pair (unary s) (pair (unary c)
        (encodeList encodeClause3 (List.ofFn fun j : Fin c =>
          ((F.var j 0 |>.val, F.goal j 0),
           (F.var j 1 |>.val, F.goal j 1),
           (F.var j 2 |>.val, F.goal j 2)))))) := by
    intro s c F hdec
    have hw := (decodeFormula3SAT_eq_some_iff w ⟨s, c, F⟩).mp hdec
    have hc_le : c ≤ w.length := by
      have hb := encodeFormula3SAT_converse_bounds F
      rw [← hw] at hb; exact hb.2
    let cls := List.ofFn fun j : Fin c =>
      ((F.var j 0 |>.val, F.goal j 0),
       (F.var j 1 |>.val, F.goal j 1),
       (F.var j 2 |>.val, F.goal j 2))
    have hw' : w = pair (unary s) (encodeList encodeClause3 cls) := hw
    rw [hw']
    dsimp only [check3SATWord]
    simp only [unpair_pair, Option.isSome_some, ↓reduceIte, fst_pair, sndWord_pair]
    have hallT : ((unary s == List.replicate (unary s).length true) = true) := by
      simp [unary]
    rw [if_pos hallT, unaryToEncodeNatWord_unary]
    have hbounds : ∀ j : Fin cls.length, cls[j.val].1.1 < s ∧ cls[j.val].2.1.1 < s ∧ cls[j.val].2.2.1 < s := by
      intro j
      have hj : j.val < c := by simpa [cls] using j.isLt
      simp only [cls, List.getElem_ofFn]
      exact ⟨(F.var ⟨j.val, hj⟩ 0).isLt, (F.var ⟨j.val, hj⟩ 1).isLt, (F.var ⟨j.val, hj⟩ 2).isLt⟩
    have hc_le' : cls.length ≤ (pair (unary s) (encodeList encodeClause3 cls)).length := by
      rw [← hw']; simpa [cls] using hc_le
    have hfin := check3SATStep_complete s (pair (unary s) (encodeList encodeClause3 cls)).length cls 0
      hc_le' hbounds
    have hcls_len : cls.length = c := List.length_ofFn
    rw [Nat.zero_add, hcls_len] at hfin
    have hu0 : unary 0 = [] := rfl
    rw [hu0] at hfin
    rw [hfin]
    dsimp only [cls]
    simp only [fst_pair, sndWord_pair, List.isEmpty_cons, List.isEmpty_nil,
      Bool.not_false, Bool.and_true, ↓reduceIte]
  refine ⟨?_, hcomplete⟩
  constructor
  · intro hnil
    cases hdec : decodeFormula3SAT w with
    | none => rfl
    | some X =>
      rcases X with ⟨s, c, F⟩
      have heq := hcomplete s c F hdec
      rw [hnil] at heq
      exact absurd heq.symm (pair_ne_nil _ _)
  · intro hnone
    by_contra hne
    dsimp only [check3SATWord] at hne
    split_ifs at hne with h1 h2 h3
    · obtain ⟨⟨ws, wcls⟩, hu⟩ := Option.isSome_iff_exists.mp h1
      have hw_eq := pair_of_unpair hu
      have hws_eq : fst w = ws := by rw [hw_eq, fst_pair]
      have hwcls_eq : sndWord w = wcls := by rw [hw_eq, sndWord_pair]
      rw [hwcls_eq] at h3
      rw [hws_eq] at h2 h3
      have hws_unary : ws = unary ws.length := by
        have hbeq := eq_of_beq (by simpa using h2 : (ws == List.replicate ws.length true))
        exact hbeq
      rw [hws_unary, unaryToEncodeNatWord_unary] at h3
      set finSt := (check3SATStep^[w.length]) (pair (pair [true] (encodeNat ws.length)) (pair wcls []))
      have hok : !(fst (fst finSt)).isEmpty := (Bool.and_eq_true _ _ ▸ h3).1
      have hcur : (fst (sndWord finSt)).isEmpty := (Bool.and_eq_true _ _ ▸ h3).2
      have hcur_nil : fst (sndWord finSt) = [] := List.isEmpty_iff.mp hcur
      have hinv_fin := check3SATStep_inv (encodeNat ws.length) wcls w.length
      change (∃ cur cU, finSt = pair (pair [true] (encodeNat ws.length)) (pair cur cU) ∧
          cur.length + 2 * cU.length ≤ wcls.length) ∨
          finSt = pair (pair [] (encodeNat ws.length)) (pair [] []) at hinv_fin
      have hfin_shape : finSt = pair (pair [true] (encodeNat ws.length)) (pair [] (sndWord (sndWord finSt))) := by
        rcases hinv_fin with ⟨cur, cU, hst, _⟩ | hfail
        · rw [hst] at hcur_nil ⊢
          simp only [fst_pair, sndWord_pair] at hcur_nil ⊢
          subst hcur_nil; rfl
        · rw [hfail] at hok
          simp only [fst_pair, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true] at hok
      have hfin_eq : (check3SATStep^[w.length]) (pair (pair [true] (encodeNat ws.length)) (pair wcls (unary 0))) =
          pair (pair [true] (encodeNat ws.length)) (pair [] (sndWord (sndWord finSt))) := by
        change finSt = _
        exact hfin_shape
      obtain ⟨cls, hcls_dec, hcls_b, _⟩ := check3SATStep_sound ws.length w.length wcls 0 _ hfin_eq
      have hdec_some : decodeFormula3SAT w ≠ none := by
        rw [hw_eq, hws_unary]
        dsimp only [decodeFormula3SAT]
        simp only [unpair_pair, decodeUnary_unary, hcls_dec]
        rw [dif_pos hcls_b]
        simp
      exact hdec_some hnone
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne

/-- Repeat the 3-bit pattern `[b0, b1, b2]` `u.length` times. -/
def rep3Word (b0 b1 b2 : Bool) (u : Word) : Word :=
  ((fun acc : Word => b0 :: b1 :: b2 :: acc)^[u.length]) []

theorem polyTime_rep3 (b0 b1 b2 : Bool) : _root_.Complexity.PolyTime (rep3Word b0 b1 b2) := by
  let step : Word → Word := fun acc => b0 :: b1 :: b2 :: acc
  have hstep : _root_.Complexity.PolyTime step :=
    _root_.Complexity.polyTime_comp (polyTime_cons b0)
      (_root_.Complexity.polyTime_comp (polyTime_cons b1) (polyTime_cons b2))
  let B : ℕ → ℕ := fun n => 3 * n
  have hB : _root_.Complexity.PolynomialBound B :=
    (_root_.Complexity.PolynomialBound.constant 3).mul _root_.Complexity.PolynomialBound.identity
  have hlen : ∀ (u : Word) (i : ℕ), i ≤ u.length → ((step^[i]) []).length ≤ B u.length := by
    intro u i hi
    have hstep_len : ∀ k, ((step^[k]) []).length = 3 * k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; dsimp only [step]; simp only [List.length_cons]; rw [ih]; omega
    rw [hstep_len i]; dsimp only [B]; omega
  change _root_.Complexity.PolyTime (fun u : Word => (step^[u.length]) [])
  exact polyTime_boundedLoop (polyTime_const []) hstep polyTime_unaryLen hB hlen

theorem rep3Word_unary (b0 b1 b2 : Bool) (m : ℕ) :
    rep3Word b0 b1 b2 (unary m) = (List.ofFn fun _ : Fin m => [b0, b1, b2]).flatten := by
  dsimp only [rep3Word]
  rw [length_unary]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, List.ofFn_succ]
    simp

/-- Target encoder for packed input `p = pair (unary s) (unary c)`. -/
def ssTargetWord (p : Word) : Word :=
  _root_.Complexity.Binary.norm (rep3Word true false false (fst p) ++ rep3Word true true false (sndWord p))

theorem polyTime_ssTarget : _root_.Complexity.PolyTime ssTargetWord := by
  change _root_.Complexity.PolyTime (fun p =>
    _root_.Complexity.Binary.norm (rep3Word true false false (fst p) ++ rep3Word true true false (sndWord p)))
  exact _root_.Complexity.polyTime_comp polyTime_norm
    (polyTime_append
      (_root_.Complexity.polyTime_comp (polyTime_rep3 true false false) polyTime_fst)
      (_root_.Complexity.polyTime_comp (polyTime_rep3 true true false) polyTime_snd))

/-- Build the `2 * c` slack items for `p = pair (unary s) (unary c)` in forward order `j = 0 .. c - 1`. -/
def ssSlackListWord (p : Word) : Word :=
  let initZeros := rep3Word false false false (fst p ++ (sndWord p).tail)
  let step : Word → Word := fun st =>
    let zeros := fst st
    let acc := sndWord st
    let item := zeros ++ [true]
    pair zeros.tail.tail.tail (pair item (pair item acc))
  sndWord ((step^[(sndWord p).length]) (pair initZeros []))

theorem polyTime_ssSlackList : _root_.Complexity.PolyTime ssSlackListWord := by
  let initZeros : Word → Word := fun p => rep3Word false false false (fst p ++ (sndWord p).tail)
  have hinitZeros : _root_.Complexity.PolyTime initZeros :=
    _root_.Complexity.polyTime_comp (polyTime_rep3 false false false)
      (polyTime_append polyTime_fst (_root_.Complexity.polyTime_comp polyTime_tail polyTime_snd))
  let init : Word → Word := fun p => pair (initZeros p) []
  have hinit : _root_.Complexity.PolyTime init := polyTime_pair_fun hinitZeros (polyTime_const [])
  let step : Word → Word := fun st =>
    let zeros := fst st
    let acc := sndWord st
    let item := zeros ++ [true]
    pair zeros.tail.tail.tail (pair item (pair item acc))
  have hitem : _root_.Complexity.PolyTime (fun st => fst st ++ [true]) :=
    polyTime_append polyTime_fst (polyTime_const [true])
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_pair_fun
      (_root_.Complexity.polyTime_comp polyTime_tail
        (_root_.Complexity.polyTime_comp polyTime_tail (_root_.Complexity.polyTime_comp polyTime_tail polyTime_fst)))
      (polyTime_pair_fun hitem (polyTime_pair_fun hitem polyTime_snd))
  have hcount : _root_.Complexity.PolyTime (fun p => List.replicate (sndWord p).length true) :=
    _root_.Complexity.polyTime_comp polyTime_unaryLen polyTime_snd
  obtain ⟨cz, kz, hlz⟩ := _root_.Complexity.polyTime_output_length hinitZeros
  let B : ℕ → ℕ := fun n =>
    2 * _root_.Complexity.powerBound cz kz n +
    n * (4 * _root_.Complexity.powerBound cz kz n + 14) + 10
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power cz kz)).add
      (_root_.Complexity.PolynomialBound.identity.mul
        (((_root_.Complexity.PolynomialBound.constant 4).mul (_root_.Complexity.PolynomialBound.power cz kz)).add
          (_root_.Complexity.PolynomialBound.constant 14)))).add
      (_root_.Complexity.PolynomialBound.constant 10)
  have hinv : ∀ (z0 : Word) (i : ℕ),
      ∃ z acc, (step^[i]) (pair z0 []) = pair z acc ∧
        z.length ≤ z0.length ∧ acc.length ≤ i * (4 * z0.length + 14) := by
    intro z0 i
    induction i with
    | zero => exact ⟨z0, [], rfl, le_rfl, by simp⟩
    | succ i ih =>
      obtain ⟨z, acc, hst, hz, hacc⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      dsimp only [step]
      simp only [fst_pair, sndWord_pair]
      refine ⟨z.tail.tail.tail, _, rfl, ?_, ?_⟩
      · have htail_le : ∀ l : Word, l.tail.length ≤ l.length := fun l => by cases l <;> simp
        exact (htail_le _).trans ((htail_le _).trans ((htail_le _).trans hz))
      · simp only [length_pair, List.length_append, List.length_cons, List.length_nil]
        have hstep_b : 4 * z.length + 10 ≤ 4 * z0.length + 14 := by omega
        have hmul : (i + 1) * (4 * z0.length + 14) = i * (4 * z0.length + 14) + (4 * z0.length + 14) := by ring
        omega
  have hlen : ∀ p i, i ≤ (sndWord p).length → ((step^[i]) (init p)).length ≤ B p.length := by
    intro p i hi
    dsimp only [init]
    obtain ⟨z, acc, hst, hz, hacc⟩ := hinv (initZeros p) i
    rw [hst]
    have hz_le := hlz p
    have hsnd_le : (sndWord p).length ≤ p.length := by
      dsimp only [sndWord]
      cases hu : unpair p with
      | none => simp
      | some q =>
        have hp := pair_of_unpair hu
        have hl := congrArg List.length hp
        simp only [length_pair] at hl
        simp only [Option.elim_some]
        omega
    have hmul : i * (4 * (initZeros p).length + 14) ≤
        p.length * (4 * _root_.Complexity.powerBound cz kz p.length + 14) :=
      Nat.mul_le_mul (hi.trans hsnd_le) (by omega)
    simp only [length_pair, B]
    omega
  change _root_.Complexity.PolyTime (fun p => sndWord ((step^[(sndWord p).length]) (init p)))
  exact _root_.Complexity.polyTime_comp polyTime_snd (polyTime_boundedLoop hinit hstep hcount hB hlen)

private theorem list_ofFn_snoc {α : Type*} (m : ℕ) (f : Fin (m + 1) → List α) :
    (List.ofFn f).flatten =
      (List.ofFn fun k : Fin m => f k.castSucc).flatten ++ f ⟨m, Nat.lt_succ_self m⟩ := by
  induction m with
  | zero => simp [List.ofFn_succ]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, ih (fun k => f k.succ), List.ofFn_succ, List.flatten_cons,
      List.append_assoc]
    rfl

private theorem base8Bits_add (s c : ℕ) (d : Fin (s + c) → ℕ) :
    base8Bits (s + c) d =
      base8Bits s (fun i => d ⟨i.val, by omega⟩) ++
        base8Bits c (fun j => d ⟨s + j.val, by omega⟩) := by
  induction s with
  | zero =>
    simp only [base8Bits, Nat.zero_add, List.ofFn_zero, List.flatten_nil, List.nil_append]
    congr 1
  | succ s ih =>
    have hsucc : s + 1 + c = (s + c) + 1 := by omega
    have h1 : base8Bits (s + 1 + c) d =
        natToBits 3 (d ⟨0, by omega⟩) ++ base8Bits (s + c) (fun k => d ⟨k.val + 1, by omega⟩) := by
      dsimp only [base8Bits]
      have hcast : ∀ n m (hn : n = m) (g : Fin m → ℕ),
          (List.ofFn fun k : Fin n => natToBits 3 (g ⟨k.val, hn ▸ k.isLt⟩)).flatten =
            (List.ofFn fun k : Fin m => natToBits 3 (g k)).flatten := by
        intro n m hn g; subst hn; rfl
      rw [hcast (s + 1 + c) (s + c + 1) hsucc (fun k => d ⟨k.val, by omega⟩), List.ofFn_succ, List.flatten_cons]
      congr 1
    have h2 : base8Bits (s + 1) (fun i : Fin (s + 1) => d ⟨i.val, by omega⟩) =
        natToBits 3 (d ⟨0, by omega⟩) ++ base8Bits s (fun i : Fin s => d ⟨i.val + 1, by omega⟩) := by
      dsimp only [base8Bits]
      rw [List.ofFn_succ, List.flatten_cons]
      rfl
    rw [h1, h2, ih (fun k => d ⟨k.val + 1, by omega⟩), List.append_assoc]
    congr 2
    dsimp only [base8Bits]
    congr 1; apply List.ext_getElem
    · simp
    · intro j hj _; simp [Nat.add_assoc, Nat.add_comm 1 j]

private theorem encodeNat_pow8 (m : ℕ) :
    encodeNat (8 ^ m) = List.replicate (3 * m) false ++ [true] := by
  have hbits : bitsToNat (List.replicate (3 * m) false ++ [true]) = 8 ^ m := by
    rw [bitsToNat_append, List.length_replicate]
    have hrep0 : ∀ n, bitsToNat (List.replicate n false) = 0 := by
      intro n; induction n with | zero => simp [bitsToNat] | succ n ih => simp [List.replicate_succ, bitsToNat, ih]
    rw [hrep0, zero_add]
    have h1 : bitsToNat [true] = 1 := by simp [bitsToNat]
    rw [h1, mul_one, pow_mul]
    norm_num
  have hlast : (List.replicate (3 * m) false ++ [true]).getLast? = some true := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rw [← hbits]
  exact (encodeNat_eq_of_getLast_true _ hlast).symm

private theorem ssSlackListWord_eq {s c : ℕ} (hc : 0 < c) :
    ssSlackListWord (pair (unary s) (unary c)) =
      encodeList encodeNat (List.ofFn fun m : Fin (2 * c) => 8 ^ (s + m.val / 2)) := by
  let step : Word → Word := fun st =>
    let zeros := fst st
    let acc := sndWord st
    let item := zeros ++ [true]
    pair zeros.tail.tail.tail (pair item (pair item acc))
  have hstep_run : ∀ (k d : ℕ) (ys : List ℕ),
      (step^[k]) (pair (List.replicate (3 * (d + k - 1)) false) (encodeList encodeNat ys)) =
        pair (List.replicate (3 * (d - 1)) false)
          (encodeList encodeNat ((List.ofFn fun m : Fin (2 * k) => 8 ^ (d + m.val / 2)) ++ ys)) := by
    intro k
    induction k with
    | zero =>
      intro d ys
      simp [encodeList]
    | succ k ih =>
      intro d ys
      rw [Function.iterate_succ_apply']
      have hsub_len : 3 * (d + (k + 1) - 1) = 3 * ((d + 1) + k - 1) := by omega
      rw [hsub_len, ih (d + 1) ys]
      dsimp only [step]
      rw [fst_pair, sndWord_pair]
      have hd1 : (d + 1) - 1 = d := by omega
      rw [hd1]
      have htail3 : (List.replicate (3 * d) false).tail.tail.tail =
          List.replicate (3 * (d - 1)) false := by
        by_cases hd0 : d = 0
        · simp [hd0]
        · have h3 : 3 * d = 3 * (d - 1) + 3 := by omega
          rw [h3]
          simp [List.replicate_succ]
      have hitem : List.replicate (3 * d) false ++ [true] = encodeNat (8 ^ d) :=
        (encodeNat_pow8 d).symm
      rw [htail3, hitem, ← encodeList_cons, ← encodeList_cons]
      have hlist : 8 ^ d :: 8 ^ d ::
            ((List.ofFn fun m : Fin (2 * k) => 8 ^ (d + 1 + m.val / 2)) ++ ys) =
          (List.ofFn fun m : Fin (2 * (k + 1)) => 8 ^ (d + m.val / 2)) ++ ys := by
        have hofn : (List.ofFn fun m : Fin (2 * (k + 1)) => 8 ^ (d + m.val / 2)) =
            8 ^ d :: 8 ^ d :: (List.ofFn fun m : Fin (2 * k) => 8 ^ (d + 1 + m.val / 2)) := by
          have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [show (List.ofFn fun m : Fin (2 * (k + 1)) => 8 ^ (d + m.val / 2)) =
              List.ofFn (fun m : Fin ((2 * k + 1) + 1) => 8 ^ (d + m.val / 2)) by
            apply List.ext_getElem <;> simp [h2k]]
          rw [List.ofFn_succ, List.ofFn_succ]
          simp only [Fin.val_zero, Nat.zero_div, Nat.add_zero, Fin.val_succ,
            show (1 : ℕ) / 2 = 0 by decide]
          congr 2
          apply List.ext_getElem
          · simp
          · intro m hm _; simp; omega
        rw [hofn]
        rfl
      rw [hlist]
  dsimp only [ssSlackListWord]
  rw [fst_pair, sndWord_pair, length_unary]
  have hrep : rep3Word false false false (unary s ++ (unary c).tail) =
      List.replicate (3 * (s + c - 1)) false := by
    have hct : (unary c).tail = unary (c - 1) := by
      cases hc' : c with | zero => omega | succ c' => simp [unary, List.replicate_succ]
    have hcat : unary s ++ unary (c - 1) = unary (s + (c - 1)) := by
      dsimp only [unary]
      rw [← List.replicate_add]
    rw [hct, hcat, rep3Word_unary]
    have hflat : ∀ n, (List.ofFn fun _ : Fin n => [false, false, false]).flatten =
        List.replicate (3 * n) false := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.ofFn_succ, List.flatten_cons, ihn]
        rw [show 3 * (n + 1) = 3 * n + 3 by omega, List.replicate_succ, List.replicate_succ, List.replicate_succ]
        rfl
    rw [hflat, show 3 * (s + (c - 1)) = 3 * (s + c - 1) by omega]
  rw [hrep]
  have hrun := hstep_run c s []
  simp only [encodeList_nil, List.append_nil] at hrun
  rw [hrun, sndWord_pair]

private theorem ssTargetWord_eq {s c : ℕ} (hc : 0 < c) :
    ssTargetWord (pair (unary s) (unary c)) = encodeNat (ssTarget s c) := by
  dsimp only [ssTargetWord]
  rw [fst_pair, sndWord_pair, rep3Word_unary, rep3Word_unary]
  have h1 : (List.ofFn fun _ : Fin s => [true, false, false]).flatten =
      base8Bits s (fun i => ssTargetDigit s c ⟨i.val, by omega⟩) := by
    dsimp only [base8Bits]
    congr 1; apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < s := by simpa using hi
      simp [ssTargetDigit, hi']
      decide
  have h2 : (List.ofFn fun _ : Fin c => [true, true, false]).flatten =
      base8Bits c (fun j => ssTargetDigit s c ⟨s + j.val, by omega⟩) := by
    dsimp only [base8Bits]
    congr 1; apply List.ext_getElem
    · simp
    · intro j hj _
      have hj' : j < c := by simpa using hj
      simp [ssTargetDigit]
      decide
  rw [h1, h2, ← base8Bits_add s c (ssTargetDigit s c)]
  have hbits : bitsToNat (base8Bits (s + c) (ssTargetDigit s c)) = ssTarget s c :=
    bitsToNat_base8Bits (s + c) (ssTargetDigit s c) (fun k => by dsimp only [ssTargetDigit]; split_ifs <;> omega)
  have hpos : 0 < bitsToNat (base8Bits (s + c) (ssTargetDigit s c)) := by
    rw [hbits, ssTarget]
    dsimp only [evalBase8]
    have hge : ssTargetDigit s c ⟨s, by omega⟩ * 8 ^ s ≤
        ∑ k : Fin (s + c), ssTargetDigit s c k * 8 ^ k.val :=
      Finset.single_le_sum (f := fun k : Fin (s + c) => ssTargetDigit s c k * 8 ^ k.val)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ (⟨s, by omega⟩ : Fin (s + c)))
    have hd : ssTargetDigit s c ⟨s, by omega⟩ = 3 := by simp [ssTargetDigit]
    rw [hd] at hge
    have hp : 1 ≤ 8 ^ s := Nat.one_le_pow _ _ (by decide)
    omega
  rw [norm_eq_encodeNat_of_pos hpos, hbits]

/-- Build the `3 * s`-bit variable prefix for packed `z = pair (pair ws (pair cU wcls)) (pair iU valBit)`. -/
def ssVarPrefWord (z : Word) : Word :=
  let iu := fst (sndWord z)
  let ws := fst (fst z)
  let step : Word → Word := fun st =>
    let iu_s := fst st
    let idx := fst (sndWord st)
    let pref := sndWord (sndWord st)
    let idx' := idx.tail
    if idx' == iu_s then pair iu_s (pair idx' (true :: false :: false :: pref))
    else pair iu_s (pair idx' (false :: false :: false :: pref))
  sndWord (sndWord ((step^[ws.length]) (pair iu (pair ws []))))

theorem polyTime_ssVarPref : _root_.Complexity.PolyTime ssVarPrefWord := by
  let init : Word → Word := fun z => pair (fst (sndWord z)) (pair (fst (fst z)) [])
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun (_root_.Complexity.polyTime_comp polyTime_fst polyTime_snd)
      (polyTime_pair_fun (_root_.Complexity.polyTime_comp polyTime_fst polyTime_fst) (polyTime_const []))
  let step : Word → Word := fun st =>
    let iu_s := fst st
    let idx := fst (sndWord st)
    let pref := sndWord (sndWord st)
    let idx' := idx.tail
    if idx' == iu_s then pair iu_s (pair idx' (true :: false :: false :: pref))
    else pair iu_s (pair idx' (false :: false :: false :: pref))
  have h_iu : _root_.Complexity.PolyTime (fst : Word → Word) := polyTime_fst
  have h_idx' : _root_.Complexity.PolyTime (fun st => (fst (sndWord st)).tail) :=
    _root_.Complexity.polyTime_comp polyTime_tail (_root_.Complexity.polyTime_comp polyTime_fst polyTime_snd)
  have h_pref : _root_.Complexity.PolyTime (fun st => sndWord (sndWord st)) :=
    _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have h_prefT := _root_.Complexity.polyTime_comp (polyTime_cons true)
    (_root_.Complexity.polyTime_comp (polyTime_cons false) (_root_.Complexity.polyTime_comp (polyTime_cons false) h_pref))
  have h_prefF := _root_.Complexity.polyTime_comp (polyTime_cons false)
    (_root_.Complexity.polyTime_comp (polyTime_cons false) (_root_.Complexity.polyTime_comp (polyTime_cons false) h_pref))
  have hstep : _root_.Complexity.PolyTime step := by
    refine _root_.Complexity.polyTime_congr (fun st => ?_)
      (polyTime_ite (polyTime_wordEq h_idx' h_iu)
        (polyTime_pair_fun h_iu (polyTime_pair_fun h_idx' h_prefT))
        (polyTime_pair_fun h_iu (polyTime_pair_fun h_idx' h_prefF)))
    dsimp only [step, h_iu, h_idx', h_prefT, h_prefF, h_pref]
    cases ((fst (sndWord st)).tail == fst st) <;> simp
  have hcount : _root_.Complexity.PolyTime (fun z => List.replicate (fst (fst z)).length true) :=
    _root_.Complexity.polyTime_comp polyTime_unaryLen (_root_.Complexity.polyTime_comp polyTime_fst polyTime_fst)
  let B : ℕ → ℕ := fun n => 7 * n + 20
  have hB : _root_.Complexity.PolynomialBound B :=
    ((_root_.Complexity.PolynomialBound.constant 7).mul _root_.Complexity.PolynomialBound.identity).add
      (_root_.Complexity.PolynomialBound.constant 20)
  have hinv : ∀ (iu idx0 : Word) (t : ℕ),
      ∃ idx pref, (step^[t]) (pair iu (pair idx0 [])) = pair iu (pair idx pref) ∧
        idx.length ≤ idx0.length ∧ pref.length = 3 * t := by
    intro iu idx0 t
    induction t with
    | zero => exact ⟨idx0, [], rfl, le_rfl, by simp⟩
    | succ t ih =>
      obtain ⟨idx, pref, hst, hidx, hpref⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have htail_le : idx.tail.length ≤ idx.length := by cases idx <;> simp
      split_ifs
      · exact ⟨idx.tail, true :: false :: false :: pref, rfl, htail_le.trans hidx, by simp [hpref]; omega⟩
      · exact ⟨idx.tail, false :: false :: false :: pref, rfl, htail_le.trans hidx, by simp [hpref]; omega⟩
  have hlen : ∀ z t, t ≤ (fst (fst z)).length → ((step^[t]) (init z)).length ≤ B z.length := by
    intro z t ht
    dsimp only [init]
    obtain ⟨idx, pref, hst, hidx, hpref⟩ := hinv (fst (sndWord z)) (fst (fst z)) t
    rw [hst]
    have hfst_le : ∀ w : Word, (fst w).length ≤ w.length := fun w => by
      dsimp only [fst]; cases hu : unpair w with
      | none => simp
      | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
    have hsnd_le : ∀ w : Word, (sndWord w).length ≤ w.length := fun w => by
      dsimp only [sndWord]; cases hu : unpair w with
      | none => simp
      | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
    have h1 : (fst (sndWord z)).length ≤ z.length := (hfst_le _).trans (hsnd_le _)
    have h2 : (fst (fst z)).length ≤ z.length := (hfst_le _).trans (hfst_le _)
    simp only [length_pair, B]
    omega
  change _root_.Complexity.PolyTime (fun z => sndWord (sndWord ((step^[(fst (fst z)).length]) (init z))))
  exact _root_.Complexity.polyTime_comp polyTime_snd
    (_root_.Complexity.polyTime_comp polyTime_snd (polyTime_boundedLoop hinit hstep hcount hB hlen))

private theorem ssVarPrefWord_eq (s i : ℕ) (r1 r2 valBit : Word) :
    ssVarPrefWord (pair (pair (unary s) (pair r1 r2)) (pair (unary i) valBit)) =
      (List.ofFn fun k : Fin s => if k.val = i then [true, false, false] else [false, false, false]).flatten := by
  let step : Word → Word := fun st =>
    let iu_s := fst st
    let idx := fst (sndWord st)
    let pref := sndWord (sndWord st)
    let idx' := idx.tail
    if idx' == iu_s then pair iu_s (pair idx' (true :: false :: false :: pref))
    else pair iu_s (pair idx' (false :: false :: false :: pref))
  have hrun : ∀ (m : ℕ) (pref : Word),
      (step^[m]) (pair (unary i) (pair (unary m) pref)) =
        pair (unary i) (pair [] ((List.ofFn fun k : Fin m =>
          if k.val = i then [true, false, false] else [false, false, false]).flatten ++ pref)) := by
    intro m
    induction m with
    | zero =>
      intro pref
      simp [unary]
    | succ m ih =>
      intro pref
      rw [Function.iterate_succ_apply]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have htail : (unary (m + 1)).tail = unary m := by simp [unary, List.replicate_succ]
      rw [htail]
      have hsnoc := list_ofFn_snoc m (fun k : Fin (m + 1) =>
        if k.val = i then [true, false, false] else [false, false, false])
      by_cases hm : m = i
      · have hbeq : (unary m == unary i) = true := by simp [hm]
        rw [if_pos hbeq, ih]
        congr 2
        rw [hsnoc, List.append_assoc]
        simp [hm]
      · have hbeq : (unary m == unary i) = false := by
          by_cases h : (unary m == unary i) = true
          · exact absurd (unary_injective (eq_of_beq h)) hm
          · simp [h]
        rw [if_neg (by simp [hbeq]), ih]
        congr 2
        rw [hsnoc, List.append_assoc]
        simp [hm]
  dsimp only [ssVarPrefWord]
  simp only [fst_pair, sndWord_pair, length_unary]
  have h0 := hrun s []
  change (step^[s]) (pair (unary i) (pair (unary s) [])) = _ at h0
  rw [h0, sndWord_pair, sndWord_pair, List.append_nil]

/-- Build the `3 * c`-bit clause suffix for packed `z = pair (pair ws (pair cU wcls)) (pair iU valBit)`. -/
def ssVarSufWord (z : Word) : Word :=
  let valBit := sndWord (sndWord z)
  let iU := fst (sndWord z)
  let lt := (if !valBit.isEmpty then true else false) :: unaryToEncodeNatWord iU
  let cU := fst (sndWord (fst z))
  let wcls := sndWord (sndWord (fst z))
  let step : Word → Word := fun st =>
    let lt_s := fst st
    let cur := fst (sndWord st)
    let suf := sndWord (sndWord st)
    if !cur.isEmpty then
      let cl := fst cur
      let rest := sndWord cur
      let l0 := fst cl
      let r1 := sndWord cl
      let l1 := fst r1
      let l2 := sndWord r1
      if l0 == lt_s || l1 == lt_s || l2 == lt_s then
        pair lt_s (pair rest (suf ++ [true, false, false]))
      else
        pair lt_s (pair rest (suf ++ [false, false, false]))
    else st
  sndWord (sndWord ((step^[cU.length]) (pair lt (pair wcls []))))

theorem polyTime_ssVarSuf : _root_.Complexity.PolyTime ssVarSufWord := by
  let valBit : Word → Word := fun z => sndWord (sndWord z)
  let iU : Word → Word := fun z => fst (sndWord z)
  let lt : Word → Word := fun z => (if !(valBit z).isEmpty then true else false) :: unaryToEncodeNatWord (iU z)
  have hvalBit : _root_.Complexity.PolyTime valBit := _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have hiU : _root_.Complexity.PolyTime iU := _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have hiBin : _root_.Complexity.PolyTime (fun z => unaryToEncodeNatWord (iU z)) :=
    _root_.Complexity.polyTime_comp polyTime_unaryToEncodeNat hiU
  have hlt : _root_.Complexity.PolyTime lt := by
    refine _root_.Complexity.polyTime_congr (fun z => ?_)
      (polyTime_ite hvalBit (_root_.Complexity.polyTime_comp (polyTime_cons true) hiBin)
        (_root_.Complexity.polyTime_comp (polyTime_cons false) hiBin))
    dsimp only [lt, valBit, iU]
    cases (sndWord (sndWord z)).isEmpty <;> simp
  let wcls : Word → Word := fun z => sndWord (sndWord (fst z))
  have hwcls : _root_.Complexity.PolyTime wcls :=
    _root_.Complexity.polyTime_comp polyTime_snd (_root_.Complexity.polyTime_comp polyTime_snd polyTime_fst)
  let init : Word → Word := fun z => pair (lt z) (pair (wcls z) [])
  have hinit : _root_.Complexity.PolyTime init := polyTime_pair_fun hlt (polyTime_pair_fun hwcls (polyTime_const []))
  let step : Word → Word := fun st =>
    let lt_s := fst st
    let cur := fst (sndWord st)
    let suf := sndWord (sndWord st)
    if !cur.isEmpty then
      let cl := fst cur
      let rest := sndWord cur
      let l0 := fst cl
      let r1 := sndWord cl
      let l1 := fst r1
      let l2 := sndWord r1
      if l0 == lt_s || l1 == lt_s || l2 == lt_s then
        pair lt_s (pair rest (suf ++ [true, false, false]))
      else
        pair lt_s (pair rest (suf ++ [false, false, false]))
    else st
  have h_lt_s : _root_.Complexity.PolyTime (fst : Word → Word) := polyTime_fst
  have h_cur : _root_.Complexity.PolyTime (fun st => fst (sndWord st)) :=
    _root_.Complexity.polyTime_comp polyTime_fst polyTime_snd
  have h_suf : _root_.Complexity.PolyTime (fun st => sndWord (sndWord st)) :=
    _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have h_cl : _root_.Complexity.PolyTime (fun st => fst (fst (sndWord st))) :=
    _root_.Complexity.polyTime_comp polyTime_fst h_cur
  have h_rest : _root_.Complexity.PolyTime (fun st => sndWord (fst (sndWord st))) :=
    _root_.Complexity.polyTime_comp polyTime_snd h_cur
  have h_l0 : _root_.Complexity.PolyTime (fun st => fst (fst (fst (sndWord st)))) :=
    _root_.Complexity.polyTime_comp polyTime_fst h_cl
  have h_r1 : _root_.Complexity.PolyTime (fun st => sndWord (fst (fst (sndWord st)))) :=
    _root_.Complexity.polyTime_comp polyTime_snd h_cl
  have h_l1 : _root_.Complexity.PolyTime (fun st => fst (sndWord (fst (fst (sndWord st))))) :=
    _root_.Complexity.polyTime_comp polyTime_fst h_r1
  have h_l2 : _root_.Complexity.PolyTime (fun st => sndWord (sndWord (fst (fst (sndWord st))))) :=
    _root_.Complexity.polyTime_comp polyTime_snd h_r1
  have hc_match := polyTime_or (polyTime_or (polyTime_wordEq h_l0 h_lt_s) (polyTime_wordEq h_l1 h_lt_s))
    (polyTime_wordEq h_l2 h_lt_s)
  have hstep : _root_.Complexity.PolyTime step := by
    refine _root_.Complexity.polyTime_congr (fun st => ?_)
      (polyTime_ite h_cur
        (polyTime_ite hc_match
          (polyTime_pair_fun h_lt_s (polyTime_pair_fun h_rest (polyTime_append h_suf (polyTime_const [true, false, false]))))
          (polyTime_pair_fun h_lt_s (polyTime_pair_fun h_rest (polyTime_append h_suf (polyTime_const [false, false, false])))))
        polyTime_id_fun)
    dsimp only [step, h_lt_s, h_cur, h_suf, h_cl, h_rest, h_l0, h_r1, h_l1, h_l2]
    cases hce : (fst (sndWord st)).isEmpty <;>
      cases h0 : (fst (fst (fst (sndWord st))) == fst st) <;>
      cases h1 : (fst (sndWord (fst (fst (sndWord st)))) == fst st) <;>
      cases h2 : (sndWord (sndWord (fst (fst (sndWord st)))) == fst st) <;>
      simp only [hce, h0, h1, h2, List.isEmpty_nil, List.isEmpty_cons,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.or_true, Bool.or_false, ↓reduceIte]
  have hcount : _root_.Complexity.PolyTime (fun z => List.replicate (fst (sndWord (fst z))).length true) :=
    _root_.Complexity.polyTime_comp polyTime_unaryLen
      (_root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd polyTime_fst))
  obtain ⟨clt, klt, hlt_len⟩ := _root_.Complexity.polyTime_output_length hlt
  let B : ℕ → ℕ := fun n => 2 * _root_.Complexity.powerBound clt klt n + 5 * n + 10
  have hB : _root_.Complexity.PolynomialBound B :=
    (((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power clt klt)).add
      ((_root_.Complexity.PolynomialBound.constant 5).mul _root_.Complexity.PolynomialBound.identity)).add
      (_root_.Complexity.PolynomialBound.constant 10)
  have hinv : ∀ (lt0 cur0 : Word) (t : ℕ),
      ∃ cur suf, (step^[t]) (pair lt0 (pair cur0 [])) = pair lt0 (pair cur suf) ∧
        cur.length ≤ cur0.length ∧ suf.length ≤ 3 * t := by
    intro lt0 cur0 t
    induction t with
    | zero => exact ⟨cur0, [], rfl, le_rfl, by simp⟩
    | succ t ih =>
      obtain ⟨cur, suf, hst, hcur, hsuf⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      by_cases hemp : cur.isEmpty
      · rw [if_neg (by simp [hemp])]
        exact ⟨cur, suf, rfl, hcur, by omega⟩
      · rw [if_pos (by simp [hemp])]
        have hsnd_le : (sndWord cur).length ≤ cur.length := by
          dsimp only [sndWord]; cases hu : unpair cur with
          | none => simp
          | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
        split_ifs
        · exact ⟨sndWord cur, suf ++ [true, false, false], rfl, hsnd_le.trans hcur, by simp; omega⟩
        · exact ⟨sndWord cur, suf ++ [false, false, false], rfl, hsnd_le.trans hcur, by simp; omega⟩
  have hlen : ∀ z t, t ≤ (fst (sndWord (fst z))).length → ((step^[t]) (init z)).length ≤ B z.length := by
    intro z t ht
    dsimp only [init]
    obtain ⟨cur, suf, hst, hcur, hsuf⟩ := hinv (lt z) (wcls z) t
    rw [hst]
    have hfst_le : ∀ w : Word, (fst w).length ≤ w.length := fun w => by
      dsimp only [fst]; cases hu : unpair w with
      | none => simp
      | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
    have hsnd_le : ∀ w : Word, (sndWord w).length ≤ w.length := fun w => by
      dsimp only [sndWord]; cases hu : unpair w with
      | none => simp
      | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
    have hlt_b := hlt_len z
    have hcU_b : (fst (sndWord (fst z))).length ≤ z.length := (hfst_le _).trans ((hsnd_le _).trans (hfst_le _))
    have hwcls_b : (wcls z).length ≤ z.length := (hsnd_le _).trans ((hsnd_le _).trans (hfst_le _))
    simp only [length_pair, B]
    omega
  change _root_.Complexity.PolyTime (fun z => sndWord (sndWord ((step^[(fst (sndWord (fst z))).length]) (init z))))
  exact _root_.Complexity.polyTime_comp polyTime_snd
    (_root_.Complexity.polyTime_comp polyTime_snd (polyTime_boundedLoop hinit hstep hcount hB hlen))

private theorem ssVarSufWord_eq (ws : Word) (cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    (i : ℕ) (val : Bool) :
    ssVarSufWord (pair (pair ws (pair (unary cls.length) (encodeList encodeClause3 cls)))
        (pair (unary i) (if val then [true] else []))) =
      (List.ofFn fun j : Fin cls.length =>
        if cls[j.val].1 = (i, val) ∨ cls[j.val].2.1 = (i, val) ∨ cls[j.val].2.2 = (i, val)
        then [true, false, false] else [false, false, false]).flatten := by
  let step : Word → Word := fun st =>
    let lt_s := fst st
    let cur := fst (sndWord st)
    let suf := sndWord (sndWord st)
    if !cur.isEmpty then
      let cl := fst cur
      let rest := sndWord cur
      let l0 := fst cl
      let r1 := sndWord cl
      let l1 := fst r1
      let l2 := sndWord r1
      if l0 == lt_s || l1 == lt_s || l2 == lt_s then
        pair lt_s (pair rest (suf ++ [true, false, false]))
      else
        pair lt_s (pair rest (suf ++ [false, false, false]))
    else st
  have hlit_inj : ∀ a b : ℕ × Bool, (encodeLiteral a == encodeLiteral b) = true ↔ a = b := by
    intro a b
    rw [beq_iff_eq]
    constructor
    · intro h
      have hd := congrArg decodeLiteral h
      simpa using hd
    · rintro rfl; rfl
  have hrun : ∀ (cls : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) (suf : Word),
      (step^[cls.length]) (pair (encodeLiteral (i, val)) (pair (encodeList encodeClause3 cls) suf)) =
        pair (encodeLiteral (i, val)) (pair [] (suf ++ (List.ofFn fun j : Fin cls.length =>
          if cls[j.val].1 = (i, val) ∨ cls[j.val].2.1 = (i, val) ∨ cls[j.val].2.2 = (i, val)
          then [true, false, false] else [false, false, false]).flatten)) := by
    intro cls
    induction cls with
    | nil =>
      intro suf
      simp [encodeList]
    | cons c3 cls ih =>
      intro suf
      have hiter : (step^[List.length (c3 :: cls)]) (pair (encodeLiteral (i, val)) (pair (encodeList encodeClause3 (c3 :: cls)) suf)) =
          (step^[cls.length]) (step (pair (encodeLiteral (i, val)) (pair (encodeList encodeClause3 (c3 :: cls)) suf))) :=
        Function.iterate_succ_apply step cls.length _
      rw [hiter]
      dsimp only [step]
      rw [encodeList_cons, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have hne : (!List.isEmpty (pair (encodeClause3 c3) (encodeList encodeClause3 cls))) = true := by
        simp [pair_ne_nil]
      rw [if_pos hne, fst_pair, sndWord_pair]
      have hcl0 : fst (encodeClause3 c3) = encodeLiteral c3.1 := by simp [encodeClause3]
      have hcl1 : fst (sndWord (encodeClause3 c3)) = encodeLiteral c3.2.1 := by simp [encodeClause3]
      have hcl2 : sndWord (sndWord (encodeClause3 c3)) = encodeLiteral c3.2.2 := by simp [encodeClause3]
      simp only [hcl0, hcl1, hcl2]
      have hcond_eq : (encodeLiteral c3.1 == encodeLiteral (i, val) ||
          encodeLiteral c3.2.1 == encodeLiteral (i, val) ||
          encodeLiteral c3.2.2 == encodeLiteral (i, val)) = true ↔
          (c3.1 = (i, val) ∨ c3.2.1 = (i, val) ∨ c3.2.2 = (i, val)) := by
        simp only [Bool.or_eq_true, hlit_inj, or_assoc]
      by_cases hcond : c3.1 = (i, val) ∨ c3.2.1 = (i, val) ∨ c3.2.2 = (i, val)
      · rw [if_pos (hcond_eq.mpr hcond), ih]
        congr 2
        rw [List.ofFn_succ, List.flatten_cons]
        simp [hcond, List.append_assoc]
      · have hneg : ¬ (encodeLiteral c3.1 == encodeLiteral (i, val) ||
            encodeLiteral c3.2.1 == encodeLiteral (i, val) ||
            encodeLiteral c3.2.2 == encodeLiteral (i, val)) = true := mt hcond_eq.mp hcond
        rw [if_neg hneg, ih]
        congr 2
        rw [List.ofFn_succ, List.flatten_cons]
        simp [hcond, List.append_assoc]
  dsimp only [ssVarSufWord]
  simp only [fst_pair, sndWord_pair, length_unary, unaryToEncodeNatWord_unary]
  have hlt_eq : (if !(if val then [true] else []).isEmpty then true else false) :: encodeNat i = encodeLiteral (i, val) := by
    cases val <;> simp [encodeLiteral]
  rw [hlt_eq]
  have h0 := hrun cls []
  change (step^[cls.length]) (pair (encodeLiteral (i, val)) (pair (encodeList encodeClause3 cls) [])) = _ at h0
  rw [h0, sndWord_pair, sndWord_pair, List.nil_append]

/-- Compute `encodeNat (ssItem F r)` for packed input `z = pair (pair ws (pair cU wcls)) (pair iU valBit)`. -/
def ssVarItemWord (z : Word) : Word :=
  _root_.Complexity.Binary.norm (ssVarPrefWord z ++ ssVarSufWord z)

theorem polyTime_ssVarItem : _root_.Complexity.PolyTime ssVarItemWord := by
  change _root_.Complexity.PolyTime (fun z => _root_.Complexity.Binary.norm (ssVarPrefWord z ++ ssVarSufWord z))
  exact _root_.Complexity.polyTime_comp polyTime_norm (polyTime_append polyTime_ssVarPref polyTime_ssVarSuf)

private theorem ssVarItemWord_eq {s c : ℕ} (F : Formula s c) (i : Fin s) (val : Bool) :
    let cls := List.ofFn fun j : Fin c =>
      ((F.var j 0 |>.val, F.goal j 0),
       (F.var j 1 |>.val, F.goal j 1),
       (F.var j 2 |>.val, F.goal j 2))
    ssVarItemWord (pair (pair (unary s) (pair (unary c) (encodeList encodeClause3 cls)))
        (pair (unary i.val) (if val then [true] else []))) =
      encodeNat (ssItem F ⟨2 * i.val + (if val then 0 else 1), by
        have := i.isLt; cases val <;> simp <;> omega⟩) := by
  intro cls
  let r : Fin (2 * s + 2 * c) := ⟨2 * i.val + (if val then 0 else 1), by
    have := i.isLt; cases val <;> (simp; try omega)⟩
  have hpref : ssVarPrefWord (pair (pair (unary s) (pair (unary c) (encodeList encodeClause3 cls)))
        (pair (unary i.val) (if val then [true] else []))) =
      base8Bits s (fun k => ssDigit F r ⟨k.val, by omega⟩) := by
    rw [ssVarPrefWord_eq]
    dsimp only [base8Bits]
    congr 1; apply List.ext_getElem
    · simp
    · intro k hk _
      have hk' : k < s := by simpa using hk
      simp only [List.getElem_ofFn, ssDigit, Fin.val_mk, hk', ↓reduceDIte]
      have hrs : r.val < 2 * s := by dsimp only [r]; have := i.isLt; cases val <;> (simp; try omega)
      have hdiv : r.val / 2 = i.val := by dsimp only [r]; cases val <;> (simp; try omega)
      by_cases hki : k = i.val
      · have hcond : r.val < 2 * s ∧ r.val / 2 = k := ⟨hrs, hdiv.trans hki.symm⟩
        rw [if_pos hki, if_pos hcond]; decide
      · have hcond : ¬ (r.val < 2 * s ∧ r.val / 2 = k) := by intro ⟨_, hd⟩; exact hki (hd.symm.trans hdiv)
        rw [if_neg hki, if_neg hcond]; decide
  have hsuf : ssVarSufWord (pair (pair (unary s) (pair (unary c) (encodeList encodeClause3 cls)))
        (pair (unary i.val) (if val then [true] else []))) =
      base8Bits c (fun j => ssDigit F r ⟨s + j.val, by omega⟩) := by
    have hcl_len : cls.length = c := List.length_ofFn
    have heq := ssVarSufWord_eq (unary s) cls i.val val
    rw [show unary cls.length = unary c by rw [hcl_len]] at heq
    rw [heq]
    dsimp only [base8Bits]
    congr 1; apply List.ext_getElem
    · simp [cls]
    · intro j hj _
      have hj' : j < c := by simpa [cls] using hj
      have hrs : r.val < 2 * s := by dsimp only [r]; have := i.isLt; cases val <;> (simp; try omega)
      rw [List.getElem_ofFn]
      conv_rhs => rw [List.getElem_ofFn]
      rw [ssDigit_clause_var F r hrs ⟨j, hj'⟩]
      have hdiv : (⟨r.val / 2, by omega⟩ : Fin s) = i := by
        ext; dsimp only [r]; cases val <;> (simp; try omega)
      have hmod : decide (r.val % 2 = 0) = val := by
        have hval : (2 * i.val + (if val then 0 else 1)) % 2 = if val then 0 else 1 := by
          cases val <;> simp
        dsimp only [r]; rw [hval]; cases val <;> simp
      rw [hdiv, hmod]
      have hcls_j : cls[j] = (((F.var ⟨j, hj'⟩ 0).val, F.goal ⟨j, hj'⟩ 0),
          ((F.var ⟨j, hj'⟩ 1).val, F.goal ⟨j, hj'⟩ 1),
          ((F.var ⟨j, hj'⟩ 2).val, F.goal ⟨j, hj'⟩ 2)) := by
        simp [cls]
      have hiff : (cls[j].1 = (i.val, val) ∨ cls[j].2.1 = (i.val, val) ∨ cls[j].2.2 = (i.val, val)) ↔
          ((F.var ⟨j, hj'⟩ 0 = i ∧ F.goal ⟨j, hj'⟩ 0 = val) ∨
           (F.var ⟨j, hj'⟩ 1 = i ∧ F.goal ⟨j, hj'⟩ 1 = val) ∨
           (F.var ⟨j, hj'⟩ 2 = i ∧ F.goal ⟨j, hj'⟩ 2 = val)) := by
        rw [hcls_j]
        simp only [Prod.mk.injEq, Fin.ext_iff]
      by_cases hor : (F.var ⟨j, hj'⟩ 0 = i ∧ F.goal ⟨j, hj'⟩ 0 = val) ∨
          (F.var ⟨j, hj'⟩ 1 = i ∧ F.goal ⟨j, hj'⟩ 1 = val) ∨
          (F.var ⟨j, hj'⟩ 2 = i ∧ F.goal ⟨j, hj'⟩ 2 = val)
      · rw [if_pos (hiff.mpr hor), if_pos hor]; decide
      · rw [if_neg (mt hiff.mp hor), if_neg hor]; decide
  dsimp only [ssVarItemWord]
  rw [hpref, hsuf, ← base8Bits_add s c (ssDigit F r)]
  have hbits : bitsToNat (base8Bits (s + c) (ssDigit F r)) = ssItem F r :=
    bitsToNat_base8Bits (s + c) (ssDigit F r) (fun k => (ssDigit_le_one F r k).trans_lt (by decide))
  have hpos : 0 < bitsToNat (base8Bits (s + c) (ssDigit F r)) := by
    rw [hbits, ssItem]
    dsimp only [evalBase8]
    have hge : ssDigit F r ⟨i.val, by omega⟩ * 8 ^ i.val ≤
        ∑ k : Fin (s + c), ssDigit F r k * 8 ^ k.val :=
      Finset.single_le_sum (f := fun k : Fin (s + c) => ssDigit F r k * 8 ^ k.val)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (s + c)))
    have hrs : r.val < 2 * s := by dsimp only [r]; have := i.isLt; cases val <;> (simp; try omega)
    have hdiv : r.val / 2 = i.val := by dsimp only [r]; cases val <;> (simp; try omega)
    have hd : ssDigit F r ⟨i.val, by omega⟩ = 1 := by
      dsimp only [ssDigit]; rw [dif_pos i.isLt, if_pos ⟨hrs, hdiv⟩]
    rw [hd, one_mul] at hge
    have hp : 1 ≤ 8 ^ i.val := Nat.one_le_pow _ _ (by decide)
    omega
  rw [norm_eq_encodeNat_of_pos hpos, hbits]

/-- Build the full `encodeList encodeNat (List.ofFn (ssItem F))` for `info = pair ws (pair cU wcls)`. -/
def ssAllItemsWord (info : Word) : Word :=
  let ws := fst info
  let cU := fst (sndWord info)
  let initAcc := ssSlackListWord (pair ws cU)
  let step : Word → Word := fun st =>
    let inf := fst st
    let idx := fst (sndWord st)
    let acc := sndWord (sndWord st)
    let idx' := idx.tail
    let tItem := ssVarItemWord (pair inf (pair idx' [true]))
    let fItem := ssVarItemWord (pair inf (pair idx' []))
    pair inf (pair idx' (pair tItem (pair fItem acc)))
  sndWord (sndWord ((step^[ws.length]) (pair info (pair ws initAcc))))

theorem polyTime_ssAllItems : _root_.Complexity.PolyTime ssAllItemsWord := by
  let ws : Word → Word := fst
  let cU : Word → Word := fun info => fst (sndWord info)
  let initAcc : Word → Word := fun info => ssSlackListWord (pair (ws info) (cU info))
  have hinitAcc : _root_.Complexity.PolyTime initAcc :=
    _root_.Complexity.polyTime_comp polyTime_ssSlackList (polyTime_pair_fun polyTime_fst (_root_.Complexity.polyTime_comp polyTime_fst polyTime_snd))
  let init : Word → Word := fun info => pair info (pair (ws info) (initAcc info))
  have hinit : _root_.Complexity.PolyTime init :=
    polyTime_pair_fun polyTime_id_fun (polyTime_pair_fun polyTime_fst hinitAcc)
  let step : Word → Word := fun st =>
    let inf := fst st
    let idx := fst (sndWord st)
    let acc := sndWord (sndWord st)
    let idx' := idx.tail
    let tItem := ssVarItemWord (pair inf (pair idx' [true]))
    let fItem := ssVarItemWord (pair inf (pair idx' []))
    pair inf (pair idx' (pair tItem (pair fItem acc)))
  have h_inf : _root_.Complexity.PolyTime (fst : Word → Word) := polyTime_fst
  have h_idx' : _root_.Complexity.PolyTime (fun st => (fst (sndWord st)).tail) :=
    _root_.Complexity.polyTime_comp polyTime_tail (_root_.Complexity.polyTime_comp polyTime_fst polyTime_snd)
  have h_acc : _root_.Complexity.PolyTime (fun st => sndWord (sndWord st)) :=
    _root_.Complexity.polyTime_comp polyTime_snd polyTime_snd
  have h_t : _root_.Complexity.PolyTime (fun st => ssVarItemWord (pair (fst st) (pair (fst (sndWord st)).tail [true]))) :=
    _root_.Complexity.polyTime_comp polyTime_ssVarItem
      (polyTime_pair_fun h_inf (polyTime_pair_fun h_idx' (polyTime_const [true])))
  have h_f : _root_.Complexity.PolyTime (fun st => ssVarItemWord (pair (fst st) (pair (fst (sndWord st)).tail []))) :=
    _root_.Complexity.polyTime_comp polyTime_ssVarItem
      (polyTime_pair_fun h_inf (polyTime_pair_fun h_idx' (polyTime_const [])))
  have hstep : _root_.Complexity.PolyTime step :=
    polyTime_pair_fun h_inf (polyTime_pair_fun h_idx' (polyTime_pair_fun h_t (polyTime_pair_fun h_f h_acc)))
  have hcount : _root_.Complexity.PolyTime (fun info => List.replicate (fst info).length true) :=
    _root_.Complexity.polyTime_comp polyTime_unaryLen polyTime_fst
  obtain ⟨cv, kv, hlv⟩ := _root_.Complexity.polyTime_output_length polyTime_ssVarItem
  obtain ⟨csl, ksl, hlsl⟩ := _root_.Complexity.polyTime_output_length hinitAcc
  let argBound : ℕ → ℕ := fun n => 4 * n + 20
  let vBound : ℕ → ℕ := fun n => _root_.Complexity.powerBound cv kv (argBound n)
  have hvBound : _root_.Complexity.PolynomialBound vBound :=
    (_root_.Complexity.PolynomialBound.power cv kv).comp
      (((_root_.Complexity.PolynomialBound.constant 4).mul _root_.Complexity.PolynomialBound.identity).add
        (_root_.Complexity.PolynomialBound.constant 20))
  let B : ℕ → ℕ := fun n =>
    2 * n + 2 * n + 2 * _root_.Complexity.powerBound csl ksl n +
      n * (4 * vBound n + 10) + 20
  have hB : _root_.Complexity.PolynomialBound B :=
    (((((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity).add
      ((_root_.Complexity.PolynomialBound.constant 2).mul _root_.Complexity.PolynomialBound.identity)).add
      ((_root_.Complexity.PolynomialBound.constant 2).mul (_root_.Complexity.PolynomialBound.power csl ksl))).add
      (_root_.Complexity.PolynomialBound.identity.mul
        (((_root_.Complexity.PolynomialBound.constant 4).mul hvBound).add (_root_.Complexity.PolynomialBound.constant 10)))).add
      (_root_.Complexity.PolynomialBound.constant 20)
  have hpow_mono : ∀ {c k a b : ℕ}, a ≤ b → _root_.Complexity.powerBound c k a ≤ _root_.Complexity.powerBound c k b := by
    intro c k a b hab
    simp only [_root_.Complexity.powerBound_eq]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  have hinv : ∀ (inf idx0 acc0 : Word) (t : ℕ), idx0.length ≤ inf.length →
      ∃ idx acc, (step^[t]) (pair inf (pair idx0 acc0)) = pair inf (pair idx acc) ∧
        idx.length ≤ idx0.length ∧ acc.length ≤ acc0.length + t * (4 * vBound inf.length + 10) := by
    intro inf idx0 acc0 t hidx0
    induction t with
    | zero => exact ⟨idx0, acc0, rfl, le_rfl, by simp⟩
    | succ t ih =>
      obtain ⟨idx, acc, hst, hidx, hacc⟩ := ih
      rw [Function.iterate_succ_apply', hst]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have htail_le : idx.tail.length ≤ idx.length := by cases idx <;> simp
      have harg_t : (pair inf (pair idx.tail [true])).length ≤ argBound inf.length := by
        simp only [length_pair, List.length_cons, List.length_nil, argBound]; omega
      have harg_f : (pair inf (pair idx.tail [])).length ≤ argBound inf.length := by
        simp only [length_pair, List.length_nil, argBound]; omega
      have ht_le : (ssVarItemWord (pair inf (pair idx.tail [true]))).length ≤ vBound inf.length :=
        (hlv _).trans (hpow_mono harg_t)
      have hf_le : (ssVarItemWord (pair inf (pair idx.tail []))).length ≤ vBound inf.length :=
        (hlv _).trans (hpow_mono harg_f)
      refine ⟨idx.tail, _, rfl, htail_le.trans hidx, ?_⟩
      simp only [length_pair]
      have hmul : (t + 1) * (4 * vBound inf.length + 10) =
          t * (4 * vBound inf.length + 10) + (4 * vBound inf.length + 10) := by ring
      omega
  have hlen : ∀ info t, t ≤ (fst info).length → ((step^[t]) (init info)).length ≤ B info.length := by
    intro info t ht
    dsimp only [init]
    have hfst_le : (fst info).length ≤ info.length := by
      dsimp only [fst]; cases hu : unpair info with
      | none => simp
      | some q => have hp := pair_of_unpair hu; have hl := congrArg List.length hp; simp only [length_pair] at hl; simp; omega
    obtain ⟨idx, acc, hst, hidx, hacc⟩ := hinv info (ws info) (initAcc info) t hfst_le
    rw [hst]
    have hws_le : (ws info).length ≤ info.length := hfst_le
    have hsl_le := hlsl info
    have hmul : t * (4 * vBound info.length + 10) ≤ info.length * (4 * vBound info.length + 10) :=
      Nat.mul_le_mul_right _ (ht.trans hfst_le)
    simp only [length_pair, B]
    omega
  change _root_.Complexity.PolyTime (fun info => sndWord (sndWord ((step^[(fst info).length]) (init info))))
  exact _root_.Complexity.polyTime_comp polyTime_snd
    (_root_.Complexity.polyTime_comp polyTime_snd (polyTime_boundedLoop hinit hstep hcount hB hlen))

private theorem ssAllItemsWord_eq {s c : ℕ} (hc : 0 < c) (F : Formula s c) :
    let cls := List.ofFn fun j : Fin c =>
      ((F.var j 0 |>.val, F.goal j 0),
       (F.var j 1 |>.val, F.goal j 1),
       (F.var j 2 |>.val, F.goal j 2))
    ssAllItemsWord (pair (unary s) (pair (unary c) (encodeList encodeClause3 cls))) =
      encodeList encodeNat (List.ofFn (ssItem F)) := by
  intro cls
  let info := pair (unary s) (pair (unary c) (encodeList encodeClause3 cls))
  let step : Word → Word := fun st =>
    let inf := fst st
    let idx := fst (sndWord st)
    let acc := sndWord (sndWord st)
    let idx' := idx.tail
    let tItem := ssVarItemWord (pair inf (pair idx' [true]))
    let fItem := ssVarItemWord (pair inf (pair idx' []))
    pair inf (pair idx' (pair tItem (pair fItem acc)))
  have hrun : ∀ (k : ℕ) (hk : k ≤ s) (ys : List ℕ),
      (step^[k]) (pair info (pair (unary k) (encodeList encodeNat ys))) =
        pair info (pair [] (encodeList encodeNat ((List.ofFn fun m : Fin (2 * k) =>
          ssItem F ⟨m.val, by omega⟩) ++ ys))) := by
    intro k
    induction k with
    | zero =>
      intro _ ys
      simp [unary]
    | succ k ih =>
      intro hk ys
      rw [Function.iterate_succ_apply]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have htail : (unary (k + 1)).tail = unary k := by simp [unary, List.replicate_succ]
      rw [htail]
      have hk_s : k < s := by omega
      have ht_eq := ssVarItemWord_eq F ⟨k, hk_s⟩ true
      have hf_eq := ssVarItemWord_eq F ⟨k, hk_s⟩ false
      simp only [↓reduceIte, Nat.add_zero] at ht_eq hf_eq
      change ssVarItemWord (pair info (pair (unary k) [true])) =
          encodeNat (ssItem F ⟨2 * k, _⟩) at ht_eq
      change ssVarItemWord (pair info (pair (unary k) [])) =
          encodeNat (ssItem F ⟨2 * k + 1, _⟩) at hf_eq
      rw [ht_eq, hf_eq, ← encodeList_cons, ← encodeList_cons]
      have hih := ih (by omega) (ssItem F ⟨2 * k, by omega⟩ :: ssItem F ⟨2 * k + 1, by omega⟩ :: ys)
      dsimp only [step] at hih
      rw [hih]
      congr 3
      have h2k : (List.ofFn fun m : Fin (2 * (k + 1)) => ssItem F ⟨m.val, by omega⟩) =
          (List.ofFn fun m : Fin (2 * k) => ssItem F ⟨m.val, by omega⟩) ++
            [ssItem F ⟨2 * k, by omega⟩, ssItem F ⟨2 * k + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro m hm _
          have hm' : m < 2 * (k + 1) := by simp at hm; omega
          by_cases hlt : m < 2 * k
          · rw [List.getElem_append_left (by simp [hlt])]
            simp only [List.getElem_ofFn]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn]
            have hcases : m = 2 * k ∨ m = 2 * k + 1 := by omega
            rcases hcases with rfl | rfl <;> simp [show 2 * k - 2 * k = 0 by omega, show 2 * k + 1 - 2 * k = 1 by omega]
      rw [h2k, List.append_assoc]
      rfl
  dsimp only [ssAllItemsWord]
  change sndWord (sndWord ((step^[(fst info).length])
    (pair info (pair (fst info) (ssSlackListWord (pair (fst info) (fst (sndWord info)))))))) = _
  have hfst_info : fst info = unary s := by simp [info]
  have hcU_info : fst (sndWord info) = unary c := by simp [info]
  rw [hfst_info, hcU_info, length_unary, ssSlackListWord_eq hc]
  let slackYs : List ℕ := List.ofFn fun m : Fin (2 * c) => 8 ^ (s + m.val / 2)
  have h0 := hrun s le_rfl slackYs
  rw [h0, sndWord_pair, sndWord_pair]
  congr 1
  apply List.ext_getElem
  · simp [slackYs]
  · intro m hm _
    have hm' : m < 2 * s + 2 * c := by simpa [slackYs] using hm
    by_cases hms : m < 2 * s
    · rw [List.getElem_append_left (by simp [hms]), List.getElem_ofFn, List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn, List.getElem_ofFn]
      simp only [slackYs, List.getElem_ofFn, ssItem]
      let r : Fin (2 * s + 2 * c) := ⟨m, hm'⟩
      let j : Fin c := ⟨(m - 2 * s) / 2, by omega⟩
      let k0 : Fin (s + c) := ⟨s + j.val, by omega⟩
      have hzero : ∀ k : Fin (s + c), k ≠ k0 → ssDigit F r k * 8 ^ k.val = 0 := by
        intro k hne
        have hd0 : ssDigit F r k = 0 := by
          dsimp only [ssDigit]
          by_cases hk : k.val < s
          · rw [dif_pos hk, if_neg (by intro ⟨hlt, _⟩; dsimp [r] at hlt; omega)]
          · rw [dif_neg hk, dif_neg (by dsimp [r]; omega)]
            rw [if_neg]
            intro hdiv
            apply hne
            ext; dsimp [k0, j, r] at hdiv ⊢; omega
        simp [hd0]
      have hsub : evalBase8 (s + c) (ssDigit F r) = ssDigit F r k0 * 8 ^ k0.val := by
        dsimp only [evalBase8]
        rw [Finset.sum_eq_single k0 (fun k _ hk => hzero k hk) (fun h => absurd (Finset.mem_univ k0) h)]
      have hrs : ¬ r.val < 2 * s := by dsimp [r]; omega
      have hd1 : ssDigit F r k0 = 1 := by
        dsimp only [k0]
        rw [ssDigit_clause_slack F r hrs j, if_pos rfl]
      rw [hsub, hd1, one_mul]
      simp [k0, j]

/-- Polynomial-time reduction from `AlgebraicOrbits.threeSATLang` to
`SubsetSumLang SLC.Master.encodeSSInstance`. -/
def threeSATToSubsetSum (w : Word) : Word :=
  let chk := check3SATWord w
  if !chk.isEmpty then
    let info := sndWord chk
    let ws := fst info
    let cU := fst (sndWord info)
    if cU.isEmpty then
      trueSSWord
    else
      let nU := ws ++ ws ++ cU ++ cU
      let target := ssTargetWord (pair ws cU)
      let items := ssAllItemsWord info
      pair nU (pair target items)
  else
    badSSWord

theorem polyTime_threeSATToSubsetSum : _root_.Complexity.PolyTime threeSATToSubsetSum := by
  let chk : Word → Word := check3SATWord
  let info : Word → Word := fun w => sndWord (chk w)
  let ws : Word → Word := fun w => fst (info w)
  let cU : Word → Word := fun w => fst (sndWord (info w))
  have hchk : _root_.Complexity.PolyTime chk := polyTime_check3SAT
  have hinfo : _root_.Complexity.PolyTime info := _root_.Complexity.polyTime_comp polyTime_snd hchk
  have hws : _root_.Complexity.PolyTime ws := _root_.Complexity.polyTime_comp polyTime_fst hinfo
  have hcU : _root_.Complexity.PolyTime cU :=
    _root_.Complexity.polyTime_comp polyTime_fst (_root_.Complexity.polyTime_comp polyTime_snd hinfo)
  let nU : Word → Word := fun w => ws w ++ ws w ++ cU w ++ cU w
  have hnU : _root_.Complexity.PolyTime nU :=
    polyTime_append (polyTime_append (polyTime_append hws hws) hcU) hcU
  have htarget : _root_.Complexity.PolyTime (fun w => ssTargetWord (pair (ws w) (cU w))) :=
    _root_.Complexity.polyTime_comp polyTime_ssTarget (polyTime_pair_fun hws hcU)
  have hitems : _root_.Complexity.PolyTime (fun w => ssAllItemsWord (info w)) :=
    _root_.Complexity.polyTime_comp polyTime_ssAllItems hinfo
  have hmain : _root_.Complexity.PolyTime (fun w => pair (nU w) (pair (ssTargetWord (pair (ws w) (cU w))) (ssAllItemsWord (info w)))) :=
    polyTime_pair_fun hnU (polyTime_pair_fun htarget hitems)
  refine _root_.Complexity.polyTime_congr (fun w => ?_)
    (polyTime_ite hchk (polyTime_ite hcU hmain (polyTime_const trueSSWord)) (polyTime_const badSSWord))
  dsimp only [threeSATToSubsetSum, chk, info, ws, cU, nU]
  cases (check3SATWord w).isEmpty <;> cases (fst (sndWord (sndWord (check3SATWord w)))).isEmpty <;> simp

theorem threeSATToSubsetSum_iff (w : Word) :
    threeSATLang w ↔ SubsetSumLang SLC.Master.encodeSSInstance (threeSATToSubsetSum w) := by
  have hspec := check3SATWord_spec w
  cases hdec : decodeFormula3SAT w with
  | none =>
    have hnil : check3SATWord w = [] := hspec.1.mpr hdec
    have hred : threeSATToSubsetSum w = badSSWord := by
      dsimp only [threeSATToSubsetSum]
      rw [hnil]
      simp
    rw [hred]
    constructor
    · rintro ⟨s, c, F, h1, _⟩; rw [hdec] at h1; cases h1
    · intro h; exact absurd h not_subsetSumLang_badSSWord
  | some X =>
    rcases X with ⟨s, c, F⟩
    have hchk := hspec.2 s c F hdec
    let cls := List.ofFn fun j : Fin c =>
      ((F.var j 0 |>.val, F.goal j 0),
       (F.var j 1 |>.val, F.goal j 1),
       (F.var j 2 |>.val, F.goal j 2))
    have hthree : threeSATLang w ↔ F.Satisfiable := by
      constructor
      · rintro ⟨s', c', F', h1, hsat⟩
        rw [hdec] at h1
        exact sigma_formula_satisfiable_cast (Option.some.inj h1).symm hsat
      · intro hsat; exact ⟨s, c, F, hdec, hsat⟩
    rw [hthree]
    clear hthree hdec hspec cls
    revert F hchk
    cases hc : c with
    | zero =>
      intro F hchk
      have hred : threeSATToSubsetSum w = trueSSWord := by
        dsimp only [threeSATToSubsetSum]
        rw [hchk]
        simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, fst_pair, sndWord_pair,
          pair_ne_nil, show ¬ (pair [true] _).isEmpty = true from by simp [pair_ne_nil]]
        simp [unary]
      rw [hred]
      constructor
      · intro _; exact subsetSumLang_trueSSWord
      · intro _; exact ⟨fun _ => false, fun j => Fin.elim0 j⟩
    | succ c' =>
      intro F hchk
      have hc_pos : 0 < c' + 1 := by omega
      have hred : threeSATToSubsetSum w = SLC.Master.encodeSSInstance (ssInstanceOfFormula F) := by
        dsimp only [threeSATToSubsetSum]
        rw [hchk]
        let cls' := List.ofFn fun j : Fin (c' + 1) =>
          ((F.var j 0 |>.val, F.goal j 0),
           (F.var j 1 |>.val, F.goal j 1),
           (F.var j 2 |>.val, F.goal j 2))
        have hne_chk : (!List.isEmpty (pair [true] (pair (unary s) (pair (unary (c' + 1)) (encodeList encodeClause3 cls'))))) = true := by
          simp [pair_ne_nil]
        change (if !(pair [true] (pair (unary s) (pair (unary (c' + 1)) (encodeList encodeClause3 cls')))).isEmpty then _ else _) = _
        rw [if_pos hne_chk, sndWord_pair, fst_pair, sndWord_pair, fst_pair]
        have hne_cU : ¬ (unary (c' + 1)).isEmpty = true := by simp [unary]
        rw [if_neg hne_cU]
        have hn : unary s ++ unary s ++ unary (c' + 1) ++ unary (c' + 1) = unary (2 * s + 2 * (c' + 1)) := by
          dsimp only [unary]
          rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        rw [hn, ssTargetWord_eq hc_pos, ssAllItemsWord_eq hc_pos F]
        rfl
      rw [hred, subsetSumLang_iff SLC.Master.encodeSSInstance_injective, ssInstanceOfFormula_yes_iff F]

/-- Polynomial-time many-one reduction from `AlgebraicOrbits.threeSATLang` to
`SubsetSumLang SLC.Master.encodeSSInstance`. -/
theorem subsetSumLang_polyRed_from_threeSAT :
    _root_.Complexity.PolyRed threeSATLang (SubsetSumLang SLC.Master.encodeSSInstance) :=
  ⟨threeSATToSubsetSum, polyTime_threeSATToSubsetSum, threeSATToSubsetSum_iff⟩

/-- Unconditional `NP`-hardness of `SubsetSumLang SLC.Master.encodeSSInstance`
via Cook–Levin + 3-SAT → Base-8 Subset-Sum. -/
theorem subsetSumLang_npHard :
    _root_.Complexity.NPHard (SubsetSumLang SLC.Master.encodeSSInstance) :=
  threeSATLang_npHard.of_reduction subsetSumLang_polyRed_from_threeSAT

end ThreeSATToSubsetSum

end SLC.Unconditional.CookLevin

