import SLC.Paper.ComplexityClasses
import Mathlib.Data.Nat.Pairing
import Complexity.Machine
import Complexity.Classes
import Complexity.PolynomialBound
import Complexity.TapeEquiv
import Complexity.StackMachine
import Complexity.StackCompiler
import Complexity.StackEncoding
import Complexity.StackInit
import Complexity.StackSimulation
import Complexity.StackCompile

/-!
# Physical Single-Tape Turing Machine Space/Time Semantics & `turingCostModel`

This module formalizes physical working-space semantics (`trimmedSpan`, `runWorkSpace`,
`runInputWorkSpace`) on `_root_.Complexity.Machine` (`NPCompleteness-Lean4`), proves a
fuel-independent space simulation theorem (`stackCompile_simulate_space`,
`stackCompile_workSpace_le`) for `_root_.Complexity.StackCompile.compile` under a
register-width cap `StackRunCap`, instantiates `turingCostModel : SLC.Complexity.CostModel`,
and proves the bridge theorems to `SLC.Complexity` classes.
-/

namespace SLC.Unconditional.Turing

open SLC.Complexity

/-! ## 1. Physical Single-Tape Space & Complexity Classes -/

/-- Drop trailing `.blank` symbols from a symbol list. -/
def trimBlanks (xs : List _root_.Complexity.Symbol) : List _root_.Complexity.Symbol :=
  (xs.reverse.dropWhile (· == .blank)).reverse

/-- Trimmed non-blank physical tape span (left + right, omitting outer blanks). -/
def trimmedSpan (t : _root_.Complexity.Tape) : ℕ :=
  (t.left.reverse.dropWhile (· == .blank)).length +
    (t.right.reverse.dropWhile (· == .blank)).length

theorem trimmedSpan_eq_trimBlanks (t : _root_.Complexity.Tape) :
    trimmedSpan t = (trimBlanks t.left).length + (trimBlanks t.right).length := by
  simp [trimmedSpan, trimBlanks]

private theorem length_dropWhile_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.dropWhile_cons]
    cases p x
    · simp
    · simp; omega

theorem trimBlanks_length_le (xs : List _root_.Complexity.Symbol) :
    (trimBlanks xs).length ≤ xs.length := by
  rw [trimBlanks, List.length_reverse]
  exact (length_dropWhile_le _ _).trans (by simp)

theorem trimmedSpan_le_size (t : _root_.Complexity.Tape) :
    trimmedSpan t ≤ t.size := by
  rw [trimmedSpan_eq_trimBlanks, _root_.Complexity.Tape.size]
  exact Nat.add_le_add (trimBlanks_length_le t.left) (trimBlanks_length_le t.right)

private theorem dropWhile_blank_of_nonblank (xs : List _root_.Complexity.Symbol)
    (h : ∀ a ∈ xs, a ≠ .blank) :
    xs.dropWhile (· == .blank) = xs := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    have ha : a ≠ .blank := h a (by simp)
    have hbeq : (a == .blank) = false := by
      cases a <;> simp at ha ⊢
    simp [List.dropWhile_cons, hbeq]

theorem trimBlanks_of_nonblank (xs : List _root_.Complexity.Symbol)
    (h : ∀ a ∈ xs, a ≠ .blank) :
    trimBlanks xs = xs := by
  unfold trimBlanks
  rw [dropWhile_blank_of_nonblank xs.reverse (fun a ha => h a (by simpa using ha))]
  exact List.reverse_reverse xs

@[simp] theorem trimBlanks_nil : trimBlanks [] = [] := rfl

@[simp] theorem trimBlanks_singleton_blank : trimBlanks [.blank] = [] := by
  simp [trimBlanks]

theorem trimmedSpan_ofInput (x : Word) :
    trimmedSpan (_root_.Complexity.Tape.ofInput x) = x.length := by
  rw [trimmedSpan_eq_trimBlanks, _root_.Complexity.Tape.ofInput]
  have hnb : ∀ a ∈ x.map _root_.Complexity.Symbol.bit, a ≠ .blank := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
    simp
  rw [trimBlanks_nil, trimBlanks_of_nonblank _ hnb]
  simp

private theorem dropWhile_append_nil {α : Type} (p : α → Bool) (l : List α) (x : α)
    (h : l.dropWhile p = []) : (l ++ [x]).dropWhile p = [x].dropWhile p := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.dropWhile_cons] at h
    cases hz : p z
    · simp [hz] at h
    · simp only [hz, ↓reduceIte] at h
      conv_lhs => rw [List.cons_append, List.dropWhile_cons, hz]
      simp only [↓reduceIte]
      exact ih h

private theorem dropWhile_append_ne_nil {α : Type} (p : α → Bool) (l : List α) (x : α)
    (h : l.dropWhile p ≠ []) : (l ++ [x]).dropWhile p = l.dropWhile p ++ [x] := by
  induction l with
  | nil => simp at h
  | cons z zs ih =>
    simp only [List.dropWhile_cons] at h
    cases hz : p z
    · simp [List.cons_append, List.dropWhile_cons, hz]
    · simp only [hz, ↓reduceIte] at h
      conv_lhs => rw [List.cons_append, List.dropWhile_cons, hz]
      conv_rhs => rw [List.dropWhile_cons, hz]
      simp only [↓reduceIte]
      exact ih h

private theorem trimBlanks_cons (x : _root_.Complexity.Symbol)
    (xs : List _root_.Complexity.Symbol) :
    trimBlanks (x :: xs) =
      if (trimBlanks xs).isEmpty && (x == .blank) then [] else x :: trimBlanks xs := by
  unfold trimBlanks
  rw [List.reverse_cons]
  cases hd : xs.reverse.dropWhile (· == .blank) with
  | nil =>
    have hdrop := dropWhile_append_nil (· == .blank) xs.reverse x hd
    rw [hdrop]
    cases x with
    | blank => simp
    | bit b => cases b <;> simp
    | sep => simp
  | cons y ys =>
    have hne : xs.reverse.dropWhile (· == .blank) ≠ [] := by simp [hd]
    have hdrop := dropWhile_append_ne_nil (· == .blank) xs.reverse x hne
    rw [hdrop, hd, List.reverse_append]
    simp

theorem output_length_le_trimmedSpan (t : _root_.Complexity.Tape) :
    t.output.length ≤ trimmedSpan t := by
  rw [trimmedSpan_eq_trimBlanks, _root_.Complexity.Tape.output]
  suffices h : ∀ xs : List _root_.Complexity.Symbol,
      (_root_.Complexity.Tape.bits xs).length ≤ (trimBlanks xs).length by
    exact (h t.right).trans (Nat.le_add_left _ _)
  intro xs
  induction xs with
  | nil => simp [_root_.Complexity.Tape.bits]
  | cons x xs ih =>
    rw [trimBlanks_cons]
    cases x with
    | blank => simp [_root_.Complexity.Tape.bits]
    | sep => simp [_root_.Complexity.Tape.bits]
    | bit b =>
      have hxb : ((_root_.Complexity.Symbol.bit b) == .blank) = false := rfl
      simp only [_root_.Complexity.Tape.bits, List.length_cons, hxb, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      omega

theorem trimBlanks_eq_of_blankEq {xs ys : List _root_.Complexity.Symbol}
    (h : _root_.Complexity.BlankEq xs ys) : trimBlanks xs = trimBlanks ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : y = .blank := (h 0).symm
      have hdrop : _root_.Complexity.BlankEq [] ys := by
        intro n
        simpa [List.getD_cons_succ] using h (n + 1)
      have hys := ih hdrop
      rw [trimBlanks_cons, ← hys]
      subst hy
      simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hx : x = .blank := h 0
      have hdrop : _root_.Complexity.BlankEq xs [] := by
        intro n
        simpa [List.getD_cons_succ] using h (n + 1)
      have hxs := ih hdrop
      rw [trimBlanks_cons, hxs]
      subst hx
      simp
    | cons y ys =>
      have hxy : x = y := h 0
      have hdrop : _root_.Complexity.BlankEq xs ys := by
        intro n
        simpa [List.getD_cons_succ] using h (n + 1)
      have hxs := ih hdrop
      rw [trimBlanks_cons, trimBlanks_cons, hxy, hxs]

theorem trimBlanks_blankEq (xs : List _root_.Complexity.Symbol) :
    _root_.Complexity.BlankEq (trimBlanks xs) xs := by
  induction xs with
  | nil => exact _root_.Complexity.BlankEq.refl []
  | cons x xs ih =>
    rw [trimBlanks_cons]
    by_cases h : (trimBlanks xs).isEmpty && (x == .blank)
    · have h1 : trimBlanks xs = [] ∧ x = .blank := by
        have h' : (trimBlanks xs).isEmpty = true ∧ (x == .blank) = true := by
          simpa [Bool.and_eq_true] using h
        have h2 := h'.2
        refine ⟨by simpa [List.isEmpty_iff] using h'.1, ?_⟩
        cases x <;> simp at h2 ⊢
      obtain ⟨ht, rfl⟩ := h1
      rw [ht] at ih
      simp only [h, ↓reduceIte]
      intro n
      cases n with
      | zero => rfl
      | succ n => simpa [List.getD_cons_succ] using ih n
    · simp only [h, ↓reduceIte]
      exact ih.cons x

theorem trimmedSpan_eq_of_equivalent {t₁ t₂ : _root_.Complexity.Tape}
    (h : t₁.Equivalent t₂) : trimmedSpan t₁ = trimmedSpan t₂ := by
  rw [trimmedSpan_eq_trimBlanks, trimmedSpan_eq_trimBlanks]
  rw [trimBlanks_eq_of_blankEq h.1, trimBlanks_eq_of_blankEq h.2]

theorem trimmedSpan_move_write_le (a : _root_.Complexity.Symbol) (d : _root_.Complexity.Move)
    (t : _root_.Complexity.Tape) :
    trimmedSpan ((t.write a).move d) ≤ trimmedSpan t + 2 := by
  let t' : _root_.Complexity.Tape := ⟨trimBlanks t.left, trimBlanks t.right⟩
  have heq : t'.Equivalent t := ⟨trimBlanks_blankEq t.left, trimBlanks_blankEq t.right⟩
  have heq' : ((t'.write a).move d).Equivalent ((t.write a).move d) := (heq.write a).move d
  rw [← trimmedSpan_eq_of_equivalent heq']
  calc trimmedSpan ((t'.write a).move d)
      ≤ ((t'.write a).move d).size := trimmedSpan_le_size _
    _ ≤ t'.size + 2 := _root_.Complexity.Tape.move_write_size_le a d t'
    _ = trimmedSpan t + 2 := by
        rw [trimmedSpan_eq_trimBlanks, _root_.Complexity.Tape.size]

/-- Working space (max trimmed tape span over all visited configurations) of `run`. -/
def runWorkSpace (M : _root_.Complexity.Machine) : ℕ → _root_.Complexity.Config M → ℕ
  | 0, c => trimmedSpan c.tape
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt _ => trimmedSpan c.tape
    | .step a d q =>
      max (trimmedSpan c.tape) (runWorkSpace M fuel ⟨q, (c.tape.write a).move d⟩)

/-- Working space from the initial configuration on `x`. -/
def runInputWorkSpace (M : _root_.Complexity.Machine) (fuel : ℕ) (x : Word) : ℕ :=
  runWorkSpace M fuel (_root_.Complexity.initial M x)

theorem trimmedSpan_le_runWorkSpace (M : _root_.Complexity.Machine) (fuel : ℕ)
    (c : _root_.Complexity.Config M) :
    trimmedSpan c.tape ≤ runWorkSpace M fuel c := by
  cases fuel with
  | zero => exact le_rfl
  | succ fuel =>
    simp only [runWorkSpace]
    cases M.code c.state c.tape.read with
    | halt _ => exact le_rfl
    | step a d q => exact le_max_left _ _

theorem runWorkSpace_equivalent (M : _root_.Complexity.Machine) (fuel : ℕ)
    (q : Fin (M.states + 1)) (t₁ t₂ : _root_.Complexity.Tape) (h : t₁.Equivalent t₂) :
    runWorkSpace M fuel ⟨q, t₁⟩ = runWorkSpace M fuel ⟨q, t₂⟩ := by
  induction fuel generalizing q t₁ t₂ with
  | zero => exact trimmedSpan_eq_of_equivalent h
  | succ fuel ih =>
    simp only [runWorkSpace]
    rw [← h.read, trimmedSpan_eq_of_equivalent h]
    cases hc : M.code q t₁.read with
    | halt _ => simp [hc]
    | step a d q' =>
      simp only [hc]
      rw [ih q' _ _ ((h.write a).move d)]

theorem runWorkSpace_mono_of_run (M : _root_.Complexity.Machine) {fuel fuel' : ℕ}
    (c : _root_.Complexity.Config M) {res : Bool × _root_.Complexity.Tape}
    (hrun : _root_.Complexity.run M fuel c = some res) (hle : fuel ≤ fuel') :
    runWorkSpace M fuel' c = runWorkSpace M fuel c := by
  induction fuel generalizing fuel' c with
  | zero => simp [_root_.Complexity.run] at hrun
  | succ fuel ih =>
    obtain ⟨f'', rfl⟩ : ∃ m, fuel' = m + 1 := by
      cases fuel' with
      | zero => omega
      | succ m => exact ⟨m, rfl⟩
    simp only [runWorkSpace]
    simp only [_root_.Complexity.run] at hrun
    cases hc : M.code c.state c.tape.read with
    | halt _ => simp [hc]
    | step a d q =>
      simp only [hc] at hrun
      have ih' := ih (fuel' := f'') _ hrun (by omega)
      simp only [hc, ih']

theorem runWorkSpace_le (M : _root_.Complexity.Machine) (fuel : ℕ)
    (c : _root_.Complexity.Config M) :
    runWorkSpace M fuel c ≤ trimmedSpan c.tape + 2 * fuel := by
  induction fuel generalizing c with
  | zero => simp [runWorkSpace]
  | succ fuel ih =>
    simp only [runWorkSpace]
    cases hc : M.code c.state c.tape.read with
    | halt _ => simp
    | step a d q =>
      have h1 := ih ⟨q, (c.tape.write a).move d⟩
      have h2 := trimmedSpan_move_write_le a d c.tape
      dsimp only at h1
      simp only
      omega

theorem runInputWorkSpace_le (M : _root_.Complexity.Machine) (fuel : ℕ) (x : Word) :
    runInputWorkSpace M fuel x ≤ x.length + 2 * fuel := by
  unfold runInputWorkSpace
  have h := runWorkSpace_le M fuel (_root_.Complexity.initial M x)
  simpa [_root_.Complexity.initial, trimmedSpan_ofInput] using h

/-- Physical single-tape polynomial working space. -/
def PhysicalInPSPACE (L : SLC.Complexity.Lang) : Prop :=
  ∃ (M : _root_.Complexity.Machine) (p : Polynomial ℕ), ∀ x : Word,
    ∃ t b tape, _root_.Complexity.runInput M t x = some (b, tape) ∧
      runInputWorkSpace M t x ≤ p.eval x.length ∧ (L x ↔ b = true)

/-- Physical single-tape deterministic exponential time. -/
def PhysicalInEXPTIME (L : SLC.Complexity.Lang) : Prop :=
  ∃ (M : _root_.Complexity.Machine) (e : Polynomial ℕ), ∀ x : Word,
    ∃ t b tape, t ≤ 2 ^ e.eval x.length ∧
      _root_.Complexity.runInput M t x = some (b, tape) ∧ (L x ↔ b = true)

/-- Physical single-tape nondeterministic exponential time via exponential-length witnesses. -/
def PhysicalInNEXPTIME (L : SLC.Complexity.Lang) : Prop :=
  ∃ (M : _root_.Complexity.Machine) (p q : Polynomial ℕ),
    (∀ x w : Word, w.length ≤ 2 ^ q.eval x.length →
      ∃ t b tape, t ≤ 2 ^ p.eval x.length ∧
        _root_.Complexity.runInput M t (SLC.Complexity.pair x w) = some (b, tape)) ∧
    (∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
      _root_.Complexity.Accepts M (SLC.Complexity.pair x w))

/-- Complement of `PhysicalInNEXPTIME`. -/
def PhysicalInCoNEXPTIME (L : SLC.Complexity.Lang) : Prop :=
  PhysicalInNEXPTIME (SLC.Complexity.co L)

/-! ## 2. Fuel-Independent Physical Space Bound for `StackCompile.compile` -/

section StackSpace

open _root_.Complexity.StackCompiler
open _root_.Complexity.StackEncoding
open _root_.Complexity.StackSimulation

theorem runWorkSpace_rename (M N : _root_.Complexity.Machine)
    (rename : Fin (M.states + 1) → Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = (M.code q a).mapState rename)
    (fuel : ℕ) (c : _root_.Complexity.Config M) :
    runWorkSpace N fuel ⟨rename c.state, c.tape⟩ = runWorkSpace M fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [runWorkSpace, hcode]
    cases hc : M.code c.state c.tape.read with
    | halt _ => rfl
    | step a d q =>
      simp only [_root_.Complexity.Instruction.mapState]
      rw [ih ⟨q, (c.tape.write a).move d⟩]

theorem runWorkSpace_continue (M N : _root_.Complexity.Machine)
    (rename : Fin (M.states + 1) → Fin (N.states + 1))
    (next : Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = continueInstruction rename next a (M.code q a))
    (fuel : ℕ) (c : _root_.Complexity.Config M) (t : _root_.Complexity.Tape)
    (hrun : _root_.Complexity.run M fuel c = some (true, t)) (ht : t.right ≠ [])
    (nextFuel : ℕ) (result : Bool × _root_.Complexity.Tape)
    (hnext : _root_.Complexity.run N nextFuel ⟨next, t⟩ = some result) :
    runWorkSpace N (fuel + nextFuel) ⟨rename c.state, c.tape⟩ =
      max (runWorkSpace M fuel c) (runWorkSpace N nextFuel ⟨next, t⟩) := by
  induction fuel generalizing c with
  | zero => simp [_root_.Complexity.run] at hrun
  | succ fuel ih =>
    cases hc : M.code c.state c.tape.read with
    | halt decision =>
      cases decision with
      | false => simp [_root_.Complexity.run, hc] at hrun
      | true =>
        have hct : c.tape = t := by simpa [_root_.Complexity.run, hc] using hrun
        have hw : t.write t.read = t := write_read_of_nonempty t ht
        have hmono := runWorkSpace_mono_of_run N ⟨next, t⟩ hnext (Nat.le_add_left nextFuel fuel)
        have htrim : trimmedSpan t ≤ runWorkSpace N nextFuel ⟨next, t⟩ :=
          trimmedSpan_le_runWorkSpace N nextFuel ⟨next, t⟩
        rw [hct] at hc
        simp only [Nat.succ_add, runWorkSpace, hcode, hc, continueInstruction, hct, hw,
          _root_.Complexity.Tape.move, hmono]
    | step a d q =>
      simp only [_root_.Complexity.run, hc] at hrun
      have ih' := ih ⟨q, (c.tape.write a).move d⟩ hrun
      simp only [Nat.succ_add, runWorkSpace, hcode, hc, continueInstruction]
      rw [ih', max_assoc]

theorem runWorkSpace_sequence (M N : _root_.Complexity.Machine) (fuel nextFuel : ℕ)
    (c : _root_.Complexity.Config M) (t : _root_.Complexity.Tape)
    (result : Bool × _root_.Complexity.Tape)
    (hrun : _root_.Complexity.run M fuel c = some (true, t)) (ht : t.right ≠ [])
    (hnext : _root_.Complexity.run N nextFuel ⟨N.start, t⟩ = some result) :
    runWorkSpace (sequenceMachine M N) (fuel + nextFuel) ⟨sequenceLeft M N c.state, c.tape⟩ =
      max (runWorkSpace M fuel c) (runWorkSpace N nextFuel ⟨N.start, t⟩) := by
  have hnext' : _root_.Complexity.run (sequenceMachine M N) nextFuel
      ⟨sequenceRight M N N.start, t⟩ = some result := by
    rw [_root_.Complexity.run_rename N (sequenceMachine M N) (sequenceRight M N)
      (sequence_code_right M N) nextFuel ⟨N.start, t⟩]
    exact hnext
  have hc := runWorkSpace_continue M (sequenceMachine M N) (sequenceLeft M N)
    (sequenceRight M N N.start) (sequence_code_left M N) fuel c t hrun ht nextFuel result hnext'
  rw [hc, runWorkSpace_rename N (sequenceMachine M N) (sequenceRight M N)
    (sequence_code_right M N) nextFuel ⟨N.start, t⟩]

/-- Bounded halting with both step budget and working-space budget. -/
def HaltsWithinSpace (N : _root_.Complexity.Machine) (budget spaceBound : ℕ)
    (q : Fin (N.states + 1)) (t : _root_.Complexity.Tape)
    (post : Bool × _root_.Complexity.Tape → Prop) : Prop :=
  ∃ time result, time ≤ budget ∧ _root_.Complexity.run N time ⟨q, t⟩ = some result ∧
    runWorkSpace N time ⟨q, t⟩ ≤ spaceBound ∧ post result

theorem HaltsWithinSpace.mono {N : _root_.Complexity.Machine} {budget budget' spaceBound : ℕ}
    {q : Fin (N.states + 1)} {t : _root_.Complexity.Tape}
    {post : Bool × _root_.Complexity.Tape → Prop}
    (h : HaltsWithinSpace N budget spaceBound q t post) (hb : budget ≤ budget') :
    HaltsWithinSpace N budget' spaceBound q t post := by
  obtain ⟨time, result, ht, hr, hs, hp⟩ := h
  exact ⟨time, result, Nat.le_trans ht hb, hr, hs, hp⟩

theorem HaltsWithinSpace.post {N : _root_.Complexity.Machine} {budget spaceBound : ℕ}
    {q : Fin (N.states + 1)} {t : _root_.Complexity.Tape}
    {post post' : Bool × _root_.Complexity.Tape → Prop}
    (h : HaltsWithinSpace N budget spaceBound q t post)
    (hp : ∀ result, post result → post' result) :
    HaltsWithinSpace N budget spaceBound q t post' := by
  obtain ⟨time, result, ht, hr, hs, hp'⟩ := h
  exact ⟨time, result, ht, hr, hs, hp result hp'⟩

theorem HaltsWithinSpace.step {N : _root_.Complexity.Machine} {budget spaceBound : ℕ}
    {q q' : Fin (N.states + 1)} {t : _root_.Complexity.Tape}
    {a : _root_.Complexity.Symbol} {d : _root_.Complexity.Move}
    {post : Bool × _root_.Complexity.Tape → Prop}
    (hc : N.code q t.read = .step a d q')
    (htrim : trimmedSpan t ≤ spaceBound)
    (h : HaltsWithinSpace N budget spaceBound q' ((t.write a).move d) post) :
    HaltsWithinSpace N (budget + 1) spaceBound q t post := by
  obtain ⟨time, result, ht, hr, hs, hp⟩ := h
  refine ⟨time + 1, result, by omega, ?_, ?_, hp⟩
  · simpa only [_root_.Complexity.run, hc] using hr
  · simp only [runWorkSpace, hc]
    exact max_le htrim hs

theorem macro_continue_equivalent_space (P N : _root_.Complexity.Machine)
    (rename : Fin (P.states + 1) → Fin (N.states + 1))
    (next : Fin (N.states + 1))
    (hcode : ∀ q a, N.code (rename q) a = continueInstruction rename next a (P.code q a))
    (fuel budget spaceBound : ℕ) (q : Fin (P.states + 1))
    (input output actual : _root_.Complexity.Tape)
    (hrun : _root_.Complexity.run P fuel ⟨q, input⟩ = some (true, output))
    (hi : input.Equivalent actual) (ho : output.read ≠ .blank)
    (hspace : trimmedSpan input + 2 * fuel ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, output.Equivalent t → HaltsWithinSpace N budget spaceBound next t post) :
    HaltsWithinSpace N (fuel + budget) spaceBound (rename q) actual post := by
  obtain ⟨actualOutput, hr, he⟩ :=
    _root_.Complexity.run_some_of_equivalent P fuel q input actual hi true output hrun
  obtain ⟨nextTime, result, ht, hn, hns, hp⟩ := hnext actualOutput he
  have hne : actualOutput.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← he.read]
    exact ho
  have hcont := _root_.Complexity.StackCompiler.run_continue P N rename next hcode fuel
    ⟨q, actual⟩ actualOutput hr hne nextTime result hn
  have hws := runWorkSpace_continue P N rename next hcode fuel ⟨q, actual⟩ actualOutput
    hr hne nextTime result hn
  have hmacro_ws : runWorkSpace P fuel ⟨q, actual⟩ ≤ spaceBound := by
    calc runWorkSpace P fuel ⟨q, actual⟩
        ≤ trimmedSpan actual + 2 * fuel := runWorkSpace_le P fuel ⟨q, actual⟩
      _ = trimmedSpan input + 2 * fuel := by rw [trimmedSpan_eq_of_equivalent hi]
      _ ≤ spaceBound := hspace
  refine ⟨fuel + nextTime, result, by omega, hcont, ?_, hp⟩
  rw [hws]
  exact max_le hmacro_ws hns

private theorem trimmedSpan_regionTape (before : List (List Bool))
    (right : List _root_.Complexity.Symbol)
    (hr : ∀ a ∈ right, a ≠ .blank) :
    trimmedSpan (regionTape before right) = (stackPrefix before).length + 1 + right.length := by
  rw [regionTape, trimmedSpan_eq_trimBlanks, trimBlanks_singleton_blank]
  have hnb : ∀ a ∈ stackPrefix before ++ .sep :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact stackPrefix_nonblank before a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact hr a ha
  rw [trimBlanks_of_nonblank _ hnb]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem trimmedSpan_seekedTape (before : List (List Bool))
    (right : List _root_.Complexity.Symbol)
    (hr : ∀ a ∈ right, a ≠ .blank) :
    trimmedSpan (seekedTape before right) = (stackPrefix before).length + 1 + right.length := by
  rw [seekedTape, trimmedSpan_eq_trimBlanks]
  have hleft : trimBlanks (.sep :: ((stackPrefix before).reverse ++ [.blank])) =
      .sep :: (stackPrefix before).reverse := by
    unfold trimBlanks
    simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_nil,
      List.singleton_append, List.append_assoc, List.nil_append, List.cons_append,
      List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
    have hnb : ∀ a ∈ stackPrefix before ++ [.sep], a ≠ .blank := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact stackPrefix_nonblank before a ha
      · simp at ha; subst ha; simp
    rw [dropWhile_blank_of_nonblank _ hnb]
    simp [List.reverse_append]
  rw [hleft, trimBlanks_of_nonblank right hr]
  simp only [List.length_cons, List.length_reverse]

private theorem controller_push_space (M : _root_.Complexity.StackMachine.Machine)
    (q next : Fin (M.states + 1)) (k : Fin (M.stacks + 1)) (b : Bool)
    (hc : M.code q = .push k b next) (before : List (List Bool)) (hk : before.length = k.val)
    (right : List _root_.Complexity.Symbol) (hr : ∀ a ∈ right, a ≠ .blank) (hne : right ≠ [])
    (actual : _root_.Complexity.Tape) (hi : (regionTape before right).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + right.length +
      2 * (2 * ((stackPrefix before).length + 1 + right.length) + 6) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (.bit b :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithinSpace (compiledController M)
      ((2 * ((stackPrefix before).length + 1 + right.length) + 6 + budget) + 1)
      spaceBound ((controlEncoding M).encode (.main q)) actual post := by
  have hcap : before.length ≤ M.stacks := by have := k.isLt; omega
  have hpush := push_register_run_general M.stacks before hcap b right hr hne
  have hrun : _root_.Complexity.run (pushMachine M.stacks b)
      (2 * ((stackPrefix before).length + 1 + right.length) + 6)
      ⟨pushStart M k b, regionTape before right⟩ =
      some (true, regionTape before (.bit b :: right)) := by
    simpa only [pushStart, hk, regionTape] using hpush
  have htrim_in : trimmedSpan (regionTape before right) =
      (stackPrefix before).length + 1 + right.length := trimmedSpan_regionTape before right hr
  have htrim_actual : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi, htrim_in]
    omega
  have hmacro := macro_continue_equivalent_space (pushMachine M.stacks b) (compiledController M)
    (fun phase => (controlEncoding M).encode (.push next b phase))
    ((controlEncoding M).encode (.main next)) (push_code M next b)
    (2 * ((stackPrefix before).length + 1 + right.length) + 6) budget spaceBound
    (pushStart M k b) (regionTape before right) (regionTape before (.bit b :: right)) actual
    hrun hi (by simp) (by rw [htrim_in]; exact hspace) post hnext
  have hneActual : actual.right ≠ [] := by
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    simp
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [_root_.Complexity.Tape.move] using write_read_of_nonempty actual hneActual
  apply HaltsWithinSpace.step (main_code_push M q next k b hc actual.read) htrim_actual
  rw [hw]
  exact hmacro

private theorem controller_goto_space (M : _root_.Complexity.StackMachine.Machine)
    (q next : Fin (M.states + 1)) (hc : M.code q = .goto next)
    (t : _root_.Complexity.Tape) (ht : t.read ≠ .blank) (budget spaceBound : ℕ)
    (htrim : trimmedSpan t ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hn : HaltsWithinSpace (compiledController M) budget spaceBound
      ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithinSpace (compiledController M) (budget + 1) spaceBound
      ((controlEncoding M).encode (.main q)) t post := by
  have hcode := main_code M q t.read
  rw [hc] at hcode
  apply HaltsWithinSpace.step hcode htrim
  have hw := write_read_of_nonempty t (right_nonempty_of_read_ne_blank t ht)
  simpa only [_root_.Complexity.Tape.move, hw] using hn

private theorem controller_halt_space (M : _root_.Complexity.StackMachine.Machine)
    (q : Fin (M.states + 1)) (b : Bool) (hc : M.code q = .halt b)
    (canonical actual : _root_.Complexity.Tape) (hi : canonical.Equivalent actual)
    (ht : canonical.read ≠ .blank) (spaceBound : ℕ)
    (hspace : trimmedSpan canonical + 2 ≤ spaceBound) :
    HaltsWithinSpace (compiledController M) 2 spaceBound
      ((controlEncoding M).encode (.main q)) actual
      (fun result => result.1 = b ∧ (canonical.move .right).Equivalent result.2) := by
  have hcode := main_code M q actual.read
  rw [hc] at hcode
  have hw : actual.write actual.read = actual := by
    apply write_read_of_nonempty
    apply right_nonempty_of_read_ne_blank
    rw [← hi.read]
    exact ht
  have htrim1 : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi]
    omega
  have htrim2 : trimmedSpan (actual.move .right) ≤ spaceBound := by
    have h1 := trimmedSpan_move_write_le actual.read .right actual
    rw [hw, ← trimmedSpan_eq_of_equivalent hi] at h1
    omega
  apply HaltsWithinSpace.step hcode htrim1
  rw [hw]
  refine ⟨1, (b, actual.move .right), by omega, ?_, ?_, rfl, hi.move .right⟩
  · simp only [_root_.Complexity.run, finish_code]
  · simp only [runWorkSpace, finish_code]
    exact htrim2

private theorem controller_rewind_space (M : _root_.Complexity.StackMachine.Machine)
    (next : Fin (M.states + 1)) (before : List (List Bool))
    (head : _root_.Complexity.Symbol) (right : List _root_.Complexity.Symbol)
    (hh : head ≠ .blank) (hr : ∀ a ∈ right, a ≠ .blank) (actual : _root_.Complexity.Tape)
    (hi : (seekedTape before (head :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main next)) t post) :
    HaltsWithinSpace (compiledController M) ((stackPrefix before).length + 4 + budget)
      spaceBound ((controlEncoding M).encode (.rewind next 0)) actual post := by
  have hnb : ∀ a ∈ head :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh
    · exact hr a ha
  have htrim_in : trimmedSpan (seekedTape before (head :: right)) =
      (stackPrefix before).length + 1 + (1 + right.length) := by
    have h := trimmedSpan_seekedTape before (head :: right) hnb
    simp only [List.length_cons] at h
    omega
  exact macro_continue_equivalent_space rewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.rewind next phase))
    ((controlEncoding M).encode (.main next)) (rewind_code M next)
    ((stackPrefix before).length + 4) budget spaceBound 0
    (seekedTape before (head :: right)) (regionTape before (head :: right)) actual
    (rewind_register_run before head right hh) hi (by simp)
    (by rw [htrim_in]; exact hspace) post hnext

private theorem controller_inspect_peek_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .peek k e z o) (before : List (List Bool))
    (head : _root_.Complexity.Symbol) (right : List _root_.Complexity.Symbol)
    (hh : head ≠ .blank) (hr : ∀ a ∈ right, a ≠ .blank) (actual : _root_.Complexity.Tape)
    (hi : (seekedTape before (head :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithinSpace (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      spaceBound ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = head := hi.read.symm
  have hcode := inspect_code_peek M q e z o k hc actual.read (by simpa [hread] using hh)
  rw [hread] at hcode
  have hw : (actual.write head).move .stay = actual := by
    rw [← hread]
    simpa [_root_.Complexity.Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simpa [hread] using hh))
  have hnb : ∀ a ∈ head :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh
    · exact hr a ha
  have htrim_actual : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi, trimmedSpan_seekedTape before (head :: right) hnb]
    simp only [List.length_cons] at hspace ⊢
    omega
  apply HaltsWithinSpace.step (by simpa only [hread] using hcode) htrim_actual
  rw [hw]
  exact controller_rewind_space M (readBranch head e z o) before head right hh hr actual hi
    budget spaceBound hspace post hnext

private theorem controller_seek_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o ∨ M.code q = .peek k e z o)
    (before : List (List Bool)) (hk : before.length = k.val)
    (head : _root_.Complexity.Symbol) (right : List _root_.Complexity.Symbol)
    (hh : head ≠ .blank) (hr : ∀ a ∈ right, a ≠ .blank) (actual : _root_.Complexity.Tape)
    (hi : (regionTape before (head :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 2) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (seekedTape before (head :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.inspect q)) t post) :
    HaltsWithinSpace (compiledController M) (((stackPrefix before).length + 2 + budget) + 1)
      spaceBound ((controlEncoding M).encode (.main q)) actual post := by
  have hb : before.length + 1 < M.stacks + 1 + 1 := by have := k.isLt; omega
  have hs := seek_run M.stacks before hb [.blank] (head :: right)
  have hs' : _root_.Complexity.run (seekMachine M.stacks) ((stackPrefix before).length + 2)
      ⟨⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩,
        regionTape before (head :: right)⟩ =
      some (true, seekedTape before (head :: right)) := by
    simpa only [regionTape, seekedTape, hk] using hs
  have hnb : ∀ a ∈ head :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hh
    · exact hr a ha
  have htrim_in : trimmedSpan (regionTape before (head :: right)) =
      (stackPrefix before).length + 1 + (1 + right.length) := by
    have h := trimmedSpan_regionTape before (head :: right) hnb
    simp only [List.length_cons] at h
    omega
  have htrim_actual : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi, htrim_in]
    omega
  have hmacro := macro_continue_equivalent_space (seekMachine M.stacks) (compiledController M)
    (fun phase => (controlEncoding M).encode (.seek q phase))
    ((controlEncoding M).encode (.inspect q)) (seek_code M q)
    ((stackPrefix before).length + 2) budget spaceBound
    ⟨k.val + 1, by change k.val + 1 < M.stacks + 1 + 1; have := k.isLt; omega⟩
    (regionTape before (head :: right)) (seekedTape before (head :: right)) actual
    hs' hi hh (by rw [htrim_in]; exact hspace) post hnext
  have hcode : (compiledController M).code ((controlEncoding M).encode (.main q)) actual.read =
      .step actual.read .stay ((controlEncoding M).encode (.seek q
        ⟨k.val + 1, by have := k.isLt; omega⟩)) := by
    have h := main_code M q actual.read
    rcases hc with hc | hc <;> rw [hc] at h <;> exact h
  have hw : (actual.write actual.read).move .stay = actual := by
    simpa [_root_.Complexity.Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by rw [← hi.read]; simp))
  apply HaltsWithinSpace.step hcode htrim_actual
  rw [hw]
  exact hmacro

private theorem controller_inspect_pop_empty_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool))
    (right : List _root_.Complexity.Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : _root_.Complexity.Tape)
    (hi : (seekedTape before (.sep :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (.sep :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithinSpace (compiledController M) (((stackPrefix before).length + 4 + budget) + 1)
      spaceBound ((controlEncoding M).encode (.inspect q)) actual post := by
  have hread : actual.read = .sep := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write .sep).move .stay = actual := by
    rw [← hread]
    simpa [_root_.Complexity.Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step .sep .stay ((controlEncoding M).encode (.rewind e 0)) := by
    rw [hread]
    exact hcode
  have hnb : ∀ a ∈ _root_.Complexity.Symbol.sep :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact hr a ha
  have htrim_actual : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi, trimmedSpan_seekedTape before (.sep :: right) hnb]
    simp only [List.length_cons] at hspace ⊢
    omega
  apply HaltsWithinSpace.step hcode' htrim_actual
  rw [hw]
  exact controller_rewind_space M e before .sep right (by simp) hr actual hi
    budget spaceBound hspace post hnext

private theorem controller_inspect_pop_bit_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool))
    (bit : Bool) (right : List _root_.Complexity.Symbol)
    (hr : ∀ a ∈ right, a ≠ .blank) (actual : _root_.Complexity.Tape)
    (hi : (seekedTape before (.bit bit :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4 * right.length + 9) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before right).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithinSpace (compiledController M)
      (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1)
      spaceBound ((controlEncoding M).encode (.inspect q)) actual post := by
  have hpop := pop_register_run before bit right hr
  have hpop' : _root_.Complexity.run deleteRewindMachine
      ((stackPrefix before).length + 4 * right.length + 9)
      ⟨deleteRewindMachine.start, seekedTape before (.bit bit :: right)⟩ =
      some (true, regionTape before (right ++ [.blank, .blank])) := hpop
  have hpad : (regionTape before (right ++ [.blank, .blank])).Equivalent
      (regionTape before right) := by
    refine ⟨_root_.Complexity.BlankEq.refl _, ?_⟩
    simpa [regionTape, List.append_assoc] using
      _root_.Complexity.BlankEq.append_blanks (stackPrefix before ++ .sep :: right) 2
  have hnb : ∀ a ∈ _root_.Complexity.Symbol.bit bit :: right, a ≠ .blank := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · exact hr a ha
  have htrim_in : trimmedSpan (seekedTape before (.bit bit :: right)) =
      (stackPrefix before).length + 1 + (1 + right.length) := by
    have h := trimmedSpan_seekedTape before (.bit bit :: right) hnb
    simp only [List.length_cons] at h
    omega
  have htrim_actual : trimmedSpan actual ≤ spaceBound := by
    rw [← trimmedSpan_eq_of_equivalent hi, htrim_in]
    omega
  have hmacro := macro_continue_equivalent_space deleteRewindMachine (compiledController M)
    (fun phase => (controlEncoding M).encode (.delete (if bit then o else z) phase))
    ((controlEncoding M).encode (.main (if bit then o else z))) (delete_code M _)
    ((stackPrefix before).length + 4 * right.length + 9) budget spaceBound
    deleteRewindMachine.start (seekedTape before (.bit bit :: right))
    (regionTape before (right ++ [.blank, .blank])) actual
    hpop' hi (by simp) (by rw [htrim_in]; exact hspace) post
    (fun t ht => hnext t (hpad.symm.trans ht))
  have hread : actual.read = .bit bit := hi.read.symm
  have hcode := inspect_code_pop M q e z o k hc actual.read
  rw [hread] at hcode
  have hw : (actual.write (.bit bit)).move .stay = actual := by
    rw [← hread]
    simpa [_root_.Complexity.Tape.move] using write_read_of_nonempty actual
      (right_nonempty_of_read_ne_blank actual (by simp [hread]))
  have hcode' : (compiledController M).code ((controlEncoding M).encode (.inspect q)) actual.read =
      .step (.bit bit) .stay
        ((controlEncoding M).encode (.delete (if bit then o else z) deleteRewindMachine.start)) := by
    rw [hread]
    exact hcode
  apply HaltsWithinSpace.step hcode' htrim_actual
  rw [hw]
  exact hmacro

private theorem controller_peek_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .peek k e z o) (before : List (List Bool)) (hk : before.length = k.val)
    (head : _root_.Complexity.Symbol) (right : List _root_.Complexity.Symbol)
    (hh : head ≠ .blank) (hr : ∀ a ∈ right, a ≠ .blank) (actual : _root_.Complexity.Tape)
    (hi : (regionTape before (head :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (head :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main (readBranch head e z o))) t post) :
    HaltsWithinSpace (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      spaceBound ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek_space M q e z o k (Or.inr hc) before hk head right hh hr actual hi
    (((stackPrefix before).length + 4 + budget) + 1) spaceBound (by omega) post
    (fun t ht => controller_inspect_peek_space M q e z o k hc before head right hh hr t ht
      budget spaceBound hspace post hnext)
  exact h.mono (by omega)

private theorem controller_pop_empty_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool)) (hk : before.length = k.val)
    (right : List _root_.Complexity.Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : _root_.Complexity.Tape)
    (hi : (regionTape before (.sep :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before (.sep :: right)).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main e)) t post) :
    HaltsWithinSpace (compiledController M) (2 * (stackPrefix before).length + 8 + budget)
      spaceBound ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek_space M q e z o k (Or.inl hc) before hk .sep right (by simp) hr
    actual hi (((stackPrefix before).length + 4 + budget) + 1) spaceBound (by omega) post
    (fun t ht => controller_inspect_pop_empty_space M q e z o k hc before right hr t ht
      budget spaceBound hspace post hnext)
  exact h.mono (by omega)

private theorem controller_pop_bit_space (M : _root_.Complexity.StackMachine.Machine)
    (q e z o : Fin (M.states + 1)) (k : Fin (M.stacks + 1))
    (hc : M.code q = .pop k e z o) (before : List (List Bool)) (hk : before.length = k.val)
    (bit : Bool) (right : List _root_.Complexity.Symbol) (hr : ∀ a ∈ right, a ≠ .blank)
    (actual : _root_.Complexity.Tape)
    (hi : (regionTape before (.bit bit :: right)).Equivalent actual)
    (budget spaceBound : ℕ)
    (hspace : (stackPrefix before).length + 1 + (1 + right.length) +
      2 * ((stackPrefix before).length + 4 * right.length + 9) ≤ spaceBound)
    (post : Bool × _root_.Complexity.Tape → Prop)
    (hnext : ∀ t, (regionTape before right).Equivalent t →
      HaltsWithinSpace (compiledController M) budget spaceBound
        ((controlEncoding M).encode (.main (if bit then o else z))) t post) :
    HaltsWithinSpace (compiledController M)
      (2 * (stackPrefix before).length + 4 * right.length + 13 + budget)
      spaceBound ((controlEncoding M).encode (.main q)) actual post := by
  have h := controller_seek_space M q e z o k (Or.inl hc) before hk (.bit bit) right (by simp) hr
    actual hi (((stackPrefix before).length + 4 * right.length + 9 + budget) + 1) spaceBound
    (by omega) post
    (fun t ht => controller_inspect_pop_bit_space M q e z o k hc before bit right hr t ht
      budget spaceBound hspace post hnext)
  exact h.mono (by omega)

/-- Per-stack-step register-width cap along a `fuel`-step run of stack machine `S`. -/
def StackRunCap (S : _root_.Complexity.StackMachine.Machine) :
    ℕ → _root_.Complexity.StackMachine.Config S → ℕ → Prop
  | 0, _, _ => True
  | fuel + 1, c, cap =>
    (∀ k, (c.registers k).length ≤ cap) ∧
    match S.code c.state with
    | .halt _ => True
    | .goto q => StackRunCap S fuel ⟨q, c.registers⟩ cap
    | .push k b q =>
      StackRunCap S fuel
        ⟨q, _root_.Complexity.StackMachine.set c.registers k (b :: c.registers k)⟩ cap
    | .pop k e z o =>
      StackRunCap S fuel
        ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o,
          _root_.Complexity.StackMachine.set c.registers k (c.registers k).tail⟩ cap
    | .peek k e z o =>
      StackRunCap S fuel
        ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o, c.registers⟩ cap

/-- Helper to derive `StackRunCap` from an inductive configuration invariant bounded by `cap`. -/
theorem stackRunCap_of_invariant (S : _root_.Complexity.StackMachine.Machine)
    (Inv : _root_.Complexity.StackMachine.Config S → Prop) (cap : ℕ)
    (hcap : ∀ c, Inv c → ∀ k, (c.registers k).length ≤ cap)
    (hstep : ∀ c, Inv c → match S.code c.state with
      | .halt _ => True
      | .goto q => Inv ⟨q, c.registers⟩
      | .push k b q => Inv ⟨q, _root_.Complexity.StackMachine.set c.registers k (b :: c.registers k)⟩
      | .pop k e z o => Inv ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o,
          _root_.Complexity.StackMachine.set c.registers k (c.registers k).tail⟩
      | .peek k e z o => Inv ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o,
          c.registers⟩)
    (fuel : ℕ) (c : _root_.Complexity.StackMachine.Config S) (hc : Inv c) :
    StackRunCap S fuel c cap := by
  induction fuel generalizing c with
  | zero => trivial
  | succ fuel ih =>
    refine ⟨hcap c hc, ?_⟩
    have hs := hstep c hc
    cases hcs : S.code c.state <;> simp only [hcs] at hs ⊢ <;> exact ih _ hs

/-- Working-space bound for a single stack-machine macro at register cap `cap`. -/
def macroSpaceBudget (S : _root_.Complexity.StackMachine.Machine) (cap : ℕ) : ℕ :=
  9 * ((S.stacks + 1) * (cap + 1) + 1) + 26

/-- Register-bounded simulation of `compiledController S`, proving both time `fuel * instructionBudget S cap`
and **fuel-independent** working space `macroSpaceBudget S cap`. -/
theorem controller_simulates_bounded (S : _root_.Complexity.StackMachine.Machine) (fuel : ℕ)
    (c : _root_.Complexity.StackMachine.Config S)
    (result : Bool × _root_.Complexity.StackMachine.Registers S.stacks)
    (hrun : _root_.Complexity.StackMachine.run S fuel c = some result) (cap : ℕ)
    (hcap : StackRunCap S fuel c cap) (actual : _root_.Complexity.Tape)
    (hi : (homeTape c.registers).Equivalent actual) :
    HaltsWithinSpace (compiledController S) (fuel * instructionBudget S cap)
      (macroSpaceBudget S cap) ((controlEncoding S).encode (.main c.state))
      actual (OutputMatches result) := by
  induction fuel generalizing c actual with
  | zero => simp [_root_.Complexity.StackMachine.run] at hrun
  | succ fuel ih =>
    obtain ⟨hreg, hnextCap⟩ := hcap
    have hlength : (encodeRegisters c.registers).length ≤ (S.stacks + 1) * (cap + 1) + 1 :=
      encodeRegisters_length_le c.registers cap hreg
    have htrim_home : trimmedSpan (homeTape c.registers) = (encodeRegisters c.registers).length := by
      rw [homeTape, trimmedSpan_eq_trimBlanks, trimBlanks_singleton_blank,
        trimBlanks_of_nonblank _ (encodeRegisters_nonblank c.registers)]
      simp
    cases hc : S.code c.state with
    | halt b =>
      have he : (b, c.registers) = result := by
        simpa [_root_.Complexity.StackMachine.run, hc] using hrun
      rw [← he]
      have hh := controller_halt_space S c.state b hc (homeTape c.registers) actual hi
        (by simp) (macroSpaceBudget S cap) (by unfold macroSpaceBudget; omega)
      have hh' := hh.post (fun out hout => show OutputMatches (b, c.registers) out from
        ⟨hout.1, hout.2.output.symm.trans (output_move_right c.registers)⟩)
      apply hh'.mono
      rw [Nat.succ_mul fuel (instructionBudget S cap)]
      unfold instructionBudget
      omega
    | goto next =>
      simp only [_root_.Complexity.StackMachine.run, hc] at hrun
      have hnc : StackRunCap S fuel ⟨next, c.registers⟩ cap := by
        simpa [hc] using hnextCap
      have hn := ih ⟨next, c.registers⟩ hrun hnc actual hi
      have htrim_actual : trimmedSpan actual ≤ macroSpaceBudget S cap := by
        rw [← trimmedSpan_eq_of_equivalent hi, htrim_home]
        unfold macroSpaceBudget
        omega
      have hh := controller_goto_space S c.state next hc actual
        (by rw [← hi.read]; simp) (fuel * instructionBudget S cap) (macroSpaceBudget S cap)
        htrim_actual _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget S cap)]
      unfold instructionBudget
      omega
    | push k b next =>
      simp only [_root_.Complexity.StackMachine.run, hc] at hrun
      have hnc : StackRunCap S fuel
          ⟨next, _root_.Complexity.StackMachine.set c.registers k (b :: c.registers k)⟩ cap := by
        simpa [hc] using hnextCap
      have hsplit := encodeRegisters_split_length c.registers k
      have hin : (regionTape (before c.registers k) (suffix c.registers k)).Equivalent actual := by
        rw [← homeTape_region]
        exact hi
      have hn : ∀ t, (regionTape (before c.registers k)
          (.bit b :: suffix c.registers k)).Equivalent t →
          HaltsWithinSpace (compiledController S) (fuel * instructionBudget S cap)
            (macroSpaceBudget S cap) ((controlEncoding S).encode (.main next))
            t (OutputMatches result) := by
        intro t ht
        apply ih ⟨next, _root_.Complexity.StackMachine.set c.registers k (b :: c.registers k)⟩
          hrun hnc t
        rw [homeTape_set_region]
        simpa only [List.map_cons, List.cons_append, suffix] using ht
      have hh := controller_push_space S c.state next k b hc (before c.registers k)
        (before_length ..) (suffix c.registers k) (suffix_nonblank c.registers k)
        (suffix_ne_nil c.registers k) actual hin (fuel * instructionBudget S cap)
        (macroSpaceBudget S cap) (by unfold macroSpaceBudget; omega) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget S cap)]
      unfold instructionBudget
      omega
    | peek k e z o =>
      simp only [_root_.Complexity.StackMachine.run, hc] at hrun
      have hnc : StackRunCap S fuel
          ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o, c.registers⟩ cap := by
        simpa [hc] using hnextCap
      have hsplit := encodeRegisters_split_length c.registers k
      obtain ⟨head, rest, hs⟩ : ∃ head rest, suffix c.registers k = head :: rest := by
        cases hs : suffix c.registers k with
        | nil => exact False.elim (suffix_ne_nil c.registers k hs)
        | cons a xs => exact ⟨a, xs, rfl⟩
      have hhhead : head ≠ .blank := suffix_nonblank c.registers k head (by simp [hs])
      have hhrest : ∀ a ∈ rest, a ≠ .blank :=
        fun a ha => suffix_nonblank c.registers k a (by simp [hs, ha])
      have hb : readBranch head e z o =
          _root_.Complexity.StackMachine.branch (c.registers k) e z o := by
        simpa [hs] using readBranch_suffix c.registers k e z o
      have hin : (regionTape (before c.registers k) (head :: rest)).Equivalent actual := by
        rw [← hs, ← homeTape_region]
        exact hi
      have hlen_split : (stackPrefix (before c.registers k)).length + 1 + (1 + rest.length) =
          (encodeRegisters c.registers).length := by
        rw [hsplit, hs, List.length_cons]
        omega
      have hn : ∀ t, (regionTape (before c.registers k) (head :: rest)).Equivalent t →
          HaltsWithinSpace (compiledController S) (fuel * instructionBudget S cap)
            (macroSpaceBudget S cap) ((controlEncoding S).encode (.main (readBranch head e z o)))
            t (OutputMatches result) := by
        intro t ht
        rw [hb]
        apply ih ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o, c.registers⟩
          hrun hnc t
        rw [homeTape_region c.registers k, hs]
        exact ht
      have hh := controller_peek_space S c.state e z o k hc (before c.registers k)
        (before_length ..) head rest hhhead hhrest actual hin (fuel * instructionBudget S cap)
        (macroSpaceBudget S cap) (by unfold macroSpaceBudget; omega) _ hn
      apply hh.mono
      rw [Nat.succ_mul fuel (instructionBudget S cap)]
      unfold instructionBudget
      omega
    | pop k e z o =>
      simp only [_root_.Complexity.StackMachine.run, hc] at hrun
      have hnc : StackRunCap S fuel
          ⟨_root_.Complexity.StackMachine.branch (c.registers k) e z o,
            _root_.Complexity.StackMachine.set c.registers k (c.registers k).tail⟩ cap := by
        simpa [hc] using hnextCap
      have hsplit := encodeRegisters_split_length c.registers k
      cases hx : c.registers k with
      | nil =>
        have hset : _root_.Complexity.StackMachine.set c.registers k [] = c.registers := by
          rw [← hx]
          exact set_current c.registers k
        have hr : _root_.Complexity.StackMachine.run S fuel ⟨e, c.registers⟩ = some result := by
          simpa only [hx, _root_.Complexity.StackMachine.branch, List.tail_nil, hset] using hrun
        have hnc' : StackRunCap S fuel ⟨e, c.registers⟩ cap := by
          simpa only [hx, _root_.Complexity.StackMachine.branch, List.tail_nil, hset] using hnc
        obtain ⟨rest, htail⟩ := tail_eq_cons c.registers k
        have hs : suffix c.registers k = .sep :: rest := by
          simp [suffix, hx, htail]
        have hhrest : ∀ a ∈ rest, a ≠ .blank :=
          fun a ha => suffix_nonblank c.registers k a (by simp [hs, ha])
        have hin : (regionTape (before c.registers k) (.sep :: rest)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hlen_split : (stackPrefix (before c.registers k)).length + 1 + (1 + rest.length) =
            (encodeRegisters c.registers).length := by
          rw [hsplit, hs, List.length_cons]
          omega
        have hn : ∀ t, (regionTape (before c.registers k) (.sep :: rest)).Equivalent t →
            HaltsWithinSpace (compiledController S) (fuel * instructionBudget S cap)
              (macroSpaceBudget S cap) ((controlEncoding S).encode (.main e))
              t (OutputMatches result) := by
          intro t ht
          apply ih ⟨e, c.registers⟩ hr hnc' t
          rw [homeTape_region c.registers k, hs]
          exact ht
        have hh := controller_pop_empty_space S c.state e z o k hc (before c.registers k)
          (before_length ..) rest hhrest actual hin (fuel * instructionBudget S cap)
          (macroSpaceBudget S cap) (by unfold macroSpaceBudget; omega) _ hn
        apply hh.mono
        rw [Nat.succ_mul fuel (instructionBudget S cap)]
        unfold instructionBudget
        omega
      | cons b rest =>
        let remaining := rest.map _root_.Complexity.Symbol.bit ++ tail c.registers k
        have hs : suffix c.registers k = .bit b :: remaining := by
          simp only [suffix, hx, List.map_cons, List.cons_append, remaining]
        have hr : _root_.Complexity.StackMachine.run S fuel
            ⟨if b then o else z, _root_.Complexity.StackMachine.set c.registers k rest⟩ =
            some result := by
          cases b <;> simpa only [hx, _root_.Complexity.StackMachine.branch, List.tail_cons,
            Bool.false_eq_true, ↓reduceIte] using hrun
        have hnc' : StackRunCap S fuel
            ⟨if b then o else z, _root_.Complexity.StackMachine.set c.registers k rest⟩ cap := by
          cases b <;> simpa only [hx, _root_.Complexity.StackMachine.branch, List.tail_cons,
            Bool.false_eq_true, ↓reduceIte] using hnc
        have hremaining : ∀ a ∈ remaining, a ≠ .blank := by
          intro a ha
          exact suffix_nonblank c.registers k a (by simp [hs, ha])
        have hin : (regionTape (before c.registers k) (.bit b :: remaining)).Equivalent actual := by
          rw [← hs, ← homeTape_region]
          exact hi
        have hlen_split : (stackPrefix (before c.registers k)).length + 1 + (1 + remaining.length) =
            (encodeRegisters c.registers).length := by
          rw [hsplit, hs, List.length_cons]
          omega
        have hn : ∀ t, (regionTape (before c.registers k) remaining).Equivalent t →
            HaltsWithinSpace (compiledController S) (fuel * instructionBudget S cap)
              (macroSpaceBudget S cap) ((controlEncoding S).encode (.main (if b then o else z)))
              t (OutputMatches result) := by
          intro t ht
          apply ih ⟨if b then o else z, _root_.Complexity.StackMachine.set c.registers k rest⟩
            hr hnc' t
          rw [homeTape_set_region]
          exact ht
        have hh := controller_pop_bit_space S c.state e z o k hc (before c.registers k)
          (before_length ..) b remaining hremaining actual hin (fuel * instructionBudget S cap)
          (macroSpaceBudget S cap) (by unfold macroSpaceBudget; omega) _ hn
        apply hh.mono
        have hslen : (suffix c.registers k).length = remaining.length + 1 := by
          rw [hs]
          rfl
        rw [Nat.succ_mul fuel (instructionBudget S cap)]
        unfold instructionBudget
        omega

/-- Full time-and-space simulation for `StackCompile.compile S` under a register cap `cap`:
working space is `(9 * S.stacks + 44) * (max input.length cap + 1)`, independent of `fuel`. -/
theorem stackCompile_simulate_space (S : _root_.Complexity.StackMachine.Machine)
    (fuel : ℕ) (input : Word)
    (result : Bool × _root_.Complexity.StackMachine.Registers S.stacks)
    (hrun : _root_.Complexity.StackMachine.runInput S fuel input = some result)
    (cap : ℕ)
    (hcap : StackRunCap S fuel (_root_.Complexity.StackMachine.initial S input) cap) :
    ∃ time tape,
      time ≤ _root_.Complexity.StackInit.initBudget S.stacks input.length +
        fuel * instructionBudget S cap ∧
      _root_.Complexity.runInput (_root_.Complexity.StackCompile.compile S) time input =
        some (result.1, tape) ∧
      tape.output = result.2 0 ∧
      runInputWorkSpace (_root_.Complexity.StackCompile.compile S) time input ≤
        (9 * S.stacks + 44) * (max input.length cap + 1) := by
  have hi : (homeTape (_root_.Complexity.StackMachine.initial S input).registers).Equivalent
      (_root_.Complexity.StackInit.initialTape S.stacks input) := by
    rw [homeTape_initial]
    exact _root_.Complexity.Tape.Equivalent.refl _
  obtain ⟨time, ⟨decision, tape⟩, ht, hr, hws, hp⟩ :=
    controller_simulates_bounded S fuel (_root_.Complexity.StackMachine.initial S input)
      result hrun cap hcap (_root_.Complexity.StackInit.initialTape S.stacks input) hi
  have hb : decision = result.1 := hp.1
  subst decision
  have hseq := sequence_run (_root_.Complexity.StackInit.initMachine S.stacks)
    (compiledController S)
    (_root_.Complexity.StackInit.initBudget S.stacks input.length) time
    (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input)
    (_root_.Complexity.StackInit.initialTape S.stacks input) (result.1, tape)
    (_root_.Complexity.StackInit.initMachine_run S.stacks input)
    (by simp [_root_.Complexity.StackInit.initialTape]) hr
  have hws_seq := runWorkSpace_sequence (_root_.Complexity.StackInit.initMachine S.stacks)
    (compiledController S)
    (_root_.Complexity.StackInit.initBudget S.stacks input.length) time
    (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input)
    (_root_.Complexity.StackInit.initialTape S.stacks input) (result.1, tape)
    (_root_.Complexity.StackInit.initMachine_run S.stacks input)
    (by simp [_root_.Complexity.StackInit.initialTape]) hr
  have hinit_ws :
      runWorkSpace (_root_.Complexity.StackInit.initMachine S.stacks)
        (_root_.Complexity.StackInit.initBudget S.stacks input.length)
        (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input) ≤
      5 * input.length + 4 * S.stacks + 18 := by
    have hle := runWorkSpace_le (_root_.Complexity.StackInit.initMachine S.stacks)
      (_root_.Complexity.StackInit.initBudget S.stacks input.length)
      (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input)
    have hspan : trimmedSpan (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input).tape =
        input.length := by
      simpa [_root_.Complexity.initial] using trimmedSpan_ofInput input
    rw [hspan] at hle
    unfold _root_.Complexity.StackInit.initBudget at hle ⊢
    omega
  have hinit_bound : 5 * input.length + 4 * S.stacks + 18 ≤
      (9 * S.stacks + 44) * (max input.length cap + 1) := by
    have hmax : input.length ≤ max input.length cap := le_max_left _ _
    have h1 : 5 * input.length + 4 * S.stacks + 18 ≤
        5 * (max input.length cap + 1) + (4 * S.stacks + 18) * (max input.length cap + 1) := by
      have hpos : 1 ≤ max input.length cap + 1 := by omega
      have := Nat.mul_le_mul_left (4 * S.stacks + 18) hpos
      omega
    have h2 : 5 * (max input.length cap + 1) + (4 * S.stacks + 18) * (max input.length cap + 1) =
        (4 * S.stacks + 23) * (max input.length cap + 1) := by ring
    have h3 : (4 * S.stacks + 23) * (max input.length cap + 1) ≤
        (9 * S.stacks + 44) * (max input.length cap + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hctrl_bound : macroSpaceBudget S cap ≤
      (9 * S.stacks + 44) * (max input.length cap + 1) := by
    have hmax : cap + 1 ≤ max input.length cap + 1 := Nat.add_le_add_right (le_max_right _ _) 1
    have hpos : 1 ≤ max input.length cap + 1 := by omega
    unfold macroSpaceBudget
    calc 9 * ((S.stacks + 1) * (cap + 1) + 1) + 26
        = 9 * (S.stacks + 1) * (cap + 1) + 35 := by ring
      _ ≤ 9 * (S.stacks + 1) * (max input.length cap + 1) + 35 * (max input.length cap + 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hmax) (Nat.mul_le_mul_left 35 hpos)
      _ = (9 * S.stacks + 44) * (max input.length cap + 1) := by ring
  refine ⟨_root_.Complexity.StackInit.initBudget S.stacks input.length + time, tape,
    Nat.add_le_add_left ht _, hseq, hp.2, ?_⟩
  unfold runInputWorkSpace _root_.Complexity.StackCompile.compile
  have hstart_eq : _root_.Complexity.initial (sequenceMachine (_root_.Complexity.StackInit.initMachine S.stacks) (compiledController S)) input =
      ⟨sequenceLeft (_root_.Complexity.StackInit.initMachine S.stacks) (compiledController S)
        (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input).state,
        (_root_.Complexity.initial (_root_.Complexity.StackInit.initMachine S.stacks) input).tape⟩ :=
    rfl
  have hctrl_start : (compiledController S).start =
      (controlEncoding S).encode (.main (_root_.Complexity.StackMachine.initial S input).state) := rfl
  rw [hstart_eq, hws_seq, hctrl_start]
  exact max_le (hinit_ws.trans hinit_bound) (hws.trans hctrl_bound)

/-- Alias for `stackCompile_simulate_space`: physical workspace bound for `StackCompile.compile`. -/
theorem stackCompile_workSpace_le (S : _root_.Complexity.StackMachine.Machine)
    (fuel : ℕ) (input : Word)
    (result : Bool × _root_.Complexity.StackMachine.Registers S.stacks)
    (hrun : _root_.Complexity.StackMachine.runInput S fuel input = some result)
    (cap : ℕ)
    (hcap : StackRunCap S fuel (_root_.Complexity.StackMachine.initial S input) cap) :
    ∃ time tape,
      time ≤ _root_.Complexity.StackInit.initBudget S.stacks input.length +
        fuel * instructionBudget S cap ∧
      _root_.Complexity.runInput (_root_.Complexity.StackCompile.compile S) time input =
        some (result.1, tape) ∧
      tape.output = result.2 0 ∧
      runInputWorkSpace (_root_.Complexity.StackCompile.compile S) time input ≤
        (9 * S.stacks + 44) * (max input.length cap + 1) :=
  stackCompile_simulate_space S fuel input result hrun cap hcap

end StackSpace

/-! ## 3. Injective Serialization of `Machine`, `Polynomial ℕ`, and `TMProgram` -/

/-- Injective encoding of a list of natural numbers into `ℕ`. -/
def listToNat : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.pair (a + 1) (listToNat as) + 1

theorem listToNat_inj : Function.Injective listToNat := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [listToNat] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listToNat] at h
    | cons y ys =>
      simp only [listToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      obtain ⟨hx, hxs⟩ := h
      have hxy : x = y := by omega
      rw [hxy, ih hxs]

/-- Injective encoding of `Polynomial ℕ` into `ℕ` via its coefficient list. -/
noncomputable def polyToNat (p : Polynomial ℕ) : ℕ :=
  listToNat (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))

theorem polyToNat_inj : Function.Injective polyToNat := by
  intro p q h
  have hlist := listToNat_inj h
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    have hp := congrArg List.length hlist
    simpa using hp
  have hdeg : p.natDegree = q.natDegree := by omega
  ext k
  by_cases hk : k ≤ p.natDegree
  · have h1 : (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))[k]? = some (p.coeff k) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    have h2 : (List.ofFn (fun i : Fin (q.natDegree + 1) => q.coeff i))[k]? = some (q.coeff k) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    have hget : (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))[k]? =
        (List.ofFn (fun i : Fin (q.natDegree + 1) => q.coeff i))[k]? :=
      congrArg (fun l : List ℕ => l[k]?) hlist
    rw [h1, h2, Option.some.injEq] at hget
    exact hget
  · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0, hq0]

/-- Injective encoding of `_root_.Complexity.Symbol` into `ℕ`. -/
def symbolToNat : _root_.Complexity.Symbol → ℕ
  | .blank => 0
  | .bit false => 1
  | .bit true => 2
  | .sep => 3

theorem symbolToNat_inj : Function.Injective symbolToNat := by
  intro a b h
  cases a with
  | blank => cases b with
    | blank => rfl
    | bit v => cases v <;> simp [symbolToNat] at h
    | sep => simp [symbolToNat] at h
  | bit u => cases u <;> cases b with
    | blank => simp [symbolToNat] at h
    | bit v => cases v <;> simp_all [symbolToNat]
    | sep => simp [symbolToNat] at h
  | sep => cases b with
    | blank => simp [symbolToNat] at h
    | bit v => cases v <;> simp [symbolToNat] at h
    | sep => rfl

/-- Injective encoding of `_root_.Complexity.Move` into `ℕ`. -/
def moveToNat : _root_.Complexity.Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

theorem moveToNat_inj : Function.Injective moveToNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [moveToNat]

private theorem bool_ite_inj {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : ℕ) else 0) = (if b₂ then 1 else 0)) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- Injective encoding of `_root_.Complexity.Instruction n` into `ℕ`. -/
def instructionToNat {n : ℕ} : _root_.Complexity.Instruction n → ℕ
  | .halt b => Nat.pair 0 (if b then 1 else 0)
  | .step a d q => Nat.pair 1 (Nat.pair (symbolToNat a) (Nat.pair (moveToNat d) q.val))

theorem instructionToNat_inj {n : ℕ} : Function.Injective (@instructionToNat n) := by
  intro i₁ i₂ h
  cases i₁ with
  | halt b₁ =>
    cases i₂ with
    | halt b₂ =>
      simp only [instructionToNat, Nat.pair_eq_pair, true_and] at h
      rw [bool_ite_inj h]
    | step => simp [instructionToNat, Nat.pair_eq_pair] at h
  | step a₁ d₁ q₁ =>
    cases i₂ with
    | halt => simp [instructionToNat, Nat.pair_eq_pair] at h
    | step a₂ d₂ q₂ =>
      simp only [instructionToNat, Nat.pair_eq_pair, true_and] at h
      rw [symbolToNat_inj h.1, moveToNat_inj h.2.1, Fin.ext h.2.2]

/-- Injective encoding of one transition row `_root_.Complexity.Symbol → Instruction n` into `ℕ`. -/
def rowToNat {n : ℕ} (row : _root_.Complexity.Symbol → _root_.Complexity.Instruction n) : ℕ :=
  Nat.pair (instructionToNat (row .blank))
    (Nat.pair (instructionToNat (row (.bit false)))
      (Nat.pair (instructionToNat (row (.bit true)))
        (instructionToNat (row .sep))))

theorem rowToNat_inj {n : ℕ} : Function.Injective (@rowToNat n) := by
  intro r₁ r₂ h
  simp only [rowToNat, Nat.pair_eq_pair] at h
  funext s
  cases s with
  | blank => exact instructionToNat_inj h.1
  | bit b => cases b with
    | false => exact instructionToNat_inj h.2.1
    | true => exact instructionToNat_inj h.2.2.1
  | sep => exact instructionToNat_inj h.2.2.2

/-- Injective encoding of a physical single-tape Turing machine `_root_.Complexity.Machine` into `ℕ`. -/
def machineToNat (M : _root_.Complexity.Machine) : ℕ :=
  Nat.pair M.states
    (Nat.pair M.start.val
      (listToNat (List.ofFn (fun q : Fin (M.states + 1) => rowToNat (M.code q)))))

theorem machineToNat_inj : Function.Injective machineToNat := by
  intro M₁ M₂ h
  rcases M₁ with ⟨s₁, st₁, c₁⟩
  rcases M₂ with ⟨s₂, st₂, c₂⟩
  simp only [machineToNat, Nat.pair_eq_pair] at h
  obtain ⟨hs, hst, hrows⟩ := h
  subst hs
  have hst' : st₁ = st₂ := Fin.ext hst
  subst hst'
  have hlist := listToNat_inj hrows
  have hc : c₁ = c₂ := by
    funext q
    have hq : (List.ofFn (fun i : Fin (s₁ + 1) => rowToNat (c₁ i)))[q.val]? =
        (List.ofFn (fun i : Fin (s₁ + 1) => rowToNat (c₂ i)))[q.val]? :=
      congrArg (fun l : List ℕ => l[q.val]?) hlist
    have h1 : (List.ofFn (fun i : Fin (s₁ + 1) => rowToNat (c₁ i)))[q.val]? =
        some (rowToNat (c₁ q)) := by
      rw [List.getElem?_eq_getElem (by simp; exact Nat.lt_succ_iff.mp q.isLt), List.getElem_ofFn]
    have h2 : (List.ofFn (fun i : Fin (s₁ + 1) => rowToNat (c₂ i)))[q.val]? =
        some (rowToNat (c₂ q)) := by
      rw [List.getElem?_eq_getElem (by simp; exact Nat.lt_succ_iff.mp q.isLt), List.getElem_ofFn]
    rw [h1, h2, Option.some.injEq] at hq
    exact rowToNat_inj hq
  subst hc
  rfl

/-- Programs for `turingCostModel`: physical single-tape Turing machines closed under
the structural `SLC.Complexity.CostModel` combinators. -/
inductive TMProgram where
  | transducer (M : _root_.Complexity.Machine)
  | decider (M : _root_.Complexity.Machine)
  | idProg
  | constBool (b : Bool)
  | seq (p q : TMProgram)
  | neg (p : TMProgram)
  | projFst
  | mapFst (p : TMProgram)
  | prod (p₁ p₂ : TMProgram)
  | guardPoly (q : Polynomial ℕ) (p : TMProgram)
  | guardExp (q : Polynomial ℕ) (p : TMProgram)

instance : Inhabited TMProgram := ⟨.idProg⟩

/-- Injective encoding of `TMProgram` into `ℕ`. -/
noncomputable def TMProgram.toNat : TMProgram → ℕ
  | .transducer M => Nat.pair 0 (machineToNat M)
  | .decider M => Nat.pair 1 (machineToNat M)
  | .idProg => Nat.pair 2 0
  | .constBool b => Nat.pair 3 (if b then 1 else 0)
  | .seq p q => Nat.pair 4 (Nat.pair p.toNat q.toNat)
  | .neg p => Nat.pair 5 p.toNat
  | .projFst => Nat.pair 6 0
  | .mapFst p => Nat.pair 7 p.toNat
  | .prod p₁ p₂ => Nat.pair 8 (Nat.pair p₁.toNat p₂.toNat)
  | .guardPoly q p => Nat.pair 9 (Nat.pair (polyToNat q) p.toNat)
  | .guardExp q p => Nat.pair 10 (Nat.pair (polyToNat q) p.toNat)

theorem TMProgram.toNat_inj : Function.Injective TMProgram.toNat := by
  intro a
  induction a with
  | transducer M₁ =>
    intro b h
    cases b with
    | transducer M₂ =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [machineToNat_inj h]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | decider M₁ =>
    intro b h
    cases b with
    | decider M₂ =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [machineToNat_inj h]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | idProg => intro b h; cases b <;> simp_all [TMProgram.toNat, Nat.pair_eq_pair]
  | constBool b₁ =>
    intro d h
    cases d with
    | constBool b₂ =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [bool_ite_inj h]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | seq p q ihp ihq =>
    intro d h
    cases d with
    | seq p' q' =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ihp h.1, ihq h.2]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | neg p ih =>
    intro d h
    cases d with
    | neg q =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | projFst => intro d h; cases d <;> simp_all [TMProgram.toNat, Nat.pair_eq_pair]
  | mapFst p ih =>
    intro d h
    cases d with
    | mapFst q =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | prod p₁ p₂ ih₁ ih₂ =>
    intro d h
    cases d with
    | prod q₁ q₂ =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | guardPoly q p ih =>
    intro d h
    cases d with
    | guardPoly q' p' =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [polyToNat_inj h.1, ih h.2]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h
  | guardExp q p ih =>
    intro d h
    cases d with
    | guardExp q' p' =>
      simp only [TMProgram.toNat, Nat.pair_eq_pair, true_and] at h
      rw [polyToNat_inj h.1, ih h.2]
    | _ => simp [TMProgram.toNat, Nat.pair_eq_pair] at h

/-- Injective encoding of `TMProgram` as binary words. -/
noncomputable def encodeTMProgram (p : TMProgram) : Word :=
  unary p.toNat

theorem encodeTMProgram_injective : Function.Injective encodeTMProgram :=
  fun _ _ h => TMProgram.toNat_inj (unary_injective h)

/-! ## 4. Exact Halting Step-Count & Operational Evaluator `TMProgram.eval` -/

/-- Execute `M` from `c` within `fuel` steps, also returning the exact step count to halt. -/
def firstRun (M : _root_.Complexity.Machine) :
    ℕ → _root_.Complexity.Config M → Option (Bool × _root_.Complexity.Tape × ℕ)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt b => some (b, c.tape, 1)
    | .step a d q =>
      match firstRun M fuel ⟨q, (c.tape.write a).move d⟩ with
      | none => none
      | some (b, t, k) => some (b, t, k + 1)

theorem firstRun_mono {M : _root_.Complexity.Machine} {f f' : ℕ}
    {c : _root_.Complexity.Config M} {res : Bool × _root_.Complexity.Tape × ℕ}
    (h : firstRun M f c = some res) (hle : f ≤ f') :
    firstRun M f' c = some res := by
  induction f generalizing f' c res with
  | zero => simp [firstRun] at h
  | succ f ih =>
    obtain ⟨f'', rfl⟩ : ∃ m, f' = m + 1 := by
      cases f' with
      | zero => omega
      | succ m => exact ⟨m, rfl⟩
    simp only [firstRun] at h ⊢
    cases hc : M.code c.state c.tape.read with
    | halt b => simpa [hc] using h
    | step a d q =>
      simp only [hc] at h ⊢
      cases hr : firstRun M f ⟨q, (c.tape.write a).move d⟩ with
      | none => simp [hr] at h
      | some r =>
        simp only [hr] at h
        rw [ih hr (by omega)]
        exact h

theorem firstRun_pos_le {M : _root_.Complexity.Machine} {f : ℕ}
    {c : _root_.Complexity.Config M} {b : Bool} {t : _root_.Complexity.Tape} {k : ℕ}
    (h : firstRun M f c = some (b, t, k)) : 1 ≤ k ∧ k ≤ f := by
  induction f generalizing c k with
  | zero => simp [firstRun] at h
  | succ f ih =>
    simp only [firstRun] at h
    cases hc : M.code c.state c.tape.read with
    | halt b' =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | step a d q =>
      simp only [hc] at h
      cases hr : firstRun M f ⟨q, (c.tape.write a).move d⟩ with
      | none => simp [hr] at h
      | some r =>
        rcases r with ⟨b', t', k'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hk1, hk2⟩ := ih hr
        omega

theorem firstRun_at_steps {M : _root_.Complexity.Machine} {f : ℕ}
    {c : _root_.Complexity.Config M} {b : Bool} {t : _root_.Complexity.Tape} {k : ℕ}
    (h : firstRun M f c = some (b, t, k)) : firstRun M k c = some (b, t, k) := by
  induction f generalizing c k with
  | zero => simp [firstRun] at h
  | succ f ih =>
    simp only [firstRun] at h
    cases hc : M.code c.state c.tape.read with
    | halt b' =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [firstRun, hc]
    | step a d q =>
      simp only [hc] at h
      cases hr : firstRun M f ⟨q, (c.tape.write a).move d⟩ with
      | none => simp [hr] at h
      | some r =>
        rcases r with ⟨b', t', k'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [firstRun, hc, ih hr]

theorem firstRun_of_run {M : _root_.Complexity.Machine} {f : ℕ}
    {c : _root_.Complexity.Config M} {b : Bool} {t : _root_.Complexity.Tape}
    (h : _root_.Complexity.run M f c = some (b, t)) :
    ∃ k, firstRun M f c = some (b, t, k) := by
  induction f generalizing c with
  | zero => simp [_root_.Complexity.run] at h
  | succ f ih =>
    simp only [_root_.Complexity.run] at h
    cases hc : M.code c.state c.tape.read with
    | halt b' =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨1, by simp [firstRun, hc]⟩
    | step a d q =>
      simp only [hc] at h
      obtain ⟨k, hk⟩ := ih h
      exact ⟨k + 1, by simp [firstRun, hc, hk]⟩

theorem run_of_firstRun {M : _root_.Complexity.Machine} {f : ℕ}
    {c : _root_.Complexity.Config M} {b : Bool} {t : _root_.Complexity.Tape} {k : ℕ}
    (h : firstRun M f c = some (b, t, k)) :
    _root_.Complexity.run M f c = some (b, t) := by
  induction f generalizing c k with
  | zero => simp [firstRun] at h
  | succ f ih =>
    simp only [firstRun] at h
    cases hc : M.code c.state c.tape.read with
    | halt b' =>
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [_root_.Complexity.run, hc]
    | step a d q =>
      simp only [hc] at h
      cases hr : firstRun M f ⟨q, (c.tape.write a).move d⟩ with
      | none => simp [hr] at h
      | some r =>
        rcases r with ⟨b', t', k'⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [_root_.Complexity.run, hc, ih hr]

/-- Fuel-indexed big-step evaluator for `TMProgram`, returning `(output, steps, extraWorkSpace)`.
For physical TM leaves, `steps = 2 * k` and `extraWorkSpace = runInputWorkSpace M k x - x.length`,
so `space ≤ steps` and `1 ≤ steps` hold uniformly across all constructors. -/
noncomputable def TMProgram.eval : ℕ → TMProgram → Word → Option (Word × ℕ × ℕ)
  | 0, _, _ => none
  | f + 1, .transducer M, x =>
    match firstRun M (f + 1) (_root_.Complexity.initial M x) with
    | none => none
    | some (b, tape, k) =>
      some (if b then tape.output else [], 2 * k, runInputWorkSpace M k x - x.length)
  | f + 1, .decider M, x =>
    match firstRun M (f + 1) (_root_.Complexity.initial M x) with
    | none => none
    | some (b, _, k) =>
      some (if b then [true] else [], 2 * k, runInputWorkSpace M k x - x.length)
  | _ + 1, .idProg, x => some (x, 1, 0)
  | _ + 1, .constBool b, _ => some (if b then [true] else [], 1, 0)
  | f + 1, .seq p q, x =>
    match TMProgram.eval f p x with
    | none => none
    | some (y, k₁, s₁) =>
      match TMProgram.eval f q y with
      | none => none
      | some (z, k₂, s₂) => some (z, k₁ + k₂ + 1, max s₁ s₂)
  | f + 1, .neg p, x =>
    match TMProgram.eval f p x with
    | none => none
    | some (out, k, s) => some (if out.isEmpty then [true] else [], k + 1, s)
  | _ + 1, .projFst, z => some (fst z, z.length + 1, 1)
  | f + 1, .mapFst p, z =>
    match unpair z with
    | some (x, y) =>
      match TMProgram.eval f p x with
      | none => none
      | some (gx, k, s) => some (pair gx y, k + z.length + 1, s + 1)
    | none => some (z, z.length + 1, 1)
  | f + 1, .prod p₁ p₂, x =>
    match TMProgram.eval f p₁ x with
    | none => none
    | some (y₁, k₁, s₁) =>
      match TMProgram.eval f p₂ x with
      | none => none
      | some (y₂, k₂, s₂) => some (pair y₁ y₂, k₁ + k₂ + x.length + 1, max s₁ s₂ + 1)
  | f + 1, .guardPoly q p, z =>
    match unpair z with
    | some (x, y) =>
      if y.length ≤ q.eval x.length then
        match TMProgram.eval f p z with
        | none => none
        | some (out, k, s) => some (out, k + z.length + 1, max s 1)
      else
        some ([], z.length + 1, 1)
    | none => some ([], z.length + 1, 1)
  | f + 1, .guardExp q p, z =>
    match unpair z with
    | some (x, y) =>
      if y.length ≤ 2 ^ q.eval x.length then
        match TMProgram.eval f p z with
        | none => none
        | some (out, k, s) => some (out, k + 2 ^ q.eval x.length + z.length, max s 1)
      else
        some ([], 2 ^ q.eval (fst z).length + z.length, 1)
    | none => some ([], 2 ^ q.eval (fst z).length + z.length, 1)

@[simp] theorem eval_zero (p : TMProgram) (x : Word) : TMProgram.eval 0 p x = none := rfl

theorem eval_mono : ∀ {f f' : ℕ} {p : TMProgram} {x : Word} {r : Word × ℕ × ℕ},
    TMProgram.eval f p x = some r → f ≤ f' → TMProgram.eval f' p x = some r := by
  intro f
  induction f with
  | zero => intro f' p x r h; simp at h
  | succ f ih =>
    intro f' p x r h hle
    obtain ⟨f'', rfl⟩ : ∃ m, f' = m + 1 := by
      cases f' with
      | zero => omega
      | succ m => exact ⟨m, rfl⟩
    have hle' : f ≤ f'' := by omega
    cases p with
    | transducer M =>
      simp only [TMProgram.eval] at h ⊢
      cases hr : firstRun M (f + 1) (_root_.Complexity.initial M x) with
      | none => simp [hr] at h
      | some res =>
        simp only [hr] at h
        rw [firstRun_mono hr hle]
        exact h
    | decider M =>
      simp only [TMProgram.eval] at h ⊢
      cases hr : firstRun M (f + 1) (_root_.Complexity.initial M x) with
      | none => simp [hr] at h
      | some res =>
        simp only [hr] at h
        rw [firstRun_mono hr hle]
        exact h
    | idProg => simpa [TMProgram.eval] using h
    | constBool b => simpa [TMProgram.eval] using h
    | projFst => simpa [TMProgram.eval] using h
    | seq p q =>
      simp only [TMProgram.eval] at h ⊢
      cases hp : TMProgram.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨y, k₁, s₁⟩
        simp only [hp] at h
        cases hq : TMProgram.eval f q y with
        | none => simp [hq] at h
        | some r₂ =>
          simp only [hq] at h
          simp only [ih hp hle', ih hq hle']
          exact h
    | neg p =>
      simp only [TMProgram.eval] at h ⊢
      cases hp : TMProgram.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        simp only [hp] at h
        simp only [ih hp hle']
        exact h
    | mapFst p =>
      simp only [TMProgram.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, x₂⟩
        simp only [hz] at h ⊢
        cases hp : TMProgram.eval f p x₁ with
        | none => simp [hp] at h
        | some r₁ =>
          simp only [hp] at h
          simp only [ih hp hle']
          exact h
    | prod p₁ p₂ =>
      simp only [TMProgram.eval] at h ⊢
      cases h1 : TMProgram.eval f p₁ x with
      | none => simp [h1] at h
      | some r₁ =>
        simp only [h1] at h
        cases h2 : TMProgram.eval f p₂ x with
        | none => simp [h2] at h
        | some r₂ =>
          simp only [h2] at h
          simp only [ih h1 hle', ih h2 hle']
          exact h
    | guardPoly q p =>
      simp only [TMProgram.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h ⊢
        by_cases hlen : y₁.length ≤ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases hp : TMProgram.eval f p x with
          | none => simp [hp] at h
          | some r₁ =>
            simp only [hp] at h
            simp only [ih hp hle']
            exact h
        · simpa [hlen] using h
    | guardExp q p =>
      simp only [TMProgram.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h ⊢
        by_cases hlen : y₁.length ≤ 2 ^ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases hp : TMProgram.eval f p x with
          | none => simp [hp] at h
          | some r₁ =>
            simp only [hp] at h
            simp only [ih hp hle']
            exact h
        · simpa [hlen] using h

theorem eval_det {f₁ f₂ : ℕ} {p : TMProgram} {x : Word} {r₁ r₂ : Word × ℕ × ℕ}
    (h₁ : TMProgram.eval f₁ p x = some r₁) (h₂ : TMProgram.eval f₂ p x = some r₂) : r₁ = r₂ := by
  have e₁ := eval_mono h₁ (le_max_left f₁ f₂)
  have e₂ := eval_mono h₂ (le_max_right f₁ f₂)
  rw [e₁] at e₂
  exact Option.some.inj e₂

theorem eval_space_le_steps_and_pos :
    ∀ {f : ℕ} {p : TMProgram} {x out : Word} {k s : ℕ},
      TMProgram.eval f p x = some (out, k, s) → s ≤ k ∧ 1 ≤ k := by
  intro f
  induction f with
  | zero => intro p x out k s h; simp at h
  | succ f ih =>
    intro p x out k s h
    cases p with
    | transducer M =>
      simp only [TMProgram.eval] at h
      cases hr : firstRun M (f + 1) (_root_.Complexity.initial M x) with
      | none => simp [hr] at h
      | some res =>
        rcases res with ⟨b, tape, k₀⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hk1, _⟩ := firstRun_pos_le hr
        have hws := runInputWorkSpace_le M k₀ x
        omega
    | decider M =>
      simp only [TMProgram.eval] at h
      cases hr : firstRun M (f + 1) (_root_.Complexity.initial M x) with
      | none => simp [hr] at h
      | some res =>
        rcases res with ⟨b, tape, k₀⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hk1, _⟩ := firstRun_pos_le hr
        have hws := runInputWorkSpace_le M k₀ x
        omega
    | idProg =>
      simp only [TMProgram.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | constBool b =>
      simp only [TMProgram.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | projFst =>
      simp only [TMProgram.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | seq p q =>
      simp only [TMProgram.eval] at h
      cases hp : TMProgram.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨y, k₁, s₁⟩
        simp only [hp] at h
        cases hq : TMProgram.eval f q y with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨z, k₂, s₂⟩
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih hp
          obtain ⟨hs₂, hk₂⟩ := ih hq
          omega
    | neg p =>
      simp only [TMProgram.eval] at h
      cases hp : TMProgram.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs, hk⟩ := ih hp
        omega
    | mapFst p =>
      simp only [TMProgram.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        omega
      | some xy =>
        rcases xy with ⟨x₁, x₂⟩
        simp only [hz] at h
        cases hp : TMProgram.eval f p x₁ with
        | none => simp [hp] at h
        | some r =>
          rcases r with ⟨gx, k₀, s₀⟩
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs, hk⟩ := ih hp
          omega
    | prod p₁ p₂ =>
      simp only [TMProgram.eval] at h
      cases h1 : TMProgram.eval f p₁ x with
      | none => simp [h1] at h
      | some r₁ =>
        rcases r₁ with ⟨y₁, k₁, s₁⟩
        simp only [h1] at h
        cases h2 : TMProgram.eval f p₂ x with
        | none => simp [h2] at h
        | some r₂ =>
          rcases r₂ with ⟨y₂, k₂, s₂⟩
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih h1
          obtain ⟨hs₂, hk₂⟩ := ih h2
          omega
    | guardPoly q p =>
      simp only [TMProgram.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        omega
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : TMProgram.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hs, hk⟩ := ih hp
            omega
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          omega
    | guardExp q p =>
      simp only [TMProgram.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
        omega
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ 2 ^ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : TMProgram.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hs, hk⟩ := ih hp
            have hpow : 1 ≤ 2 ^ q.eval x₁.length := Nat.one_le_two_pow
            omega
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
          omega

theorem eval_space_le_steps {f : ℕ} {p : TMProgram} {x out : Word} {k s : ℕ}
    (h : TMProgram.eval f p x = some (out, k, s)) : s ≤ k :=
  (eval_space_le_steps_and_pos h).1

/-! ## 5. Halting Relations & `turingCostModel : SLC.Complexity.CostModel` -/

/-- `p` halts on `x` with output `out` within `n` steps. -/
def Halts (p : TMProgram) (x _w out : Word) (n : ℕ) : Prop :=
  ∃ f k s, k ≤ n ∧ TMProgram.eval f p x = some (out, k, s)

/-- `p` halts on `x` with output `out` using at most `m` working space. -/
def HaltsSpace (p : TMProgram) (x _w out : Word) (m : ℕ) : Prop :=
  ∃ f k s, s ≤ m ∧ TMProgram.eval f p x = some (out, k, s)

theorem halts_out_unique {p : TMProgram} {x w o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : Halts p x w o₁ n₁) (h₂ : Halts p x w o₂ n₂) : o₁ = o₂ := by
  obtain ⟨f₁, k₁, s₁, -, e₁⟩ := h₁
  obtain ⟨f₂, k₂, s₂, -, e₂⟩ := h₂
  exact congrArg Prod.fst (eval_det e₁ e₂)

theorem haltsSpace_out_unique {p : TMProgram} {x w o₁ o₂ : Word} {s₁ s₂ : ℕ}
    (h₁ : HaltsSpace p x w o₁ s₁) (h₂ : HaltsSpace p x w o₂ s₂) : o₁ = o₂ := by
  obtain ⟨f₁, k₁, sp₁, -, e₁⟩ := h₁
  obtain ⟨f₂, k₂, sp₂, -, e₂⟩ := h₂
  exact congrArg Prod.fst (eval_det e₁ e₂)

theorem halts_mono {p : TMProgram} {x w out : Word} {n n' : ℕ}
    (h : Halts p x w out n) (hn : n ≤ n') : Halts p x w out n' := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  exact ⟨f, k, s, hk.trans hn, hev⟩

theorem haltsSpace_mono {p : TMProgram} {x w out : Word} {s s' : ℕ}
    (h : HaltsSpace p x w out s) (hs : s ≤ s') : HaltsSpace p x w out s' := by
  obtain ⟨f, k, sp, hsp, hev⟩ := h
  exact ⟨f, k, sp, hsp.trans hs, hev⟩

theorem haltsSpace_of_halts {p : TMProgram} {x w out : Word} {n : ℕ}
    (h : Halts p x w out n) : HaltsSpace p x w out (x.length + n) := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  exact ⟨f, k, s, (eval_space_le_steps hev).trans (hk.trans (Nat.le_add_left n x.length)), hev⟩

theorem halts_seq {p q : TMProgram} {x w y z : Word} {n m : ℕ}
    (hp : Halts p x w y n) (hq : ∀ w', Halts q y w' z m) :
    Halts (.seq p q) x w z (n + m + 1) := by
  obtain ⟨f₁, k₁, s₁, hk₁, e₁⟩ := hp
  obtain ⟨f₂, k₂, s₂, hk₂, e₂⟩ := hq []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + 1, max s₁ s₂, by omega, ?_⟩
  simp only [TMProgram.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem haltsSpace_seq {p q : TMProgram} {x w y z : Word} {s₁ s₂ : ℕ}
    (hp : HaltsSpace p x w y s₁) (hq : ∀ w', HaltsSpace q y w' z s₂) :
    HaltsSpace (.seq p q) x w z (max s₁ s₂ + 0) := by
  obtain ⟨f₁, k₁, sp₁, hs₁, e₁⟩ := hp
  obtain ⟨f₂, k₂, sp₂, hs₂, e₂⟩ := hq []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + 1, max sp₁ sp₂, by omega, ?_⟩
  simp only [TMProgram.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem halts_idProgram (x w : Word) : Halts .idProg x w x 1 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem haltsSpace_idProgram (x w : Word) : HaltsSpace .idProg x w x (x.length + 0) :=
  ⟨1, 1, 0, Nat.zero_le _, rfl⟩

theorem halts_constProgram (b : Bool) (x w : Word) :
    Halts (.constBool b) x w (if b then [true] else []) 1 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem haltsSpace_constProgram (b : Bool) (x w : Word) :
    HaltsSpace (.constBool b) x w (if b then [true] else []) 0 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem halts_negProgram {p : TMProgram} {x w out : Word} {n : ℕ}
    (h : Halts p x w out n) :
    Halts (.neg p) x w (if out.isEmpty then [true] else []) (n + 1) := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  refine ⟨f + 1, k + 1, s, by omega, ?_⟩
  simp only [TMProgram.eval, hev]

theorem haltsSpace_negProgram {p : TMProgram} {x w out : Word} {s : ℕ}
    (h : HaltsSpace p x w out s) :
    HaltsSpace (.neg p) x w (if out.isEmpty then [true] else []) (s + 0) := by
  obtain ⟨f, k, sp, hsp, hev⟩ := h
  refine ⟨f + 1, k + 1, sp, by omega, ?_⟩
  simp only [TMProgram.eval, hev]

theorem halts_projFst (z w : Word) : Halts .projFst z w (fst z) (z.length + 1) :=
  ⟨1, z.length + 1, 1, le_rfl, rfl⟩

theorem halts_mapFst {p : TMProgram} {g : Word → Word} {t : ℕ → ℕ} {z w : Word}
    (hp : ∀ x w', Halts p x w' (g x) (t x.length)) (ht : PolyTime t) :
    Halts (.mapFst p) z w (mapFstWord g z) (t z.length + z.length + 1) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, z.length + 1, 1, by omega, ?_⟩
    simp [TMProgram.eval, hz, mapFstWord]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hzx : z = pair x y := pair_of_unpair hz
    have hlen : x.length ≤ z.length := by
      rw [hzx, length_pair]
      omega
    obtain ⟨f, k, s, hk, hev⟩ := hp x []
    have hk' : k ≤ t z.length := hk.trans (ht.mono hlen)
    refine ⟨f + 1, k + z.length + 1, s + 1, by omega, ?_⟩
    simp [TMProgram.eval, hz, hev, mapFstWord]

theorem halts_prodProgram {p₁ p₂ : TMProgram} {x w y₁ y₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : ∀ w₁, Halts p₁ x w₁ y₁ n₁) (h₂ : ∀ w₂, Halts p₂ x w₂ y₂ n₂) :
    Halts (.prod p₁ p₂) x w (pair y₁ y₂) (n₁ + n₂ + x.length + 1) := by
  obtain ⟨f₁, k₁, s₁, hk₁, e₁⟩ := h₁ []
  obtain ⟨f₂, k₂, s₂, hk₂, e₂⟩ := h₂ []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + x.length + 1, max s₁ s₂ + 1, by omega, ?_⟩
  simp only [TMProgram.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem halts_guardWitnessPoly_ok {q : Polynomial ℕ} {p : TMProgram} {x y w out : Word} {n : ℕ}
    (hy : y.length ≤ q.eval x.length) (hp : Halts p (pair x y) w out n) :
    Halts (.guardPoly q p) (pair x y) w out (n + (q + Polynomial.X + 1).eval (pair x y).length) := by
  obtain ⟨f, k, s, hk, hev⟩ := hp
  refine ⟨f + 1, k + (pair x y).length + 1, max s 1, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  · simp [TMProgram.eval, hy, hev]

theorem halts_guardWitnessPoly_fail {q : Polynomial ℕ} {p : TMProgram} {z w : Word}
    (hfail : ∀ x y, z = pair x y → ¬ y.length ≤ q.eval x.length) :
    Halts (.guardPoly q p) z w [] ((q + Polynomial.X + 1).eval z.length) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, z.length + 1, 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp [TMProgram.eval, hz]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hnot : ¬ y.length ≤ q.eval x.length := hfail x y (pair_of_unpair hz)
    refine ⟨1, z.length + 1, 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp [TMProgram.eval, hz, hnot]

theorem halts_guardWitnessExp_ok {q : Polynomial ℕ} {p : TMProgram} {x y w out : Word} {n : ℕ}
    (hy : y.length ≤ 2 ^ q.eval x.length) (hp : Halts p (pair x y) w out n) :
    Halts (.guardExp q p) (pair x y) w out (n + 2 ^ q.eval x.length + (pair x y).length) := by
  obtain ⟨f, k, s, hk, hev⟩ := hp
  refine ⟨f + 1, k + 2 ^ q.eval x.length + (pair x y).length, max s 1, by omega, ?_⟩
  simp [TMProgram.eval, hy, hev]

theorem halts_guardWitnessExp_fail {q : Polynomial ℕ} {p : TMProgram} {z w : Word}
    (hfail : ∀ x y, z = pair x y → ¬ y.length ≤ 2 ^ q.eval x.length) :
    Halts (.guardExp q p) z w [] (2 ^ q.eval (fst z).length + z.length) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, 2 ^ q.eval (fst z).length + z.length, 1, le_rfl, ?_⟩
    simp [TMProgram.eval, hz]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hpair : z = pair x y := pair_of_unpair hz
    have hnot : ¬ y.length ≤ 2 ^ q.eval x.length := hfail x y hpair
    refine ⟨1, 2 ^ q.eval (fst z).length + z.length, 1, le_rfl, ?_⟩
    simp [TMProgram.eval, hnot, hpair]

/-- Physical single-tape Turing-machine instantiation of `SLC.Complexity.CostModel`. -/
noncomputable def turingCostModel : SLC.Complexity.CostModel where
  Program := TMProgram
  encode := encodeTMProgram
  encode_injective := encodeTMProgram_injective
  Halts := Halts
  HaltsSpace := HaltsSpace
  halts_out_unique := halts_out_unique
  haltsSpace_out_unique := haltsSpace_out_unique
  halts_mono := halts_mono
  haltsSpace_mono := haltsSpace_mono
  haltsSpace_of_halts := haltsSpace_of_halts
  seq := TMProgram.seq
  seqCost := 1
  halts_seq := halts_seq
  seqSpaceOverhead := 0
  haltsSpace_seq := haltsSpace_seq
  idProgram := TMProgram.idProg
  idCost := 1
  halts_idProgram := halts_idProgram
  idSpace := 0
  haltsSpace_idProgram := haltsSpace_idProgram
  constProgram := TMProgram.constBool
  constCost := 1
  halts_constProgram := halts_constProgram
  constSpace := 0
  haltsSpace_constProgram := haltsSpace_constProgram
  negProgram := TMProgram.neg
  negCost := 1
  halts_negProgram := halts_negProgram
  negSpaceOverhead := 0
  haltsSpace_negProgram := haltsSpace_negProgram
  projFst := TMProgram.projFst
  projFstCost := 1
  halts_projFst := halts_projFst
  mapFst := TMProgram.mapFst
  mapFstCost := 1
  halts_mapFst := halts_mapFst
  prodProgram := TMProgram.prod
  prodCost := 1
  halts_prodProgram := halts_prodProgram
  guardWitnessPoly := TMProgram.guardPoly
  guardPolyBound := fun q => q + Polynomial.X + 1
  halts_guardWitnessPoly_ok := halts_guardWitnessPoly_ok
  halts_guardWitnessPoly_fail := halts_guardWitnessPoly_fail
  guardWitnessExp := TMProgram.guardExp
  guardExpBound := fun q => q
  halts_guardWitnessExp_ok := halts_guardWitnessExp_ok
  halts_guardWitnessExp_fail := halts_guardWitnessExp_fail

/-! ## 6. Equivalence & Containment Bridge Theorems -/

/-- Explicit `Polynomial ℕ` representing `_root_.Complexity.powerBound c k`. -/
noncomputable def powerBoundPoly (c k : ℕ) : Polynomial ℕ :=
  Polynomial.C c * (Polynomial.X + Polynomial.C 1) ^ k

@[simp] theorem powerBoundPoly_eval (c k n : ℕ) :
    (powerBoundPoly c k).eval n = _root_.Complexity.powerBound c k n := by
  simp [powerBoundPoly, _root_.Complexity.powerBound]

theorem poly_eval_le_powerBound (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ _root_.Complexity.powerBound (p.eval 1) p.natDegree n := by
  rw [_root_.Complexity.powerBound_eq, Polynomial.eval_eq_sum]
  have hterm : ∀ i ∈ p.support, p.coeff i * n ^ i ≤ p.coeff i * (n + 1) ^ p.natDegree := by
    intro i hi
    refine Nat.mul_le_mul_left _ ?_
    calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
      _ ≤ (n + 1) ^ p.natDegree :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi)
  have heval1 : (∑ i ∈ p.support, p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp
  calc ∑ i ∈ p.support, p.coeff i * n ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := Finset.sum_le_sum hterm
    _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
    _ = p.eval 1 * (n + 1) ^ p.natDegree := by rw [heval1]

theorem polyBound_iff_slcPolyBounded {f : ℕ → ℕ} :
    _root_.Complexity.PolynomialBound f ↔ SLC.Complexity.PolyBounded f := by
  constructor
  · rintro ⟨c, k, hc⟩
    refine ⟨powerBoundPoly c k, fun n => ?_⟩
    simpa [powerBoundPoly_eval] using hc n
  · rintro ⟨p, hp⟩
    exact ⟨p.eval 1, p.natDegree, fun n => (hp n).trans (poly_eval_le_powerBound p n)⟩

theorem computes_of_polyTime {g : Word → Word} (hg : _root_.Complexity.PolyTime g) :
    ∃ (p : turingCostModel.Program) (t : ℕ → ℕ),
      SLC.Complexity.PolyTime t ∧ SLC.Complexity.Computes turingCostModel p g t := by
  obtain ⟨M, c, k, hM⟩ := hg
  let tp : Polynomial ℕ := Polynomial.X + Polynomial.C 2 * powerBoundPoly c k
  let t : ℕ → ℕ := fun n => tp.eval n
  have ht : SLC.Complexity.PolyTime t := SLC.Complexity.PolyTime.of_eval tp
  refine ⟨.transducer M, t, ht, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x w
    obtain ⟨time, tape, htime, hrun, hout⟩ := hM x
    obtain ⟨k₀, hk₀⟩ := firstRun_of_run hrun
    obtain ⟨hk_pos, hk_le⟩ := firstRun_pos_le hk₀
    have hk₀_at := firstRun_at_steps hk₀
    refine ⟨k₀, 2 * k₀, runInputWorkSpace M k₀ x - x.length, ?_, ?_⟩
    · simp only [t, tp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, powerBoundPoly_eval]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
      conv_lhs => rw [hm]
      simp only [TMProgram.eval, ← hm, hk₀_at, ↓reduceIte, hout]
  · intro x
    obtain ⟨time, tape, htime, hrun, hout⟩ := hM x
    have hlen := _root_.Complexity.runInput_output_length_le M time x (true, tape) hrun
    rw [hout] at hlen
    simp only [t, tp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, powerBoundPoly_eval]
    omega

theorem inP_of_tmInP {L : SLC.Complexity.Lang} (hL : _root_.Complexity.InP L) :
    SLC.Complexity.InP turingCostModel L := by
  obtain ⟨M, ⟨c, k, hM⟩, hacc⟩ := hL
  let tp : Polynomial ℕ := Polynomial.C 2 * powerBoundPoly c k
  let t : ℕ → ℕ := fun n => tp.eval n
  refine ⟨.decider M, t, SLC.Complexity.PolyTime.of_eval tp, fun x => ?_⟩
  obtain ⟨time, b, tape, htime, hrun⟩ := hM x
  obtain ⟨k₀, hk₀⟩ := firstRun_of_run hrun
  obtain ⟨hk_pos, hk_le⟩ := firstRun_pos_le hk₀
  have hk₀_at := firstRun_at_steps hk₀
  refine ⟨if b then [true] else [], fun w => ?_, ?_⟩
  · refine ⟨k₀, 2 * k₀, runInputWorkSpace M k₀ x - x.length, ?_, ?_⟩
    · simp only [t, tp, Polynomial.eval_mul, Polynomial.eval_C, powerBoundPoly_eval]
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
      conv_lhs => rw [hm]
      simp only [TMProgram.eval, ← hm, hk₀_at]
  · rw [hacc x]
    constructor
    · rintro ⟨time', tape', hrun'⟩
      have heq := _root_.Complexity.run_deterministic M (_root_.Complexity.initial M x) hrun hrun'
      have hb : b = true := congrArg Prod.fst heq
      subst hb
      simp
    · intro hne
      have hb : b = true := by
        cases b <;> simp_all
      subst hb
      exact ⟨time, tape, hrun⟩

theorem inP_of_polyTimeBool {f : Word → Bool}
    (hf : _root_.Complexity.PolyTime (fun x => if f x then [true] else [])) :
    SLC.Complexity.InP turingCostModel (fun x => f x = true) := by
  obtain ⟨p, t, ht, hp⟩ := computes_of_polyTime hf
  refine ⟨p, t, ht, fun x => ?_⟩
  refine ⟨if f x then [true] else [], hp.runs x, ?_⟩
  cases hfx : f x <;> simp [hfx]

theorem polyReducible_of_polyRed {A B : SLC.Complexity.Lang}
    (h : _root_.Complexity.PolyRed A B) :
    SLC.Complexity.PolyReducible turingCostModel A B := by
  obtain ⟨g, hg, hcorr⟩ := h
  obtain ⟨p, t, ht, hp⟩ := computes_of_polyTime hg
  exact ⟨g, p, t, ht, hp, hcorr⟩

theorem inPSPACE_of_physical {L : SLC.Complexity.Lang} (h : PhysicalInPSPACE L) :
    SLC.Complexity.InPSPACE turingCostModel L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨.decider M, fun n => p.eval n, SLC.Complexity.PolyTime.of_eval p, fun x => ?_⟩
  obtain ⟨t, b, tape, hrun, hspace, hiff⟩ := hM x
  obtain ⟨k₀, hk₀⟩ := firstRun_of_run hrun
  obtain ⟨hk_pos, hk_le⟩ := firstRun_pos_le hk₀
  have hk₀_at := firstRun_at_steps hk₀
  have hrun_k₀ : _root_.Complexity.runInput M k₀ x = some (b, tape) := run_of_firstRun hk₀_at
  have hws_eq : runInputWorkSpace M t x = runInputWorkSpace M k₀ x :=
    runWorkSpace_mono_of_run M (_root_.Complexity.initial M x) hrun_k₀ hk_le
  refine ⟨if b then [true] else [], fun w => ?_, ?_⟩
  · refine ⟨k₀, 2 * k₀, runInputWorkSpace M k₀ x - x.length, ?_, ?_⟩
    · dsimp only
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
      conv_lhs => rw [hm]
      simp only [TMProgram.eval, ← hm, hk₀_at]
  · rw [hiff]
    cases b <;> simp

theorem inEXPTIME_of_physical {L : SLC.Complexity.Lang} (h : PhysicalInEXPTIME L) :
    SLC.Complexity.InEXPTIME turingCostModel L := by
  obtain ⟨M, e, hM⟩ := h
  refine ⟨.decider M, e + 1, fun x => ?_⟩
  obtain ⟨t, b, tape, htime, hrun, hiff⟩ := hM x
  obtain ⟨k₀, hk₀⟩ := firstRun_of_run hrun
  obtain ⟨hk_pos, hk_le⟩ := firstRun_pos_le hk₀
  have hk₀_at := firstRun_at_steps hk₀
  refine ⟨if b then [true] else [], fun w => ?_, ?_⟩
  · refine ⟨k₀, 2 * k₀, runInputWorkSpace M k₀ x - x.length, ?_, ?_⟩
    · dsimp only
      have hexp : (e + 1).eval x.length = e.eval x.length + 1 := by simp
      rw [hexp, pow_succ']
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
      conv_lhs => rw [hm]
      simp only [TMProgram.eval, ← hm, hk₀_at]
  · rw [hiff]
    cases b <;> simp

theorem inNEXPTIME_of_physical {L : SLC.Complexity.Lang} (h : PhysicalInNEXPTIME L) :
    SLC.Complexity.InNEXPTIME turingCostModel L := by
  obtain ⟨M, p, q, htot, hspec⟩ := h
  refine ⟨fun z => _root_.Complexity.Accepts M z, .decider M, p + 1, q, ?_, hspec⟩
  intro x w hw
  obtain ⟨t, b, tape, htime, hrun⟩ := htot x w hw
  obtain ⟨k₀, hk₀⟩ := firstRun_of_run hrun
  obtain ⟨hk_pos, hk_le⟩ := firstRun_pos_le hk₀
  have hk₀_at := firstRun_at_steps hk₀
  refine ⟨if b then [true] else [], fun w' => ?_, ?_⟩
  · refine ⟨k₀, 2 * k₀, runInputWorkSpace M k₀ (pair x w) - (pair x w).length, ?_, ?_⟩
    · have hexp : (p + 1).eval x.length = p.eval x.length + 1 := by simp
      rw [hexp, pow_succ']
      omega
    · obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := ⟨k₀ - 1, by omega⟩
      conv_lhs => rw [hm]
      simp only [TMProgram.eval, ← hm, hk₀_at]
  · constructor
    · rintro ⟨time', tape', hrun'⟩
      have heq := _root_.Complexity.run_deterministic M
        (_root_.Complexity.initial M (pair x w)) hrun hrun'
      have hb : b = true := congrArg Prod.fst heq
      subst hb
      simp
    · intro hne
      have hb : b = true := by
        cases b <;> simp_all
      subst hb
      exact ⟨t, tape, hrun⟩

theorem inCoNEXPTIME_of_physical {L : SLC.Complexity.Lang} (h : PhysicalInCoNEXPTIME L) :
    SLC.Complexity.InCoNEXPTIME turingCostModel L :=
  inNEXPTIME_of_physical h

end SLC.Unconditional.Turing
