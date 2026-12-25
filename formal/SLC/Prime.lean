import SLC.PrimeMachine
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.Primrec.Basic

/-!
# Compiling a fixed finite register machine into two counters

The prime attached to each register is fixed by a numbering of the registers.
The multiplying and dividing routines in `PrimeMachine` are finite code.
No counter contents, including the program input, enter the choice of code.
-/

namespace SLC.Prime

open Finset

variable {R L : Type} {B : ℕ}

/-- An increasing enumeration of primes, starting at two. -/
def sequence : ℕ → ℕ
  | 0 => 2
  | n+1 => Nat.find (Nat.exists_infinite_primes (sequence n + 1))

theorem sequence_prime (n : ℕ) : Nat.Prime (sequence n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n => exact (Nat.find_spec (Nat.exists_infinite_primes (sequence n + 1))).2

theorem sequence_mono : StrictMono sequence := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (Nat.find_spec (Nat.exists_infinite_primes (sequence n + 1))).1

section Encoding

variable [Fintype R]

def table (e : R ≃ Fin (Fintype.card R)) (i : R) : Index (sequence (Fintype.card R)) :=
  ⟨sequence (e i).val, by have h := sequence_mono (e i).isLt; omega⟩

structure Bases (w : R → Index B) : Prop where
  prime : ∀ i, Nat.Prime (w i).val
  inj : Function.Injective (fun i => (w i).val)

theorem table_bases (e : R ≃ Fin (Fintype.card R)) : Bases (table e) := by
  refine ⟨fun i => sequence_prime (e i).val, ?_⟩
  intro i j h
  exact e.injective (Fin.ext (sequence_mono.injective h))

def encode (w : R → Index B) (x : R → ℕ) : ℕ := ∏ i, (w i).val ^ x i

variable [DecidableEq R] {w : R → Index B}

theorem encode_input (w : R → Index B) (i : R) (n : ℕ) :
    encode w (Register.input i n) = (w i).val ^ n := by
  unfold encode
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ h => by simp [Register.input,h])]
  simp [Register.input]

theorem encode_inc (w : R → Index B) (i : R) (x : R → ℕ) :
    encode w (Function.update x i (x i + 1)) = (w i).val * encode w x := by
  have one : (∏ j : R, if j = i then (w i).val else 1) = (w i).val := by
    rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ h => by simp [h])]
    simp
  unfold encode
  conv => rhs; lhs; rw [← one]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [pow_succ, Nat.mul_comm]
  · simp [h]

theorem encode_dec (w : R → Index B) {i : R} {x : R → ℕ} (h : 0 < x i) :
    encode w x = (w i).val * encode w (Function.update x i (x i - 1)) := by
  have e := encode_inc w i (Function.update x i (x i - 1))
  simpa only [Function.update_self, Nat.sub_add_cancel h, Function.update_idem,
    Function.update_eq_self] using e

private theorem prime_not_dvd_pow {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ne : p ≠ q) (k : ℕ) : ¬p ∣ q ^ k := by
  induction k with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    rw [pow_succ, hp.dvd_mul]
    exact not_or_intro ih (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp ne)

theorem Bases.zero (hw : Bases w) {x : R → ℕ} {i : R} (h : x i = 0) :
    ¬(w i).val ∣ encode w x := by
  have hp := hw.prime i
  suffices ∀ s : Finset R, ¬(w i).val ∣ ∏ j ∈ s, (w j).val ^ x j from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact hp.not_dvd_one
  | @insert j s hj ih =>
    rw [prod_insert hj, hp.dvd_mul]
    refine not_or_intro ?_ ih
    by_cases he : i = j
    · subst j
      rw [h, pow_zero]
      exact hp.not_dvd_one
    · exact prime_not_dvd_pow hp (hw.prime j) (fun t => he (hw.inj t)) _

end Encoding



section Simulation

variable [Fintype R] [DecidableEq R] {w : R → Index B}
    {M : L → Register.Instr R L} {x : R → ℕ} {pc l z p : L} {i : R}

/-- Encoded register-machine configuration at a dispatch label. -/
def embed (w : R → Index B) (pc : L) (x : R → ℕ) : Machine.Config (Label L B) :=
  cfg (.main pc) (encode w x) 0

theorem inc (op : M pc = .inc i l) :
    Advance (program w M) (embed w pc x) (embed w l (Function.update x i (x i+1))) := by
  unfold embed
  rw [encode_inc]
  exact mul_step w M op _

theorem Bases.zero_step (hw : Bases w) (op : M pc = .branch i z p) (h : x i = 0) :
    Advance (program w M) (embed w pc x) (embed w z x) := by
  have e := div_step w M op (hw.prime i).pos (encode w x)
  rw [result,if_neg (hw.zero h)] at e
  exact e

theorem Bases.pos_step (hw : Bases w) (op : M pc = .branch i z p) (h : 0 < x i) :
    Advance (program w M) (embed w pc x) (embed w p (Function.update x i (x i-1))) := by
  have e := div_step w M op (hw.prime i).pos (encode w x)
  have eq := encode_dec w h
  have hd : (w i).val ∣ encode w x := ⟨_,eq⟩
  have hq : encode w x / (w i).val = encode w (Function.update x i (x i-1)) := by
    rw [eq,Nat.mul_div_cancel_left _ (hw.prime i).pos]
  rw [result,if_pos hd,hq] at e
  exact e

theorem Bases.halts (hw : Bases w) (h : Register.Halts M pc x) :
    Machine.Halts (program w M) (embed w pc x) := by
  induction h with
  | @done pc x op =>
    apply Machine.Halts.done
    change program w M (.main pc) = _
    rw [program,op]
  | inc op _ ih => exact (inc op).prepend ih
  | zero op h _ ih => exact (hw.zero_step op h).prepend ih
  | pos op h _ ih => exact (hw.pos_step op h).prepend ih

theorem Bases.reflect (hw : Bases w) {k : ℕ} (h : Time (program w M) k (embed w pc x)) :
    Register.Halts M pc x := by
  induction k using Nat.strong_induction_on generalizing pc x with
  | ind k ih =>
    cases op : M pc with
    | halt => exact .done op
    | inc i l =>
      obtain ⟨j,hj,h'⟩ := (inc op).tail h
      exact .inc op (ih j hj h')
    | branch i z p =>
      rcases Nat.eq_zero_or_pos (x i) with hz | hp
      · obtain ⟨j,hj,h'⟩ := (hw.zero_step op hz).tail h
        exact .zero op hz (ih j hj h')
      · obtain ⟨j,hj,h'⟩ := (hw.pos_step op hp).tail h
        exact .pos op hp (ih j hj h')

/-- Equivalence at every instruction label and every register valuation. -/
theorem halts_iff (hw : Bases w) (M : L → Register.Instr R L) (pc : L) (x : R → ℕ) :
    Register.Halts M pc x ↔ Machine.Halts (program w M) (embed w pc x) := by
  refine ⟨hw.halts,fun h => ?_⟩
  obtain ⟨_,t⟩ := time_of_halts h
  exact hw.reflect t

end Simulation

theorem power_primrec (p : ℕ) : Primrec (fun n : ℕ => p ^ n) := by
  have f : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact f.comp (Primrec.const p) Primrec.id

theorem input_iff {R L : Type} [Fintype R] [DecidableEq R] {w : R → Index B}
    (hw : Bases w) (M : L → Register.Instr R L) (pc : L) (i : R) (n : ℕ) :
    Register.Halts M pc (Register.input i n) ↔
      Machine.Halts (program w M) ⟨.main pc, Machine.Normalize.input ((w i).val ^ n) 0⟩ := by
  rw [halts_iff hw, embed, encode_input]
  rfl

/-- The same finite two-counter program works for every n. The initial
counter pair is a fixed prime raised to n and an empty scratch counter. -/
theorem compile {R L : Type} [Fintype R] [Fintype L] [DecidableEq R]
    (M : L → Register.Instr R L) (pc : L) (i : R) :
    ∃ (K : Type) (_ : Fintype K) (P : K → Machine.Instr K) (q : K) (enc : ℕ → ℕ),
      Primrec enc ∧ ∀ n, Register.Halts M pc (Register.input i n) ↔
        Machine.Halts P ⟨q,Machine.Normalize.input (enc n) 0⟩ := by
  let e := Fintype.equivFin R
  exact ⟨Label L (sequence (Fintype.card R)), inferInstance, program (table e) M, .main pc,
    fun n => (table e i).val ^ n, power_primrec _, input_iff (table_bases e) M pc i⟩

end SLC.Prime
