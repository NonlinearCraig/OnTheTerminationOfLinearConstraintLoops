import SLC.PhysicalData

/-!
# Register projection of a growing pair

The clock modes and phases do not affect the register words. The bound
on the sum of each pair also holds inside the zero test, which temporarily
drains the complement and then restores it.
-/

namespace SLC.Physical

open SLC.TrialProgram (Cell Store Op cmd)
open SLC.TrialClock (Mode)
open SLC.Phases (Phase)
open SLC.Clocks (Balance change replenish)
open SLC.Machine (Cmd)
open SLC.Control (cWord rWord)
open List (replicate)

variable {R : Type} [DecidableEq R] {n : ℕ}
  (m₁ m₂ : Mode) (phase : Phase) (o : Op R)

def growWord (n : ℕ) :=
  strip m₁ phase (grow o false) (n-4) ++
    strip m₂ (Phases.next phase) (grow o true) (n+1-4)

theorem grow_length (hn : 4 ≤ n) :
    (growWord m₁ m₂ phase o n).length = n+(n+1) := by
  rw [growWord,List.length_append,strip_length,strip_length]
  omega

theorem grow_projection (j : Cell R) (hn : 4 ≤ n) :
    (growWord m₁ m₂ phase o n).map (fun e => (e.delta j).c) =
        cWord n (.first (cmd o j)) ++ cWord (n+1) (.second (cmd o j)) ∧
    (growWord m₁ m₂ phase o n).map (fun e => (e.delta j).r) =
        rWord n (.first (cmd o j)) ++ rWord (n+1) (.second (cmd o j)) := by
  have a := strip_data m₁ phase (grow o false) j (n-4)
  have b := strip_data m₂ (Phases.next phase) (grow o true) j (n+1-4)
  have h := grow_data o j false (n-4)
  have g := grow_data o j true (n+1-4)
  simp only [growWord,List.map_append,a.1,a.2,b.1,b.2,h.1,h.2,g.1,g.2,
    Nat.sub_add_cancel hn,Nat.sub_add_cancel (show 4 ≤ n+1 by omega)]
  exact ⟨rfl,rfl⟩

theorem grow_sign (k : ℕ) (h : k < (growWord m₁ m₂ phase o n).length) :
    ((growWord m₁ m₂ phase o n)[k]'h).sign = if k = 0 then TrialProgram.sign o else 1 := by
  let w := growWord m₁ m₂ phase o n
  have signs : w.map Letter.sign =
      TrialProgram.sign o :: replicate ((n-4+3)+(n+1-4+3+1)) (1:ℤ) := by
    unfold w growWord
    rw [List.map_append, strip_sign,strip_sign,List.cons_append,
      show (grow o true).sign = 1 from rfl,← List.replicate_succ,
      List.replicate_append_replicate]
    rfl
  have bound : k < (w.map Letter.sign).length := by rw [List.length_map]; exact h
  have he : ((growWord m₁ m₂ phase o n)[k]'h).sign = (w.map Letter.sign)[k]'bound :=
    (List.getElem_map _).symm
  rw [he]
  simp only [signs]
  cases k <;> simp

private theorem counter_iff (x y : Bank R) (hn : 4 ≤ n) :
    Counters x (growWord m₁ m₂ phase o n) y ↔
      ∀ j, Machine.Transfer n (n+1) (x j) (y j) (cmd o j) := by
  apply forall_congr'
  intro j
  rw [(grow_projection m₁ m₂ phase o j hn).1,(grow_projection m₁ m₂ phase o j hn).2,
    ← Control.moves_append,Control.moves_transfer]

private theorem signed_iff (a : R) (p B : ℕ) (x : Store R) (hn : 4 ≤ n) :
    Signed a p B (enc n x) (growWord m₁ m₂ phase o n) ↔
      TrialProgram.MicroGuards a p B n o x := by
  have raw (j : Cell R) :
      (growWord m₁ m₂ phase o n).map (fun e => (e.delta j).c) =
        TrialProgram.raw n (cmd o j) := by
    rw [(grow_projection m₁ m₂ phase o j hn).1]
    cases cmd o j <;> rfl
  unfold Signed TrialProgram.MicroGuards
  simp only [value,enc,Machine.encode,raw,grow_sign,grow_length m₁ m₂ phase o hn]

theorem grow_iff (a : R) (p B : ℕ) (m₁ m₂ : Mode) (phase : Phase)
    (o : Op R) (x : Store R) (y : Bank R) (hn : 4 ≤ n) (hx : ∀ j, x j < n) :
    (Counters (enc n x) (growWord m₁ m₂ phase o n) y ∧
      Signed a p (B : ℤ) (enc n x) (growWord m₁ m₂ phase o n)) ↔
      TrialProgram.Legal a p B o x ∧ y = enc (n+2) (TrialProgram.next o x) := by
  rw [counter_iff m₁ m₂ phase o _ _ hn,signed_iff m₁ m₂ phase o _ _ _ _ hn,and_comm]
  exact TrialProgram.transfer_iff a p B n o x y hn hx

omit [DecidableEq R] in
private theorem balance_total {w : List ℤ} {x y : ℤ} (h : Balance x w y) :
    y = x + w.sum := by
  induction w generalizing x with
  | nil => simpa using h.2
  | cons a w ih =>
    rw [List.sum_cons,← add_assoc]
    exact ih h.2

private theorem bonus (a : ℤ) (n k : ℕ) :
    ((change n a 0).take k).sum + ((change n (-a) 1).take k).sum ≤ (1:ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    have last (q : ℕ) : (([(1:ℤ)] : List ℤ).take q).sum ≤ 1 := by cases q <;> simp
    simp [change,List.take_append]
    have zero (q : ℕ) : (([(0:ℤ)] : List ℤ).take q).sum = 0 := by cases q <;> simp
    rw [zero]
    have := last (k-(n-2))
    omega

private theorem ordinary (a : ℤ) (n k : ℕ) :
    ((change n a 0 ++ change (n+1) 0 0).take k).sum +
    ((change n (-a) 1 ++ change (n+1) 0 1).take k).sum ≤ (2:ℤ) := by
  have len : (change n (-a) 1).length = (change n a 0).length := by simp [change]
  rw [List.take_append,List.take_append,List.sum_append,List.sum_append,len]
  have first := bonus a n k
  have second := bonus 0 (n+1) (k-(change n a 0).length)
  rw [neg_zero] at second
  omega

private theorem test (n k : ℕ) :
    ((replicate n (0:ℤ) ++ replicate (n+1) 0).take k).sum +
    ((replicate n (-1:ℤ) ++ replenish (n+1) 1).take k).sum ≤ (2:ℤ) := by
  have last (q : ℕ) : (([(2:ℤ)] : List ℤ).take q).sum ≤ 2 := by cases q <;> simp
  by_cases h : k ≤ n
  · simp [List.take_append,Nat.sub_eq_zero_of_le h]
  · have h' : n ≤ k := by omega
    simp [List.take_append,replenish,min_eq_right h']
    have := last (k-n-n)
    omega

private theorem prefix_bound (u : Cmd) (n k : ℕ) :
    ((cWord n (.first u) ++ cWord (n+1) (.second u)).take k).sum +
    ((rWord n (.first u) ++ rWord (n+1) (.second u)).take k).sum ≤ (2:ℤ) := by
  cases u with
  | inc => exact ordinary 1 n k
  | dec => exact ordinary (-1) n k
  | idle => exact ordinary 0 n k
  | test => exact test n k

theorem grow_bound (x : Store R) (hn : 4 ≤ n) :
    RegisterBound (n+2) (enc n x) (growWord m₁ m₂ phase o n) := by
  intro k y h j
  have a := balance_total (h j).1
  have b := balance_total (h j).2
  rw [List.map_take,(grow_projection m₁ m₂ phase o j hn).1] at a
  rw [List.map_take,(grow_projection m₁ m₂ phase o j hn).2] at b
  simp only [enc,Machine.encode] at a b
  have := prefix_bound (cmd o j) n k
  omega

theorem grow_alpha {a : R} {p B : ℕ} {o : Op R} {x : Store R} {y : Bank R}
    (h : TrialProgram.Legal a p B o x) (eq : y = enc (n+2) (TrialProgram.next o x)) :
    (y .alpha).c ≤ (B : ℤ) := by
  subst y
  exact Int.ofNat_le.mpr h.2.2.1

end SLC.Physical
