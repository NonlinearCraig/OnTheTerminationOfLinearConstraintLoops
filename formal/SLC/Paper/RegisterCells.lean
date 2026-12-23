import SLC.Paper.RegisterRestarts

/-!
# Unary register columns for a restarting machine

Each row carries an initial segment of ones. Increment reads the
left neighbor, with a column of ones just before the origin. Decrement
reads the right neighbor. The saved input is incremented and copied
in the same step that restarts a halted program.
-/

namespace SLC.Restarts

variable {R L : Type}

abbrev Cell (R : Type) := (R ⊕ Bool) → Bool

def bits (x : Config R L) (k : ℕ) : Cell R
  | .inl r => decide (k < x.2.1 r)
  | .inr false => decide (k < x.2.2.1)
  | .inr true => decide (k < x.2.2.2)

variable [DecidableEq R] (M : L → Register.Instr R L) (pc : L) (i j : R)

def rule (q : L) (a : Cell R) : L × (Cell R → Cell R → Cell R → Cell R) :=
  match M q with
  | .halt => (pc,fun l c _ => fun
    | .inl r => if r = i then c (.inr false) else if r = j then l (.inr true) else false
    | .inr false => c (.inr false)
    | .inr true => l (.inr true))
  | .inc r nxt => (nxt,fun l c _ => Function.update c (.inl r) (l (.inl r)))
  | .branch r z nxt => if a (.inl r) then
      (nxt,fun _ c h => Function.update c (.inl r) (h (.inl r)))
    else (z,fun _ c _ => c)

theorem rule_pc (x : Config R L) :
    (rule M pc i j x.1 (bits x 0)).1 = (tick M pc i j x).1 := by
  cases op : M x.1 with
  | halt => simp [tick,rule,op]
  | inc => simp [tick,rule,op]
  | branch r z l =>
    by_cases e : x.2.1 r = 0
    · simp [tick,rule,op,bits,e]
    · simp [tick,rule,op,bits,e,Nat.pos_of_ne_zero e]

omit [DecidableEq R] in
private theorem left_register (x : Config R L) (k : ℕ) (r : R) :
    (if k = 0 then fun _ => true else bits x (k-1)) (.inl r) = decide (k < x.2.1 r + 1) := by
  cases k <;> simp [bits]

omit [DecidableEq R] in
private theorem left_input (x : Config R L) (k : ℕ) :
    (if k = 0 then fun _ => true else bits x (k-1)) (.inr true) = decide (k < x.2.2.2 + 1) := by
  cases k <;> simp [bits]

theorem rule_bits (x : Config R L) (k : ℕ) :
    (rule M pc i j x.1 (bits x 0)).2
      (if k=0 then fun _ => true else bits x (k-1)) (bits x k) (bits x (k+1)) =
    bits (tick M pc i j x) k := by
  cases op : M x.1 with
  | halt =>
    funext b
    rcases b with r|(_|_)
    · simp only [rule,tick,op,left_input,bits,Universal.pairInput]
      split <;> first | rfl | split <;> simp
    · simp [rule,tick,op,bits]
    · simp only [rule,tick,op,left_input,bits]
  | inc r nxt =>
    funext b
    rcases b with s|(_|_)
    · by_cases e : s = r <;>
        simp [rule,tick,op,e,left_register,bits]
    · simp [rule,tick,op,bits]
    · simp [rule,tick,op,bits]
  | branch r z nxt =>
    by_cases e : x.2.1 r = 0
    · simp [rule,tick,op,bits,e]
      rfl
    · funext b
      rcases b with s|(_|_)
      · by_cases h : s = r
        · subst s
          simp [rule,tick,op,bits,e,Nat.pos_of_ne_zero e]
          omega
        · simp [rule,tick,op,bits,e,Nat.pos_of_ne_zero e,h]
      · simp [rule,tick,op,bits,e,Nat.pos_of_ne_zero e]
      · simp [rule,tick,op,bits,e,Nat.pos_of_ne_zero e]

theorem blank_init (p k : ℕ) (h : p ≤ k) :
    bits (initial pc i j p) k = (fun _ => false) := by
  funext b
  rcases b with r|(_|_)
  · simp only [bits,initial,Universal.pairInput]
    split <;> simp [h]
  · simp [bits,initial,h]
  · simp [bits,initial]

theorem rule_blank (q : L) (a : Cell R) :
    (rule M pc i j q a).2 (fun _ => false) (fun _ => false) (fun _ => false) =
      (fun _ => false) := by
  cases op : M q with
  | halt =>
    funext b
    rcases b with r|(_|_) <;> simp [rule,op]
  | inc r nxt =>
    funext b
    simp [rule,op,Function.update_apply]
  | branch r z nxt =>
    cases e : a (.inl r) <;> funext b <;> simp [rule,op,e,Function.update_apply]

end SLC.Restarts
