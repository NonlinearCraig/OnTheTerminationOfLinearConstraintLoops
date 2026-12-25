import SLC.Routes.OutputMachine

/-! # Primitive recursive rational data for the reachable-edge reduction

A pair (a,b) denotes a/b, with b positive on the image of every
reduction. The input changes only coordinate 2 of the four-vector.
The alphabet numbering, base and all other coordinates stay fixed.
-/

namespace SLC.OutputMachine

open StackCode Restarts Sweep

abbrev Fraction := ℕ × ℕ

def value (x : Fraction) : ℚ := (x.1 : ℚ) / x.2

def vector (x : Fraction) : Iteration.Z :=
  Iteration.start (PiecewiseMap.point 0 (value x))

def put (B d : ℕ) (x : Fraction) : Fraction := (d*x.2+x.1,B*x.2)

theorem put_pr (B d : ℕ) : Primrec (put B d) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const d) Primrec.snd) Primrec.fst).pair
    (Primrec.nat_mul.comp (Primrec.const B) Primrec.snd)

variable {m B : ℕ}

def Codes (B : ℕ) (x : Fraction) (s : Stack m) : Prop :=
  0 < x.2 ∧ value x = StackCode.code B s

theorem Codes.push {s : Stack m} {x : Fraction} (h : Codes B x s) (b : 0 < B)
    (d : Digit m) : Codes B (put B d.val x) (d::s) := by
  refine ⟨Nat.mul_pos b h.1,?_⟩
  rw [StackCode.code,StackCode.push,← h.2]
  have n : (x.2 : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  have t : (B : ℚ) ≠ 0 := by exact_mod_cast b.ne'
  unfold value put
  push_cast
  field_simp

def trail (B a z : ℕ) : ℕ → Fraction :=
  Nat.rec (put B z (0,1)) (fun _ x => put B a x)

theorem trail_pr (B a z : ℕ) : Primrec (trail B a z) :=
  Primrec.nat_rec₁ _ ((put_pr B a).comp Primrec.snd)

theorem trail_codes (b : 0 < B) (a z : Digit m) (n : ℕ) :
    Codes B (trail B a.val z.val n) (List.replicate n a ++ [z]) := by
  have e : Codes B (0,1) ([] : Stack m) := ⟨by decide,by simp [StackCode.code,value]⟩
  induction n with
  | zero => exact e.push b z
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih.push b a

variable {R L : Type} [DecidableEq R] (pc : L) (i : R)
  (e : Codec m (Option (Cell R)) (Control (Cell R) L))

def payload (B : ℕ) (n : ℕ) : Fraction :=
  let a := some (high i)
  let z := some (Zeroes R)
  n.casesOn (put B (e.mark (.inl pc) z).val (0,1))
    (fun k => put B (e.mark (.inl pc) a).val (trail B (e.plain a).val (e.plain z).val k))

theorem payload_pr (B : ℕ) : Primrec (payload pc i e B) :=
  Primrec.nat_casesOn₁ _ ((put_pr _ _).comp (trail_pr _ _ _))

theorem payload_eq (b : 0 < B) (n : ℕ) :
    0 < (payload pc i e B n).2 ∧
    vector (payload pc i e B n) = Iteration.tapePoint e B (beginTape pc i n) := by
  have h : Codes B (payload pc i e B n) (e.encodeTape (beginTape pc i n)).2 := by
    cases n with
    | zero =>
      have z : Codes B (0,1) ([] : Stack m) := ⟨by decide,by simp [StackCode.code,value]⟩
      exact z.push b (e.mark (.inl pc) (some (Zeroes R)))
    | succ n =>
      have c := (trail_codes b (e.plain (some (high i))) (e.plain (some (Zeroes R))) n).push b
        (e.mark (.inl pc) (some (high i)))
      simpa [payload,beginTape,showWord,Codec.encodeTape,List.replicate_succ] using c
  refine ⟨h.1,?_⟩
  unfold vector
  rw [h.2]
  rfl

end SLC.OutputMachine
