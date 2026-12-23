import SLC.Paper.TilingForms

/-!
# The actual finite conjunction for Theorem 48

Columns 0 through 13 hold t,h,p,q,A,C,z,δ,r,fᵣ,lᵣ,c,f꜀,l꜀.
The other two blocks hold u and v. Rows for allowed tile pairs are
tautologies to keep the layout independent of the rule tables.
-/

namespace SLC.Tiling.Family

open Lin TimedRows

variable {b : ℕ}

local infixr:62 " +++ " => HAppend.hAppend

def reg (s : Bool) (i : Fin 14) : Lin b := var s (.inl i)
def uv (v : Bool) (i : Fin b) : Col b := if v then .inr (.inr i) else .inr (.inl i)

theorem uv_inj (v : Bool) : Function.Injective (uv (b := b) v) := by
  intro i j h
  cases v <;> simpa [uv] using h

def bitAt (s v : Bool) (i : Fin b) : Lin b := var s (uv v i)
def bits (s v : Bool) : Family b := every fun i => binary (bitAt s v i)

def countOnes (v : Bool) : Lin b :=
  weighted (fun _ => 1) false (uv v) (uv_inj v) 1 (fun _ => le_rfl)

def digitForm (v : Bool) : Lin b :=
  weighted (fun i => (i.val : ℤ)) false (uv v) (uv_inj v) b
    (fun i => by rw [Int.natAbs_natCast]; exact i.isLt.le)

def tolerance (W : ℕ) (s : Bool) : Lin b :=
  ((reg s 3).sub (mul (2*W) (reg s 2))).add (mul ((W : ℤ)^2) (reg s 1))

def allowance (W : ℕ) : Lin b := mul (4*(N W : ℤ)+4) (reg false 7)

def clockRows (W : ℕ) (s : Bool) : Family b :=
  le (cn 1) (reg s 1) +++ le (cn 0) (reg s 2) +++ le (reg s 2) (mul (N W) (reg s 1)) +++
    le (cn 0) (reg s 3) +++ le (reg s 3) (mul (N W) (reg s 2))

def ends (W : ℕ) (s : Bool) : Family b :=
  (le (cn 0) (reg s 0) +++ le (reg s 0) (cn (N W))) +++ clockRows W s +++
    (le (cn 0) (reg s 4) +++ le (cn 0) (reg s 5)) +++
    within (reg s 5) (reg s 6) (reg s 2) +++
    within (reg s 4) (reg s 6) (tolerance W s) +++
    binary (reg s 7) +++ le (reg s 7) (reg s 0) +++ bits s false

def axisBox (W : ℕ) (a f l : Lin b) : Family b :=
  le (cn 0) a +++ le a (cn ((W : ℤ)-1)) +++ binary f +++ binary l

def flagRows (W : ℕ) (a f l : Lin b) : Family b :=
  le ((cn 1).sub f) (a.add (allowance W)) +++
    le a ((mul ((W : ℤ)-1) ((cn 1).sub f)).add (allowance W)) +++
    le (mul ((W : ℤ)-1) l) (a.add (allowance W)) +++
    le a (((cn ((W : ℤ)-2)).add l).add (allowance W))

def forbid (rule : Fin b → Fin b → Bool) (i j : Fin b) (a c r : Lin b) : Family b :=
  if rule i j then le (cn 0) (cn 0) else le (a.add c) r

def pairs (rule : Fin b → Fin b → Bool) (W : ℕ) (v : Bool) (l : Lin b) : Family b :=
  every fun i => every fun j =>
    forbid rule i j (bitAt false false i) (bitAt (!v) v j)
      (((cn 1).add l).add (allowance W))

def cornerRow (T : Table b) (W : ℕ) : Family b :=
  le ((((reg false 9).add (reg false 10)).add
    ((reg false 12).add (reg false 13))).sub (cn 1))
    ((bitAt false false T.corner).add (allowance W))

def tileRows (T : Table b) (W : ℕ) : Family b :=
  bits false true +++
    axisBox W (reg false 8) (reg false 9) (reg false 10) +++
    axisBox W (reg false 11) (reg false 12) (reg false 13) +++
    within (countOnes false) (cn 1) (allowance W) +++
    within (countOnes true) (cn 1) (allowance W) +++
    within (reg false 0) ((mul W (reg false 8)).add (reg false 11)) (allowance W) +++
    flagRows W (reg false 8) (reg false 9) (reg false 10) +++
    flagRows W (reg false 11) (reg false 12) (reg false 13) +++
    pairs T.H W false (reg false 13) +++ pairs T.V W true (reg false 10) +++ cornerRow T W

def moves (b : ℕ) : Family b :=
  eq (reg true 0) ((reg false 0).add (cn 1)) +++
    eq (reg true 1) (reg false 1) +++
    eq (reg true 2) ((reg false 2).add (reg false 1)) +++
    eq (reg true 3) (((reg false 3).add (mul 2 (reg false 2))).add (reg false 1)) +++
    eq (reg false 4) ((mul b (reg true 4)).add (digitForm false)) +++
    eq (reg false 5) ((mul b (reg true 5)).add (digitForm true)) +++
    eq (reg true 6) (reg false 6) +++ eq (reg true 7) (reg false 7)

def compile (T : Table b) (W : ℕ) : Family b :=
  ends W false +++ ends W true +++ moves b +++ tileRows T W

section Correct

variable (W : ℕ) (x y : State b)

theorem holds_clock (s : Bool) :
    Holds x y (clockRows W s) ↔ (atSide s x y).clock.valid (N W) := by
  simp [clockRows,reg,pack,Clock.valid]

theorem holds_ends (s : Bool) :
    Holds x y (ends W s) ↔ Bound W (atSide s x y) := by
  simp only [ends,holds_append,holds_clock,holds_le,holds_within,holds_binary,bits,
    holds_every]
  simp only [tolerance,reg,bitAt,uv,eval_add,eval_sub,eval_var,eval_mul,eval_cn,pack,
    Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨t,k,w,c,a,d,l,u⟩
    exact ⟨t,k,w,c,a,d,l,u⟩
  · rintro ⟨t,k,w,c,a,d,l,u⟩
    exact ⟨t,k,w,c,a,d,l,u⟩

theorem holds_forbid (rule : Fin b → Fin b → Bool) (i j : Fin b) (a c r : Lin b) :
    Holds x y (forbid rule i j a c r) ↔
      (rule i j = false → a.eval x y + c.eval x y ≤ r.eval x y) := by
  cases h : rule i j <;> simp [forbid,h]

theorem holds_horiz (rule : Fin b → Fin b → Bool) :
    Holds x y (pairs rule W false (reg false 13)) ↔
      PairTest rule x.u y.u x.col.l (relax W x.δ) := by
  simp [pairs,holds_forbid,reg,bitAt,uv,allowance,pack,atSide,relax,PairTest]

theorem holds_vert (rule : Fin b → Fin b → Bool) :
    Holds x y (pairs rule W true (reg false 10)) ↔
      PairTest rule x.u x.v x.row.l (relax W x.δ) := by
  simp [pairs,holds_forbid,reg,bitAt,uv,allowance,pack,atSide,relax,PairTest]

theorem holds_tiles (T : Table b) : Holds x y (tileRows T W) ↔ Local T W x y (relax W x.δ) := by
  simp only [tileRows,holds_append,holds_horiz,holds_vert,cornerRow,axisBox,flagRows,bits,
    holds_every,holds_binary,holds_le,holds_within]
  simp only [reg,bitAt,uv,countOnes,allowance,eval_weighted,eval_add,eval_sub,eval_mul,
    eval_cn,eval_var,atSide,Bool.false_eq_true,if_false,if_true,pack,one_mul]
  constructor
  · rintro ⟨v,r,c,u,w,p,f,g,h,a,d⟩
    exact ⟨v,r,c,u,w,p,f,g,h,a,d⟩
  · rintro ⟨v,r,c,u,w,p,f,g,h,a,d⟩
    exact ⟨v,r,c,u,w,p,f,g,h,a,d⟩

theorem holds_moves : Holds x y (moves b) ↔
    y.t = x.t + 1 ∧ y.clock = x.clock.tick ∧
    x.A = (b : ℤ)*y.A + digit x.u ∧ x.C = (b : ℤ)*y.C + digit x.v ∧
    y.z = x.z ∧ y.δ = x.δ := by
  have clk : y.clock = x.clock.tick ↔ y.clock.h = x.clock.h ∧
      y.clock.p = x.clock.p + x.clock.h ∧
      y.clock.q = x.clock.q + 2*x.clock.p + x.clock.h := by
    generalize y.clock = c
    cases c
    simp [Clock.tick]
  rw [clk]
  simp [moves,reg,digitForm,atSide,uv,pack,digit,and_assoc]

theorem compile_iff (T : Table b) : Holds x y (compile T W) ↔ Edge T W x y := by
  simp only [compile,holds_append,holds_ends,holds_moves,holds_tiles]
  change Bound W x ∧ Bound W y ∧ _ ∧ _ ↔ Edge T W x y
  constructor
  · rintro ⟨a,c,⟨t,k,u,v,z,d⟩,tiles⟩
    exact ⟨a,c,t,k,u,v,z,d,tiles⟩
  · rintro ⟨a,c,t,k,u,v,z,d,tiles⟩
    exact ⟨a,c,⟨t,k,u,v,z,d⟩,tiles⟩

end Correct
end SLC.Tiling.Family
