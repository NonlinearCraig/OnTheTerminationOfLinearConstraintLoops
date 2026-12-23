import SLC.Routes.CertSizes

/-!
# Integer operation count for the fixed-point certificate

The input registers hold the two matrices, the right hand side, the
strict-row flags and the decoded witness. Each addition, multiplication
and integer comparison costs one. This measures the arithmetic formula,
separately from input parsing, Boolean control and binary arithmetic.
-/

namespace SLC.FixedCert
open Finset

variable {d r b : ℕ}

inductive Expr (d r : ℕ)
  | zero
  | denominator
  | numerator (j : Fin d)
  | left (i : Fin r) (j : Fin d)
  | right (i : Fin r) (j : Fin d)
  | rhs (i : Fin r)
  | slack (i : Fin r)
  | add (x y : Expr d r)
  | mul (x y : Expr d r)

namespace Expr

variable (P : Rows d r) (strict : Fin r → Bool) (w : Word d b)

def eval : Expr d r → ℤ
  | .zero => 0
  | .denominator => den w
  | .numerator j => num w j
  | .left i j => P.A i j
  | .right i j => P.B i j
  | .rhs i => P.rhs i
  | .slack i => margin strict i
  | .add x y => eval x + eval y
  | .mul x y => eval x * eval y

def cost : Expr d r → ℕ
  | .add x y | .mul x y => cost x + cost y + 1
  | _ => 0

def dot (a : Fin d → Expr d r) : List (Fin d) → Expr d r
  | [] => .zero
  | j :: js => .add (.mul (a j) (.numerator j)) (dot a js)

theorem dot_eval (a : Fin d → Expr d r) (js : List (Fin d)) (nd : js.Nodup) :
    eval P strict w (dot a js) =
      ∑ j ∈ js.toFinset, eval P strict w (a j) * num w j := by
  induction js with
  | nil => simp [dot,eval]
  | cons j js ih =>
    obtain ⟨no,nodup⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using no)]
    simp only [dot,eval,ih nodup]

theorem dot_cost (a : Fin d → Expr d r) (h : ∀ j, cost (a j) = 0) (js : List (Fin d)) :
    cost (dot a js) = 2*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [dot,cost,h,ih,List.length_cons]
    omega

def lower (i : Fin r) : Expr d r := .add (.mul .denominator (.rhs i)) (.slack i)

def upper (i : Fin r) : Expr d r :=
  .add (dot (.left i) (List.finRange d)) (dot (.right i) (List.finRange d))

theorem upper_eval (i : Fin r) :
    eval P strict w (upper i) =
      (∑ j, P.A i j * num w j) + ∑ j, P.B i j * num w j := by
  have all : (List.finRange d).toFinset = univ := by ext j; simp
  simp only [upper,eval,dot_eval P strict w _ _ (List.nodup_finRange d),all]

theorem upper_cost (i : Fin r) : cost (upper (d := d) i) = 4*d+1 := by
  have l := dot_cost (r := r) (d := d) (.left i) (fun _ => rfl) (List.finRange d)
  have u := dot_cost (r := r) (d := d) (.right i) (fun _ => rfl) (List.finRange d)
  simp only [upper,cost,l,u,List.length_finRange]
  omega

def check : Bool :=
  decide (0 < eval P strict w .denominator) &&
    decide (∀ i, eval P strict w (lower i) ≤ eval P strict w (upper i))

theorem check_eq : check P strict w = verify P strict w := by
  have low (i : Fin r) : eval P strict w (lower i) =
      den w * P.rhs i + margin strict i := rfl
  have pos : eval P strict w .denominator = den w := rfl
  simp [check,verify,accept,low,upper_eval,pos]

/-- One positivity comparison followed by one scalar comparison per row. -/
def operations (d r : ℕ) : ℕ :=
  1 + ∑ i : Fin r, (cost (lower (d := d) i) + cost (upper (d := d) i) + 1)

theorem operations_eq (d r : ℕ) : operations d r = 1 + r * (4*d+4) := by
  have step (i : Fin r) : cost (lower (d := d) i) + cost (upper (d := d) i) + 1 = 4*d+4 := by
    rw [upper_cost]
    change 2 + (4*d+1) + 1 = _
    omega
  simp only [operations,step,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end Expr
end SLC.FixedCert
