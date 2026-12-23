import SLC.Paper.TimedRowsForms

/-!
# Compiling the linear constraints in Lemma 53

The compiler outputs integer matrices. Five clock inequalities accompany
the signed versions of the original rows and the register checks. The
update has no offset. No matrix power is evaluated in the compiler.
-/

namespace SLC.TimedRows.System

open Form

variable (S : System)

abbrev Col := Fin 3 ⊕ Fin S.n ⊕ Fin S.m ⊕ S.Y
abbrev Row := Fin 5 ⊕ S.Test

def h : S.Col := .inl 0
def p : S.Col := .inl 1
def q : S.Col := .inl 2
def x (j : Fin S.n) : S.Col := .inr (.inl j)
def v (i : Fin S.m) : S.Col := .inr (.inr (.inl i))
def y (i : Fin S.m) (d : S.Local i) : S.Col := .inr (.inr (.inr ⟨i,d⟩))

def argForm (i : Fin S.m) : Form S.Col :=
  match (S.term i).arg with
  | none => num 1
  | some j => var (S.x j)

def residualForm : S.Request → Form S.Col
  | .inl ⟨i,j⟩ =>
    (var (S.y i j)).sub (scale ((S.term i).b j) (S.argForm i))
  | .inr (.inl i) =>
    (var (S.v i)).sub (weighted (S.term i).a (S.y i))
  | .inr (.inr r) =>
    (weighted (S.weight r) S.v).sub (num (S.rhs r))

def signedForm (t : S.Test) : Form S.Col :=
  if S.both t.1 && t.2 then scale (-1) (S.residualForm t.1) else S.residualForm t.1

def slackForm (e : ℕ) : Form S.Col :=
  ((var S.q).sub (scale (2*e) (var S.p))).add (scale ((e : ℤ)^2) (var S.h))

def clockGuard : Fin 5 → Form S.Col :=
  ![(num 1).sub (var S.h),scale (-1) (var S.p),
    (var S.p).sub (scale S.k (var S.h)),scale (-1) (var S.q),
    (var S.q).sub (scale S.k (var S.p))]

def guards : S.Row → Form S.Col
  | .inl i => S.clockGuard i
  | .inr t => (S.signedForm t).sub (S.slackForm (S.time t))

def clockUpdate : Fin 3 → Form S.Col :=
  ![var S.h,(var S.p).add (var S.h),((var S.q).add (scale 2 (var S.p))).add (var S.h)]

def updates : S.Col → Form S.Col
  | .inl j => S.clockUpdate j
  | .inr (.inl j) => var (S.x j)
  | .inr (.inr (.inl i)) => var (S.v i)
  | .inr (.inr (.inr ⟨i,j⟩)) => weighted ((S.term i).M j) (S.y i)

def compile : Program S.Col S.Row := ⟨S.updates,S.guards⟩

variable {K : Type}

abbrev State (K : Type) := Clock K × S.Data K

def pack (z : S.State K) : S.Col → K
  | .inl i => ![z.1.h,z.1.p,z.1.q] i
  | .inr (.inl j) => z.2.x j
  | .inr (.inr (.inl i)) => z.2.v i
  | .inr (.inr (.inr ⟨i,j⟩)) => z.2.y i j

def unpack (w : S.Col → K) : S.State K :=
  (⟨w S.h,w S.p,w S.q⟩,⟨fun j => w (S.x j),fun i => w (S.v i),fun i j => w (S.y i j)⟩)

@[simp] theorem unpack_pack (z : S.State K) : S.unpack (S.pack z) = z := rfl

@[simp] theorem pack_unpack (w : S.Col → K) : S.pack (S.unpack w) = w := by
  funext i
  rcases i with (j|j|j|⟨i,j⟩)
  · fin_cases j <;> rfl
  all_goals rfl

theorem pack_injective : Function.Injective (S.pack (K := K)) :=
  Function.LeftInverse.injective S.unpack_pack

variable [CommRing K]

theorem eval_arg (i : Fin S.m) (z : S.State K) :
    (S.argForm i).eval (S.pack z) = (S.term i).input z.2.x := by
  unfold argForm Block.input
  cases (S.term i).arg <;> simp [pack,x]

theorem eval_residual (r : S.Request) (z : S.State K) :
    (S.residualForm r).eval (S.pack z) = S.residual r z.2 := by
  rcases r with (⟨i,j⟩|i|r)
  · simp only [residualForm,eval_sub,eval_var,eval_scale,eval_arg]
    rfl
  · simp only [residualForm,eval_sub,eval_var,eval_weighted]
    rfl
  · simp only [residualForm,eval_sub,eval_weighted,eval_num]
    rfl

theorem eval_signed (t : S.Test) (z : S.State K) :
    (S.signedForm t).eval (S.pack z) = S.test t z.2 := by
  unfold signedForm test
  split <;> simp [eval_residual]

theorem eval_slack (e : ℕ) (z : S.State K) :
    (S.slackForm e).eval (S.pack z) = z.1.slack e := by
  simp [slackForm,Clock.slack,pack,h,p,q]

theorem eval_updates (z : S.State K) :
    (fun c => (S.updates c).eval (S.pack z)) = S.pack (z.1.tick,S.step z.2) := by
  funext c
  rcases c with (j|j|i|⟨i,j⟩)
  · fin_cases j <;> simp [updates,clockUpdate,pack,h,p,q,Clock.tick]
  · exact eval_var _ _
  · exact eval_var _ _
  · exact eval_weighted _ _ _

theorem update_zero (c : S.Col) : (S.updates c).offset = 0 := by
  rcases c with (j|j|i|⟨i,j⟩)
  · fin_cases j <;> rfl
  all_goals rfl

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem clock_guard_iff (z : S.State K) :
    (∀ i, (S.clockGuard i).eval (S.pack z) ≤ 0) ↔ Clock.valid S.k z.1 := by
  constructor
  · intro g
    have a := g 0
    have b := g 1
    have c := g 2
    have d := g 3
    have e := g 4
    simp [clockGuard,pack,h,p,q] at a b c d e
    exact ⟨a,b,c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩ i
    fin_cases i <;> simp [clockGuard,pack,h,p,q,a,b,c,d,e]

theorem guard_iff (z : S.State K) :
    (∀ i, (S.guards i).eval (S.pack z) ≤ 0) ↔
      Clock.valid S.k z.1 ∧ ∀ t, S.test t z.2 ≤ z.1.slack (S.time t) := by
  rw [← S.clock_guard_iff z]
  constructor
  · intro g
    exact ⟨fun i => g (.inl i),fun t => by
      simpa [guards,eval_signed,eval_slack] using g (.inr t)⟩
  · rintro ⟨clk,test⟩ (i|t)
    · exact clk i
    · simpa [guards,eval_signed,eval_slack] using test t

theorem compile_iff (z w : S.State K) :
    S.compile.Edge (S.pack z) (S.pack w) ↔ S.relation z w := by
  change ((∀ i, (S.guards i).eval (S.pack z) ≤ 0) ∧
    ∀ c, S.pack w c = (S.updates c).eval (S.pack z)) ↔ _
  rw [guard_iff,← funext_iff,S.eval_updates,S.pack_injective.eq_iff]
  simp only [relation,clocked,and_assoc]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,rfl,rfl⟩
  · rintro ⟨a,b,hc,hd⟩
    exact ⟨a,b,Prod.ext hc hd⟩

/-- Exact list of possible path lengths for the concrete output matrices. -/
theorem compile_path (m : ℕ) : Path (S.compile.Edge (K := K)) m ↔
    m ≤ S.k ∨ m = S.k+1 ∧ S.Feasible K := by
  rw [← S.path_iff]
  constructor
  · rintro ⟨w,g⟩
    refine ⟨fun j => S.unpack (w j),fun j hj => (S.compile_iff _ _).mp ?_⟩
    simpa only [pack_unpack] using g j hj
  · rintro ⟨z,g⟩
    exact ⟨fun j => S.pack (z j),fun j hj => (S.compile_iff _ _).mpr (g j hj)⟩

theorem runtime_yes :
    Runtime (S.compile.Edge (K := K)) (S.k+1) ↔ S.Feasible K := by
  constructor
  · intro t
    exact ((S.compile_path _).mp t.1).resolve_left (by omega) |>.2
  · intro yes
    refine ⟨(S.compile_path _).mpr (Or.inr ⟨rfl,yes⟩),fun m p => ?_⟩
    rcases (S.compile_path _).mp p with h|⟨h,_⟩ <;> omega

theorem runtime_no :
    Runtime (S.compile.Edge (K := K)) S.k ↔ ¬ S.Feasible K := by
  constructor
  · intro t yes
    have h := t.2 _ (S.runtime_yes.mpr yes).1
    omega
  · intro no
    refine ⟨(S.compile_path _).mpr (Or.inl le_rfl),fun m p => ?_⟩
    exact ((S.compile_path _).mp p).resolve_right (fun h => no h.2)

end SLC.TimedRows.System
