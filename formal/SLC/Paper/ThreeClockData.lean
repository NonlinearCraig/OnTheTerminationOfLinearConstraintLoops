import SLC.Budgets

/-!
# Appendix B, three-clock data

Adapted from the project's programs/rc3-lean/Data.lean. A word checks
its source states. The binary graph below checks both endpoints.
-/

namespace RC3

/-- Integer positions, signed velocity, remaining quota. -/
structure Cl where
  x : Int
  v : Int
  y : Int
  deriving DecidableEq, Repr

structure Acc where
  a : Int
  b : Int
  deriving DecidableEq, Repr

structure Reg where
  c : Int
  r : Int
  deriving DecidableEq, Repr

/-- The last two components are the two registers with their complements. -/
structure Quad (α β : Type) where
  i : α
  j : α
  k : α
  z : β
  w : β
  deriving DecidableEq, Repr

abbrev X := Quad Cl Reg
abbrev D := Quad Acc Reg

def clOK (p : Cl) : Prop := 0 ≤ p.x ∧ 0 ≤ p.y
def regOK (p : Reg) : Prop := 0 ≤ p.c ∧ 0 ≤ p.r

def ok (p : X) : Prop :=
  clOK p.i ∧ clOK p.j ∧ clOK p.k ∧ regOK p.z ∧ regOK p.w

def cp (p : Cl) (d : Acc) (n : Nat) : Cl :=
  let t : Int := n
  ⟨p.x + 2*t*p.v + t*t*d.a, p.v + t*d.a, p.y + t*d.b⟩

def rp (p d : Reg) (n : Nat) : Reg :=
  ⟨p.c + (n:Int)*d.c, p.r + (n:Int)*d.r⟩

def power (p : X) (d : D) (n : Nat) : X :=
  ⟨cp p.i d.i n, cp p.j d.j n, cp p.k d.k n, rp p.z d.z n, rp p.w d.w n⟩
def adv (p : X) (d : D) : X := power p d 1

def cz : Cl := ⟨0,0,0⟩
def rz : Reg := ⟨0,0⟩
def az : Acc := ⟨0,0⟩
def blank : X := ⟨cz,cz,cz,rz,rz⟩
def idle : D := ⟨az,az,az,rz,rz⟩

@[simp] theorem power_zero (p : X) (d : D) : power p d 0 = p := by
  simp [power, cp, rp]
@[simp] theorem power_succ (p : X) (d : D) (t : Nat) :
    adv (power p d t) d = power p d (t+1) := by
  have h (c : Cl) (a : Acc) : cp (cp c a t) a 1 = cp c a (t+1) := by
    simp [cp]; grind
  have g (c a : Reg) : rp (rp c a t) a 1 = rp c a (t+1) := by
    simp [rp]; grind
  unfold adv
  simp only [power, h, g]

theorem ok_blank : ok blank := by
  simp [ok,blank,clOK,regOK,cz,rz]
theorem idle_blank : adv blank idle = blank := by rfl

def bounded (d : D) : Prop := d.i.a ≤ 1 ∧ d.j.a ≤ 1 ∧ d.k.a ≤ 1
def future (c : Cl) : Prop :=
  ∀ t : Nat, 0 ≤ c.x + 2*(t:Int)*c.v + (t:Int)*t
def safe (p : X) : Prop := future p.i ∧ future p.j ∧ future p.k

theorem safe_blank : safe blank := by
  have h : future cz := by
    intro t
    simp [cz]
    exact Int.mul_nonneg (by omega) (by omega)
  exact ⟨h,h,h⟩

theorem prevSafe {p : X} {d : D} (b : bounded d) (o : ok p)
    (f : safe (adv p d)) : safe p := by
  have step (c : Cl) (a : Acc) (hc : clOK c) (ha : a.a ≤ 1)
      (hf : future (cp c a 1)) : future c := by
    intro n
    cases n with
    | zero => simpa using hc.1
    | succ n =>
      have t := hf n
      have t' : 0 ≤ (2*(n:Int)+1)*(1-a.a) := Int.mul_nonneg (by omega) (by omega)
      simp [cp] at t
      push_cast
      grind
  exact ⟨step _ _ o.1 b.1 f.1, step _ _ o.2.1 b.2.1 f.2.1, step _ _ o.2.2.1 b.2.2 f.2.2⟩

inductive Tok where
  | one : D → Tok
  | plus : D → Tok
  deriving DecidableEq, Repr

def Tok.cmd : Tok → D
  | one d | plus d => d

abbrev Word := List Tok

/-- A finite segment requires the guard at each source. The next segment checks
the final point. A plus token executes a nonempty run, with no silent edges. -/
inductive Exec : Word → X → X → Prop where
  | nil (x : X) : Exec [] x x
  | step {a : Tok} {l : Word} {x y : X} : ok x → Exec l (adv x a.cmd) y → Exec (a::l) x y
  | loop {d : D} {l : Word} {x y : X} :
      ok x → Exec (.plus d :: l) (adv x d) y → Exec (.plus d :: l) x y

def Caps (l : Word) := ∀ a ∈ l, bounded a.cmd

theorem safe_of_exec {l : Word} {x y : X} (h : Exec l x y)
    (b : Caps l) (fy : safe y) : safe x := by
  induction h with
  | nil => exact fy
  | step ox _ ih =>
    exact prevSafe (b _ (.head _)) ox (ih (fun a ha => b a (.tail _ ha)) fy)
  | loop ox _ ih => exact prevSafe (b _ (.head _)) ox (ih b fy)

theorem execCat {u v : Word} {x y z : X} (h : Exec u x y) (k : Exec v y z) :
    Exec (u ++ v) x z := by
  induction h with
  | nil => exact k
  | step o _ ih => exact .step o (ih k)
  | loop o _ ih => exact .loop o (ih k)

def Batch (d : D) (x : X) (n : Nat) := ∀ k < n, ok (power x d k)

theorem batch_iff {d : D} {l : Word} {x y : X} :
    Exec (.plus d :: l) x y ↔
      ∃ n : Nat, 0 < n ∧ Batch d x n ∧ Exec l (power x d n) y := by
  constructor
  · intro h
    generalize he : Tok.plus d :: l = w at h
    induction h with
    | nil => contradiction
    | step o k _ =>
      cases he
      exact ⟨1, Nat.zero_lt_succ _, fun t ht => by
        obtain rfl : t = 0 := by omega
        simpa using o, k⟩
    | @loop d1 l1 x _ o k ih =>
      cases he
      obtain ⟨n, hn, b, e⟩ := ih rfl
      have add (i : Nat) : power (adv x d) d i = power x d (i+1) := by
        induction i with
        | zero => simp [adv]
        | succ i hi => rw [← power_succ, hi, power_succ]
      refine ⟨n+1, by omega, ?_, by rw [← add]; exact e⟩
      intro i hi
      cases i with
      | zero => simpa using o
      | succ i => rw [← add]; exact b i (by omega)
  · rintro ⟨n, hn, b, e⟩
    suffices ∀ i, i < n → Exec (.plus d :: l) (power x d i) y by
      simpa using this 0 hn
    intro i hi
    have tail (k : Nat) (j : Nat) (sum : j+k+1 = n) :
        Exec (.plus d :: l) (power x d j) y := by
      induction k generalizing j with
      | zero =>
        apply Exec.step (b j (by omega))
        change Exec l (adv (power x d j) d) y
        rw [power_succ, show j+1 = n by omega]; exact e
      | succ k ih =>
        apply Exec.loop (b j (by omega))
        rw [power_succ]; exact ih _ (by omega)
    exact tail (n-i-1) i (by omega)

def Small (z : Int) : Prop := -2 ≤ z ∧ z ≤ 1

def SmallDelta (d : D) : Prop :=
  Small d.i.a ∧ Small d.i.b ∧ Small d.j.a ∧ Small d.j.b ∧
  Small d.k.a ∧ Small d.k.b ∧ Small d.z.c ∧ Small d.z.r ∧ Small d.w.c ∧ Small d.w.r

def Edge {V : Type} (step : V → Bool → V × D) (x y : V × X) : Prop :=
  ∃ b, (step x.1 b).1 = y.1 ∧ ok x.2 ∧ ok y.2 ∧ adv x.2 (step x.1 b).2 = y.2

end RC3
