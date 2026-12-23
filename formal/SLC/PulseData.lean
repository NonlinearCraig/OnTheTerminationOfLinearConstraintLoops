import SLC.TourWord

/-! Register correctness for the constant-capacity operations. -/
namespace SLC.Physical

open SLC.TrialProgram (Cell)
open SLC.Clocks (Balance balance_append balance_block)
open SLC.CountPulse (Act Fits Ready update)
open SLC.Machine (Pair)
open SLC.Phases (Phase)
open List (replicate)

variable {R : Type} {n : ℕ}

def scratch (R : Type) (x : CountPulse.Store) : TrialProgram.Store R
  | .scratch i => x i
  | _ => 0

def callDuo (R : Type) (b : ℤ) (o : Act) : Duo R :=
  ⟨.stay,.stay,pulse o false b,pulse o true b,fun _ => rfl⟩

def zone (n : ℕ) (u v w : ℤ) := (u :: replicate (n-1) v) ++ replicate n w

def channel (val : Pair → ℤ) (o : Act) (j : Cell R) (n : ℕ) :=
  zone n (val (delta o j false true)) (val (delta o j false false))
    (val (delta o j true false))

theorem row_eq (r : ℕ) (a b : ℤ) : row r a b b = a :: replicate (r+3) b := by
  unfold row
  rw [show [b,b,b] = replicate 3 b by rfl,List.replicate_append_replicate]

theorem channels (b : ℤ) (o : Act) (q : Phase) (j : Cell R) (hn : 4 ≤ n) :
    let w := (callDuo R b o).actual q n
    w.map (fun e => (e.delta j).c) = channel Pair.c o j n ∧
    w.map (fun e => (e.delta j).r) = channel Pair.r o j n := by
  have second : delta o j true true = delta o j true false := by
    cases j <;> cases o <;> rfl
  simp only [Duo.actual, Duo.pair, callDuo, TrialClock.step, List.map_append,
    (strip_data _ _ _ j _).1, (strip_data _ _ _ j _).2,
    Pattern.c, Pattern.r, pulse, second, row_eq, channel, zone,
    show n - 4 + 3 = n-1 by omega]
  have eq (d : ℤ) : d :: replicate (n-1) d = replicate n d := by
    rw [← List.replicate_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  simp only [eq, true_and]

private theorem balance_zone (n : ℕ) (x u v w y : ℤ) :
    Balance x (zone n u v w) y ↔
      0 ≤ x ∧ 0 ≤ x+u ∧ 0 ≤ x+u+(n-1:ℕ)*v ∧ 0 ≤ y ∧ y = x+u+(n-1:ℕ)*v+n*w := by
  simp only [zone,balance_append,Balance,balance_block]
  constructor
  · rintro ⟨m,h,g⟩
    omega
  · intro h
    exact ⟨x+u+(n-1:ℕ)*v,by omega⟩

def Allows (n : ℕ) (x : CountPulse.Store) (o : Act) : Cell R → Prop
  | .scratch i =>
    match o with
    | .inc j => i = j → x i < n
    | .dec j => i = j → 0 < x i
    | .full j => i = j → x i = n
    | .empty j => i = j → x i = 0
    | .idle => True
  | _ => True

private theorem allowed (n : ℕ) (x : CountPulse.Store) (o : Act) :
    (∀ j : Cell R, Allows n x o j) ↔ Ready n x o := by
  cases o <;> simp only [Ready]
  all_goals
    constructor
    · intro h
      first | trivial | exact h (.scratch _) rfl
    · intro h j
      cases j <;> simp [Allows] <;> grind

set_option maxHeartbeats 800000 in
private theorem pair_transfer (o : Act) (j : Cell R) (x : CountPulse.Store) (y : Pair)
    (hn : 4 ≤ n) (hx : Fits n x) :
    let start := Machine.encode n (scratch R x j)
    (Balance start.c (channel Pair.c o j n) y.c ∧ Balance start.r (channel Pair.r o j n) y.r)
      ↔ Allows n x o j ∧ y = Machine.encode n (scratch R (update x o) j) := by
  cases y
  cases j with
  | scratch i =>
    have := hx i
    cases o <;> simp only [channel, balance_zone, delta, Machine.encode,
      scratch, Allows, update, Function.update_apply, Pair.mk.injEq, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.false_eq_true, if_false, if_true] <;>
      (try split_ifs) <;> subst_vars <;> simp <;> omega
  | _ =>
    simp only [channel, balance_zone, delta, Machine.encode, scratch, Allows, Pair.mk.injEq]
    all_goals simp; omega

theorem pulse_iff (b : ℤ) (o : Act) (q : Phase) (x : CountPulse.Store) (y : Bank R)
    (hn : 4 ≤ n) (hx : Fits n x) :
    Counters (enc n (scratch R x)) ((callDuo R b o).actual q n) y ↔
      Ready n x o ∧ y = enc n (scratch R (update x o)) := by
  simp only [Counters, (channels b o q _ hn).1,(channels b o q _ hn).2,enc,
    pair_transfer o _ x _ hn hx,forall_and,allowed,funext_iff]

theorem pulse_signed (a : R) (p B : ℕ) (b : ℤ) (o : Act) (q : Phase) (x : CountPulse.Store)
    (hn : 4 ≤ n) :
    Signed a p B (enc n (scratch R x)) ((callDuo R b o).actual q n) := by
  have same (e : Letter R) (he : e ∈ (callDuo R b o).actual q n) : e.sign = 1 := by
    have h : (1:ℤ) = e.sign := by
      have mem : e.sign ∈ ((callDuo R b o).actual q n).map Letter.sign := List.mem_map.mpr ⟨e,he,rfl⟩
      simp [Duo.actual,Duo.pair,callDuo,strip_sign,pulse] at mem
      grind
    exact h.symm
  intro k h
  rw [same _ (List.getElem_mem h)]
  cases k <;> simp [value,(channels b o q _ hn).1,channel,delta,enc,Machine.encode,scratch,zone]

theorem balance_value {w : List ℤ} {x y : ℤ} (h : Balance x w y) : y = x+w.sum := by
  induction w generalizing x with
  | nil => simpa using h.2
  | cons a w ih => rw [List.sum_cons, ← add_assoc]; exact ih h.2

private lemma zone_sum (n k : ℕ) (u v w : ℤ) :
    ((zone n u v w).take (k+1)).sum =
      u + (min k (n-1) : ℕ) * v + (min (k-(n-1)) n : ℕ) * w := by
  simp [zone,List.take_append,add_assoc]

private theorem prefix_cost (o : Act) (j : Cell R) (n k : ℕ) :
    ((channel Pair.c o j n).take k).sum + ((channel Pair.r o j n).take k).sum ≤ 0 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [channel,zone_sum]
    have le : min (k-(n-1)) n ≤ min k (n-1) + 1 := by omega
    cases j with
    | scratch i =>
      cases o <;> simp [delta] <;> split_ifs <;> simp <;> omega
    | _ => simp [delta]

theorem pulse_bound (b : ℤ) (o : Act) (q : Phase) (x : CountPulse.Store) (hn : 4 ≤ n) :
    RegisterBound n (enc n (scratch R x)) ((callDuo R b o).actual q n) := by
  intro k y h j
  have c := balance_value (h j).1
  have d := balance_value (h j).2
  rw [List.map_take,(channels b o q j hn).1] at c
  rw [List.map_take,(channels b o q j hn).2] at d
  simp only [enc,Machine.encode] at c d
  have := prefix_cost o j n k
  omega

end SLC.Physical
