import SLC.UniversalPrim
import SLC.Source
import Mathlib.Tactic.DeriveFintype

/-!
# Unbounded search

A finite controller reruns a total primitive recursive test for
successive bounds. The first register holds the input, the second
the current bound. The test writes its answer to the third register.
-/

namespace SLC.Universal

open SLC.Register
open Nat.Partrec (Code)

variable {L : Type} {M : Program L}

/-- A decreasing fuel parameter lets us reason backwards through a loop
without assuming that a self-referential halting equation has a unique solution. -/
def Within (M : Program L) : ℕ → L → Store → Prop
  | 0, _, _ => False
  | k+1, q, s =>
    match M q with
    | .halt => True
    | .inc i l => Within M k l (bump s i)
    | .branch i z p =>
      if s i = 0 then Within M k z s else Within M k p (dec s i)

theorem halts_within {q : L} {s : Store} (h : Halts M q s) : ∃ k, Within M k q s := by
  induction h with
  | done op => exact ⟨1, by simp [Within,op]⟩
  | inc op _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1, by simpa only [Within,op,bump] using hk⟩
  | zero op h _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1, by simpa only [Within,op,if_pos h] using hk⟩
  | pos op h _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1, by simpa only [Within,op,if_neg (Nat.ne_of_gt h),dec] using hk⟩

theorem Route.remaining {q r : L} {s t : Store} (path : Route M q s r t)
    (k : ℕ) (h : Within M k q s) : ∃ j ≤ k, Within M j r t := by
  induction path generalizing k with
  | nil => exact ⟨_,le_rfl,h⟩
  | inc op _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [Within,op] at h
      obtain ⟨j,hj,g⟩ := ih k h
      exact ⟨j,by omega,g⟩
  | zero op hz _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [Within,op,if_pos hz] at h
      obtain ⟨j,hj,g⟩ := ih k h
      exact ⟨j,by omega,g⟩
  | pos op hp _ ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [Within,op,if_neg (Nat.ne_of_gt hp)] at h
      obtain ⟨j,hj,g⟩ := ih k h
      exact ⟨j,by omega,g⟩

inductive Scan (L : Type) where
  | inner (l : L)
  | test
  | more
  | stop
  deriving Fintype

def embed : Option L → Scan L
  | none => .test
  | some i => .inner i

def scanner (P : Fragment) : Program (Scan P.Lab)
  | .inner i => rename embed (P.code i)
  | .test => .branch 2 .more .stop
  | .more => .inc 1 (embed P.entry)
  | .stop => .halt

variable {P : Fragment} {Q : Store → Store} {f : ℕ → ℕ → ℕ}

theorem test_path (hp : Implements P Q) (s : Store) :
    Route (scanner P) (embed P.entry) s .test (Q s) :=
  hp _ embed (fun _ => rfl) s

def Checks (Q : Store → Store) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ s, Q s 2 = f (s 0) (s 1) ∧ Q s 0 = s 0 ∧ Q s 1 = s 1

theorem scanner_sound (hp : Implements P Q) (hq : Checks Q f) (s : Store)
    (k : ℕ) (h : Within (scanner P) k (embed P.entry) s) :
    ∃ m, f (s 0) m ≠ 0 := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    obtain ⟨j,hj,rem⟩ := (test_path hp s).remaining k h
    obtain ⟨a,b,c⟩ := hq s
    by_cases hit : Q s 2 = 0
    · cases j with
      | zero => contradiction
      | succ j =>
        simp only [Within,scanner,if_pos hit] at rem
        cases j with
        | zero => contradiction
        | succ j =>
          simp only [Within,scanner] at rem
          have go := ih j (by omega) _ rem
          simpa [bump,b] using go
    · exact ⟨s 1,by rwa [← a]⟩

theorem scanner_complete (hp : Implements P Q) (hq : Checks Q f) (s : Store)
    (k : ℕ) (h : f (s 0) (s 1 + k) ≠ 0) : Halts (scanner P) (embed P.entry) s := by
  induction k generalizing s with
  | zero =>
    apply (test_path hp s).halts
    exact .pos (by rfl : scanner P .test = .branch 2 .more .stop)
      (by rw [(hq s).1]; exact Nat.pos_of_ne_zero h) (.done rfl)
  | succ k ih =>
    apply (test_path hp s).halts
    by_cases hit : Q s 2 = 0
    · apply Halts.zero (by rfl : scanner P .test = .branch 2 .more .stop) hit
      apply Halts.inc (by rfl : scanner P .more = .inc 1 (embed P.entry))
      apply ih
      simpa only [Function.update_self,Function.update_of_ne (by decide : (0:ℕ) ≠ 1),
        (hq s).2.1,(hq s).2.2,show s 1 + 1 + k = s 1 + k.succ by omega] using h
    · exact .pos (by rfl : scanner P .test = .branch 2 .more .stop)
        (Nat.pos_of_ne_zero hit) (.done rfl)

theorem scanner_iff (hp : Implements P Q) (hq : Checks Q f) (n : ℕ) :
    Halts (scanner P) (embed P.entry) (input 0 n) ↔ ∃ m, f n m ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := halts_within h
    exact scanner_sound hp hq (input 0 n) k hk
  · rintro ⟨k,hk⟩
    exact scanner_complete hp hq _ k (by simpa [input] using hk)

def test (c : Code) (n k : ℕ) : ℕ :=
  bif (Code.evaln k c n).isSome then 1 else 0

theorem test_prim (c : Code) : Primrec₂ (test c) :=
  Primrec₂.mk ((Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))).cond
      (Primrec.const 1) (Primrec.const 0))

theorem test_iff (c : Code) (n : ℕ) : (∃ m, test c n m ≠ 0) ↔ (c.eval n).Dom := by
  rw [Source.halts_iff]
  apply exists_congr
  intro k
  unfold test
  cases (Code.evaln k c n).isSome <;> decide

/-- The program, including the bounded evaluator, is fixed before the
input is chosen. -/
theorem program_for_code (c : Code) :
    ∃ P : Fragment, ∀ n, Halts (scanner P) (embed P.entry) (input 0 n) ↔
      (c.eval n).Dom := by
  obtain ⟨Q,⟨P,hp⟩,hq⟩ := binary_program (test_prim c)
  exact ⟨P,fun n => (scanner_iff hp (f := test c) hq n).trans (test_iff c n)⟩

theorem program_for_re {D : ℕ → Prop} (h : REPred D) :
    ∃ P : Fragment, ∀ n, Halts (scanner P) (embed P.entry) (input 0 n) ↔ D n := by
  have h' := Partrec.map h (g := fun _ _ => (0:ℕ)) (Computable.const _).to₂
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h')
  obtain ⟨P,hp⟩ := program_for_code c
  refine ⟨P,fun n => ?_⟩
  rw [hp,hc]
  change (∃ _ : D n, True) ↔ D n
  exact ⟨fun x => x.choose,fun h => ⟨h,trivial⟩⟩

end SLC.Universal
