import SLC.Universal

/-!
# The fixed machine with two unencoded inputs

The program number and the input are placed in distinct registers.
A fixed initial subroutine pairs the numbers, then an unbounded search
runs the bounded universal evaluator.
-/

namespace SLC.Universal

open SLC.Register
open Nat.Partrec (Code)
open Denumerable

variable {L K : Type}

def pairInput {R : Type} [DecidableEq R] (i j : R) (p e : ℕ) : R → ℕ :=
  fun r => if r = i then p else if r = j then e else 0

def lead (entry : K) : Option L → L ⊕ K
  | none => .inr entry
  | some l => .inl l

def attach (P : Fragment) (entry : K) (M : Program K) : Program (P.Lab ⊕ K)
  | .inl l => rename (lead entry) (P.code l)
  | .inr q => rename Sum.inr (M q)

theorem within_halts (M : Program L) (k : ℕ) (q : L) (s : Store)
    (h : Within M k q s) : Halts M q s := by
  induction k generalizing q s with
  | zero => contradiction
  | succ k ih =>
    cases op : M q with
    | halt => exact .done op
    | inc i d =>
      simp only [Within,op] at h
      exact .inc op (ih _ _ h)
    | branch i z p =>
      simp only [Within,op] at h
      split at h
      · next hz => exact .zero op hz (ih _ _ h)
      · next hp => exact .pos op (Nat.pos_of_ne_zero hp) (ih _ _ h)

theorem attach_iff {P : Fragment} {init : Store → Store}
    (ok : Implements P init) (entry : K) (M : Program K) (s : Store) :
    Halts (attach P entry M) (lead entry P.entry) s ↔ Halts M entry (init s) := by
  have path : Route (attach P entry M) (lead entry P.entry) s (.inr entry) (init s) :=
    ok _ (lead entry) (fun _ => rfl) s
  have same (k : ℕ) (q : K) (x : Store) :
      Within (attach P entry M) k (.inr q) x ↔ Within M k q x := by
    induction k generalizing q x with
    | zero => rfl
    | succ k ih =>
      rw [Within,Within,attach]
      cases M q <;> simp [rename,ih]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := halts_within h
    obtain ⟨j,_,hj⟩ := path.remaining k hk
    exact within_halts _ j _ _ ((same j _ _).mp hj)
  · intro h
    obtain ⟨k,hk⟩ := halts_within h
    exact path.halts (within_halts _ k _ _ ((same k _ _).mpr hk))

theorem setup :
    ∃ init, Computes init ∧ ∀ s, init s 0 = Nat.pair (s 0) (s 1) ∧ init s 1 = 0 := by
  obtain ⟨P,hp,p⟩ := binary_program Primrec₂.natPair
  refine ⟨_, (hp.then_do (computes_replace 2 0)).then_do (computes_clear 1), fun s => ?_⟩
  simp [clear,replace_out,(p s).1]

theorem pair_tape :
    ∃ (L : Type) (_ : Fintype L) (M : Program L) (pc : L),
      ∀ p e, Halts M pc (pairInput 0 1 p e) ↔ ¬ Source.Diverges p e := by
  let universal (n : ℕ) := (ofNat Code n.unpair.1).eval n.unpair.2
  have hu : Partrec universal :=
    Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hu)
  obtain ⟨Q,⟨P,op⟩,hq⟩ := binary_program (test_prim c)
  obtain ⟨init,⟨A,ha⟩,hinit⟩ := setup
  let entry := embed P.entry
  refine ⟨A.Lab ⊕ Scan P.Lab,inferInstance,attach A entry (scanner P),
    lead entry A.entry,fun p e => ?_⟩
  rw [attach_iff ha]
  let s := init (pairInput 0 1 p e)
  have h0 : s 0 = Nat.pair p e := (hinit _).1
  have h1 : s 1 = 0 := (hinit _).2
  have testEq : (∃ m, test c (s 0) m ≠ 0) ↔ ¬ Source.Diverges p e := by
    rw [test_iff,h0,hc]
    simp [universal,Source.Diverges]
  refine Iff.trans ?_ testEq
  constructor
  · intro h
    obtain ⟨k,hk⟩ := halts_within h
    exact scanner_sound op (f := test c) hq s k hk
  · rintro ⟨k,hk⟩
    exact scanner_complete op (f := test c) hq s k (by simpa [h1] using hk)

/-- Both initial values are arbitrary natural numbers. Every other
register starts at zero. -/
theorem exists_pair :
    ∃ (R L : Type) (_ : Fintype R) (_ : Fintype L) (de : DecidableEq R)
      (M : L → Instr R L) (pc : L) (i j : R), i ≠ j ∧
      ∀ p e, @Halts R L de M pc (@pairInput R de i j p e) ↔ ¬ Source.Diverges p e := by
  obtain ⟨L,fl,M,pc,h⟩ := pair_tape
  let w := limit M + 1
  have bound : ∀ q, used (M q) ≤ w := fun q => (limit_ge M q).trans (Nat.le_succ _)
  let i : Fin (w+1) := ⟨0,by omega⟩
  let j : Fin (w+1) := ⟨1,by unfold w; omega⟩
  refine ⟨Fin (w+1),L,inferInstance,fl,inferInstance,lower w M, pc,i,j,?_,fun p e => ?_⟩
  · intro eq
    have bad : (0:ℕ) = 1 := congrArg Fin.val eq
    contradiction
  · have same : pairInput i j p e = restrict w (pairInput 0 1 p e) := by
      funext u
      have hi : u = i ↔ u.val = 0 := Fin.ext_iff
      have hj : u = j ↔ u.val = 1 := Fin.ext_iff
      simp only [restrict,pairInput,hi,hj]
    rw [same,lower_iff bound]
    exact h p e

end SLC.Universal
