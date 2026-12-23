import SLC.TrialProgramControl

/-!
# Clearing all registers, including auxiliaries and scratch space

We visit the cells in descending order of the fixed numbering. Only a
truthful final zero test can leave the loop at a cell. The final bridge
is included in the operation count but is not itself a clearing test.
-/

namespace SLC.TrialProgram

open Finset

variable {R L : Type} {n p B : ℕ}

def Good (B : ℕ) (x : Store R) : Prop := x .alpha ≤ B ∧ x .c = 0

theorem Good.guard {x : Store R} (h : Good B x) (a : R) (p : ℕ) :
    Guard a p B 1 x := by
  exact ⟨h.1, by rw [h.2]; omega⟩

variable [DecidableEq R]

theorem Good.down {x : Store R} (h : Good B x) (j : Cell R) :
    Good B (next (.down j) x) := by
  obtain ⟨hb,hc⟩ := h
  simp only [Good,next,Function.update_apply]
  split_ifs <;> grind

variable [Fintype R]

def mass (x : Store R) : ℕ :=
  (∑ i, x (.reg i)) + x .alpha + x .c + ∑ j, x (.scratch j)

theorem mass_down (x : Store R) (j : Cell R) (h : 0 < x j) :
    mass x = mass (next (.down j) x) + 1 := by
  let y := next (.down j) x
  have e (i : Cell R) : x i = y i + if i = j then 1 else 0 := by
    by_cases eq : i = j
    · subst i; simp [y,next]; omega
    · simp [y,next,eq]
  have a : (∑ i, x (.reg i)) = ∑ i, (y (.reg i) + if Cell.reg i = j then 1 else 0) :=
    sum_congr rfl fun i _ => e _
  have b : (∑ i, x (.scratch i)) = ∑ i, (y (.scratch i) + if Cell.scratch i = j then 1 else 0) :=
    sum_congr rfl fun i _ => e _
  change mass x = mass y + 1
  unfold mass
  rw [a,b,e .alpha,e .c]
  cases j <;> simp [sum_add_distrib] <;> omega

variable (P : Program R L n)

/-- The clearing section always finishes from a state with c = 0 and
bounded alpha. Every completed word uses exactly the same number of
decrements, tests and bridge operations. -/
structure Clears (p B k : ℕ) (hk : k ≤ n) (x : Store R) : Prop where
  finish : ∃ w, Run P p B (clearAt k hk) x w 0
  exact_run : ∀ {w y}, Run P p B (clearAt k hk) x w y →
    y = 0 ∧ stats w = ⟨0,0,0,mass x⟩ ∧ w.length = mass x + k + 1

theorem clearing (p B k : ℕ) (hk : k ≤ n) (x : Store R) (hg : Good B x)
    (high : ∀ i : Fin n, k ≤ i.val → x (P.order i) = 0) :
    Clears P p B k hk x := by
  cases k with
  | zero =>
    have hzero : x = 0 := by
      funext j
      obtain ⟨i,rfl⟩ := P.order.surjective j
      exact high i (Nat.zero_le _)
    subst x
    constructor
    · exact ⟨[.bridge],.more .bridge ⟨trivial,hg.guard _ _,hg.guard _ _⟩ .done⟩
    · intro w y path
      change Run P p B .bridge _ w y at path
      cases path with
      | more edge _ tail =>
        cases edge
        cases tail with
        | done => simp [stats,note,next,mass]
        | more e _ _ => cases e
  | succ k =>
    let i : Fin n := ⟨k,hk⟩
    let j := P.order i
    by_cases hz : x j = 0
    · have passed (r : Fin n) (hr : k ≤ r.val) : x (P.order r) = 0 := by
        rcases hr.eq_or_lt with e|e
        · have eq : r = i := Fin.ext e.symm
          rw [eq]
          exact hz
        · exact high _ e
      have t := clearing p B k (by omega) x hg passed
      constructor
      · obtain ⟨w,run⟩ := t.finish
        exact ⟨_,.more (.leave (i := i)) ⟨hz,hg.guard _ _,hg.guard _ _⟩ run⟩
      · intro w y path
        change Run P p B (.clear i) _ w y at path
        cases path with
        | more edge ok tail =>
          cases edge with
          | down =>
            have : 0 < x j := ok.1
            omega
          | leave =>
            obtain ⟨hy,hs,hl⟩ := t.exact_run tail
            exact ⟨hy,hs,by rw [List.length_cons,hl]; omega⟩
    · have pos := Nat.pos_of_ne_zero hz
      let z := next (.down j) x
      have hz' : Good B z := hg.down j
      have passed (r : Fin n) (hr : k+1 ≤ r.val) : z (P.order r) = 0 := by
        have ne : P.order r ≠ j := fun e => by
          have he : r = i := P.order.injective e
          have : r.val = k := congrArg Fin.val he
          omega
        simp [z,next,ne,high r hr]
      have cost : mass x = mass z + 1 := mass_down x j pos
      have t := clearing p B (k+1) hk z hz' passed
      constructor
      · obtain ⟨w,run⟩ := t.finish
        exact ⟨_,.more (.down (i := i)) ⟨pos,hg.guard _ _,hz'.guard _ _⟩ run⟩
      · intro w y path
        change Run P p B (.clear i) _ w y at path
        cases path with
        | more edge ok tail =>
          cases edge with
          | down =>
            obtain ⟨hy,hs,hl⟩ := t.exact_run tail
            exact ⟨hy,by rw [stats,hs,cost]; rfl, by rw [List.length_cons,hl,cost]; omega⟩
          | leave => exact False.elim (hz ok.1)
termination_by k + mass x
decreasing_by all_goals dsimp +zetaDelta at *; omega

end SLC.TrialProgram
