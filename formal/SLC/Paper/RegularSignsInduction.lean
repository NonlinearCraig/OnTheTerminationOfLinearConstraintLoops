import SLC.Paper.RegularSignsDominance

/-!
# Support induction for the existence part of Lemma 65

The one remaining rate constraint is isolated as an explicit smaller
problem. It requires a weighted-summable system to have a realization
whose rates are strictly below the weight parameter. The ordinary
existence problem on the same number of columns is available at that
stage, including after changing the polynomial matrix.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
open RegularSigns.Polynomial (BoundedSum)
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def Input (T : I → J → ℝ[X]) (x : J → Seq) : Prop :=
  Kernel T x ∧ (∀ j n, 0 ≤ x j n) ∧ ∀ j N, ∃ n ≥ N, 0 < x j n

def Ordinary (I J : Type) [Fintype J] : Prop :=
  ∀ (T : I → J → ℝ[X]) (x : J → Seq), Input T x → ∃ t, Witness T x t

def Weighted (x : J → Seq) (r : ℝ) : Prop :=
  ∀ j, BoundedSum (fun n => r⁻¹ ^ n * x j n)

/-- A smaller-dimensional obstruction with the ordinary existence
conclusion already known at that size. -/
def Obstruction (I : Type) (n : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L < n ∧ Ordinary I L ∧
    ∃ (Q : I → L → ℝ[X]) (v : L → Seq) (r : ℝ), Input Q v ∧ 0 < r ∧ Weighted v r ∧
      ¬ ∃ t, Witness Q v t ∧ (∀ a ∈ t, a < r)

omit [Fintype I] in
private theorem empty [IsEmpty J] (T : I → J → ℝ[X]) (x : J → Seq) :
    Witness T x ∅ := by
  refine ⟨by simp,by simp,0,⟨0,by simp,by simp⟩,fun i => ?_,fun j => isEmptyElim j⟩
  simp [rows]

private theorem max_rate (C : ℝ) (t : Finset ℝ) :
    ∃ r : ℝ, C ≤ r ∧ ∀ a ∈ t, a < r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨C,le_rfl,by simp⟩
  | @insert a t _ ih =>
    obtain ⟨r,le,b⟩ := ih
    refine ⟨max r (a+1),le.trans (le_max_left _ _),fun s hs => ?_⟩
    rcases mem_insert.mp hs with rfl|hs
    · exact (lt_add_one _).trans_le (le_max_right _ _)
    exact (b _ hs).trans_le (le_max_left _ _)

private theorem step [Nonempty J] {n : ℕ} (hJ : Fintype.card J ≤ n)
    (small : ∀ (L : Type) [Fintype L], Fintype.card L < Fintype.card J → Ordinary I L)
    (no : ¬ Obstruction I n) : Ordinary I J := by
  classical
  intro T x input
  obtain ⟨P,ne,layer⟩ := first_layer T input.1 input.2.1 input.2.2
  have lt : Fintype.card (Rest P) < Fintype.card J := by
    obtain ⟨j,hj⟩ := ne
    exact Fintype.card_subtype_lt (p := fun j => ¬P j) (x := j) (not_not.mpr hj)
  obtain ⟨Q,down,lift⟩ := eliminate_subset T P
  have proj : Input Q (restrict P x) :=
    ⟨down x input.1,fun j => input.2.1 j.val,fun j => input.2.2 j.val⟩
  have ord := small (Rest P) lt
  rcases layer with ⟨C,hC,all⟩|⟨r,hr,piece,tail,div⟩
  · obtain ⟨t,w⟩ := ord Q _ proj
    obtain ⟨r,le,below⟩ := max_rate C t
    have big := hC.trans le
    exact ⟨_,combine ne (zero_lt_one.trans_le big) (all r le) (fun _ _ => big) lift w below⟩
  have weighted : Weighted (restrict P x) r := fun j => tail j.val j.property
  have capped : ∃ t, Witness Q (restrict P x) t ∧ (∀ a ∈ t, a < r) := by
    by_contra absent
    exact no ⟨Rest P,inferInstance,lt.trans_le hJ,ord,Q,restrict P x,r,proj,hr,weighted,absent⟩
  obtain ⟨t,w,below⟩ := capped
  exact ⟨_,combine ne hr piece div lift w below⟩

private theorem induction_bound {n : ℕ} (no : ¬ Obstruction I n) (m : ℕ) (le : m ≤ n) :
    ∀ (L : Type) [Fintype L], Fintype.card L ≤ m → Ordinary I L := by
  induction m with
  | zero =>
    intro L inst hL
    haveI : IsEmpty L := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
    exact fun T x _ => ⟨∅,empty T x⟩
  | succ m ih =>
    intro L inst hL
    cases isEmpty_or_nonempty L with
    | inl emptyL =>
      letI : IsEmpty L := emptyL
      exact fun T x _ => ⟨∅,empty T x⟩
    | inr nonemptyL =>
      letI : Nonempty L := nonemptyL
      exact step (hL.trans le) (fun R _ lt => ih (by omega) R (by omega)) no

/-- Unconditional reduction of the existence and rate-count assertions to
a strict upper-rate problem with strictly fewer columns. -/
theorem regularization_or_obstruction {T : I → J → ℝ[X]} {x : J → Seq} (input : Input T x) :
    (∃ t, Witness T x t) ∨ Obstruction I (Fintype.card J) := by
  by_cases h : Obstruction I (Fintype.card J)
  · exact .inr h
  exact .inl (induction_bound h _ le_rfl J le_rfl T x input)

/-- Induction interface for the remaining change-of-rate argument. -/
theorem regularization_of_compression
    (compress : ∀ (L : Type) [Fintype L], Fintype.card L < Fintype.card J →
      Ordinary I L → ∀ (Q : I → L → ℝ[X]) (v : L → Seq) (r : ℝ),
        Input Q v → 0 < r → Weighted v r → ∃ t, Witness Q v t ∧ (∀ a ∈ t, a < r)) :
    Ordinary I J := by
  apply induction_bound (I := I) (n := Fintype.card J) _ (Fintype.card J) le_rfl J le_rfl
  rintro ⟨L,inst,lt,ord,Q,v,r,inp,pos,wt,absent⟩
  exact absent (compress L lt ord Q v r inp pos wt)

end
end SLC.RegularSigns.Shift
