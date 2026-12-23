import SLC.Paper.IntegerHullWidth
import Mathlib.Data.Fintype.Pi

/-!
# A short integer solution with no dependence on the number of rows

Lemma 66 of the concise branching manuscript, pages 42–43. The
coefficient signature includes the right hand side. Keeping a single
representative per signature makes the logarithmic row-count term in
the existing integer hull estimate a polynomial in d and b alone.
-/
namespace SLC.Branching.Short

open Finset IntegerHull.Box
variable {n b : ℕ} {I : Type}

def Good (a : I → Fin n → ℤ) (c : I → ℤ) (x : Vec n) : Prop :=
  ∀ i, c i ≤ ∑ j, a i j * x j

def widths (n b : ℕ) := (b+2)*(n+1)+1

def bits (n b : ℕ) := edgeBits n b (widths n b)

private def digit (z : ℤ) (hz : z.natAbs ≤ 2^b) : Fin (2^(b+2)) :=
  ⟨(z + ((2^b : ℕ) : ℤ)).toNat, by
    rw [pow_add]
    rw [show (2 : ℕ)^2 = 4 by decide]
    have h : 0 < (2 : ℕ)^b := Nat.pow_pos (by decide)
    omega⟩

private theorem digit_inj {z w : ℤ} {hz : z.natAbs ≤ 2^b} {hw : w.natAbs ≤ 2^b}
    (e : digit z hz = digit w hw) : z = w := by
  have t := congrArg Fin.val e
  simp only [digit] at t
  omega

variable (a : I → Fin n → ℤ) (c : I → ℤ)

private def rows {r : ℕ} (pick : Fin r → I) : Rows n r where
  lhs i := AddMonoidHom.mk' (fun z => ∑ j, a (pick i) j * z.1 j)
    (by intro x y; simp only [Prod.fst_add,Pi.add_apply,mul_add,sum_add_distrib])
  rhs i := c (pick i)

private theorem height {r : ℕ} (pick : Fin r → I)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^b) (hc : ∀ i, (c i).natAbs ≤ 2^b) :
    Height (rows a c pick) (2^b) := by
  intro i
  refine ⟨hc _,fun j => ?_,fun j => ?_⟩
  · change (∑ k, a (pick i) k * Rows.unitVec j k).natAbs ≤ _
    simpa [Rows.unitVec,mul_ite] using ha (pick i) j
  · change (∑ k, a (pick i) k * (0 : Vec n) k).natAbs ≤ _
    simp

/-- The common bound is valid even for an empty system and in dimension zero. -/
theorem integer [Fintype I] (ha : ∀ i j, (a i j).natAbs ≤ 2^b)
    (hc : ∀ i, (c i).natAbs ≤ 2^b) (ok : ∃ x, Good a c x) :
    ∃ x, Good a c x ∧ ∀ j, (x j).natAbs < 2 ^ bits n b := by
  classical
  let Key := Option (Fin n) → Fin (2^(b+2))
  let key (i : I) : Key := fun j =>
    match j with
    | none => digit (c i) (hc i)
    | some l => digit (a i l) (ha i l)
  let T := Set.range key
  let e := (Fintype.equivFin T).symm
  let pick (i : Fin (Fintype.card T)) := (e i).property.choose
  have cover (i : I) : ∃ k, c (pick k) = c i ∧ a (pick k) = a i := by
    obtain ⟨k,hk⟩ := e.surjective ⟨key i,i,rfl⟩
    have eq : key (pick k) = key i := (e k).property.choose_spec.trans (congrArg Subtype.val hk)
    exact ⟨k,digit_inj (congrFun eq none),funext fun j => digit_inj (congrFun eq (some j))⟩
  have size : Fintype.card T < 2 ^ widths n b := by
    have cap : Fintype.card Key = 2 ^ ((b+2)*(n+1)) := by
      simp [Key,pow_mul]
    refine lt_of_le_of_lt (Fintype.card_le_of_injective (Subtype.val : T → Key)
      Subtype.val_injective) ?_
    rw [cap,widths,pow_succ]
    have : 0 < 2 ^ ((b+2)*(n+1)) := Nat.pow_pos (by decide)
    omega
  obtain ⟨x,hx⟩ := ok
  obtain ⟨z,hz,bound,_⟩ := bounded_below (rows a c pick) (Nat.pow_pos (by decide))
    (height a c pick ha hc) (x,0) (fun i => hx (pick i))
  refine ⟨z.1,fun i => ?_,(bound.fits size).1⟩
  obtain ⟨k,ck,ak⟩ := cover i
  rw [← ck,← ak]
  exact hz k

end SLC.Branching.Short
