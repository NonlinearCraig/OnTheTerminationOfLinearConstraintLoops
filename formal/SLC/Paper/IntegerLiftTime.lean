import SLC.Paper.IntegerLiftTrim
import SLC.Paper.IntegerLiftBits

/-!
# Theorem 32, the finite test for unbounded lengths

Given trim bounds from the central-slack lemma, the final feasibility
test only needs the original input, the trim bounds and a bound on
the input bit length. Identification of the supported rows, selection
of a row basis and the modulus are needed in its correctness proof.
The separate graph test uses those objects directly.
-/

namespace SLC.IntegerLift
open Polynomial Finset

variable {n r s : ℕ} (P : Rows n r) {L D U : ℕ}

def InputBits (L : ℕ) : Prop :=
  r ≤ 2^L ∧ (∀ i j, (P.A i j).natAbs ≤ 2^L) ∧ (∀ i j, (P.B i j).natAbs ≤ 2^L)

def inputWidth : ℕ :=
  (r + ∑ i, ∑ j, ((P.A i j).natAbs + (P.B i j).natAbs)).log2 + 1

theorem input_bits : InputBits P (inputWidth P) := by
  let f := fun i j => (P.A i j).natAbs + (P.B i j).natAbs
  let q := r + ∑ i, ∑ j, f i j
  have up : q ≤ 2^(inputWidth P) := by
    by_cases e : q = 0
    · exact e.le.trans (Nat.zero_le _)
    · exact ((Nat.log2_lt e).mp (Nat.lt_succ_self q.log2)).le
  have le (i j) : f i j ≤ 2^(inputWidth P) :=
    (single_le_sum (s := univ) (f := f i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      ((single_le_sum (s := univ) (f := fun i => ∑ j, f i j) (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans ((Nat.le_add_left _ r).trans up))
  exact ⟨(Nat.le_add_right _ _).trans up,fun i j => (Nat.le_add_right _ _).trans (le i j),
    fun i j => (Nat.le_add_left _ _).trans (le i j)⟩

def CentralBounds (D U : ℕ) : Prop :=
  ∃ (s : ℕ) (p : Fin s → Fin r), Function.Injective p ∧ Trim P p D U

theorem central_bounds : ∃ D U, CentralBounds P D U := by
  obtain ⟨s,p,d,u,inj,h⟩ := trim_exists P
  exact ⟨d,u,s,p,inj,h⟩

theorem selected_test {p : Fin s → Fin r} (h : InputBits P L) (hp : Function.Injective p) :
    ∃ m W, m < 2^(modulusWidth n L) ∧ Correct (subA P p) (subB P p) W m := by
  have sr : s ≤ r := by simpa using Fintype.card_le_of_injective p hp
  exact bounded_test (H := 2^L) ⟨fun i j => h.2.1 (p i) j,fun i j => h.2.2 (p i) j⟩
    (sr.trans h.1) le_rfl

def bound (n L D U : ℕ) := threshold n (2^(modulusWidth n L)) U + D + D

def exponent (n L K : ℕ) :=
  modulusWidth n L * n + K*(2*n*(n+1)) + (n+1) + K + 2

theorem bound_bits {K : ℕ} (d : D ≤ 2^K) (u : U+1 ≤ 2^K) :
    bound n L D U ≤ 2^(exponent n L K) := by
  let e := modulusWidth n L * n + K*(2*n*(n+1)) + (n+1) + K
  have a : (2^modulusWidth n L)^n * (U+1)^(2*n*(n+1)) ≤ 2^e := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u (2*n*(n+1)))).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e; omega)
  have b : n+1 ≤ 2^e := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have c : D ≤ 2^e := d.trans (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  change (2^modulusWidth n L)^n * (U+1)^(2*n*(n+1)) + (n+1) + D + D ≤ 2^(e+2)
  rw [pow_add]
  omega

theorem exponent_affine (n L K : ℕ) :
    exponent n L K = ((n+(n+1)*n+3)*n*n)*L + (2*n*(n+1)+1)*K + exponent n 0 0 := by
  unfold exponent
  rw [(widths_affine n L).2]
  ring

theorem length_down {i j : ℕ} (le : i ≤ j) (h : Length P j) : Length P i := by
  obtain ⟨z,x,e,hx⟩ := h
  exact ⟨z,x,e,fun t ht => hx t (ht.trans_le le)⟩

theorem long_iff (bits : InputBits P L) (central : CentralBounds P D U) :
    Length P (bound n L D U) ↔ ∀ k, Length P k := by
  obtain ⟨s,p,inj,trim⟩ := central
  obtain ⟨m,_,lt,spec⟩ := selected_test P bits inj
  refine ⟨fun h => (cutoff trim spec).mp (length_down P ?_ h),fun h => h _⟩
  unfold bound threshold
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lt.le n)) _) _) _

def FiniteRuntime : Prop := ∃ j, ∀ k, Length P k → k < j

theorem finite_iff_not_all : FiniteRuntime P ↔ ¬ ∀ k, Length P k := by
  constructor
  · rintro ⟨j,h⟩ a
    exact (Nat.lt_irrefl _) (h j (a j))
  · intro h
    obtain ⟨k,hk⟩ := not_forall.mp h
    exact ⟨k,fun i hi => lt_of_not_ge (fun g => hk (length_down P g hi))⟩

theorem uniform_bound (bits : InputBits P L) (central : CentralBounds P D U)
    (h : FiniteRuntime P) :
    ∀ k, Length P k → k < bound n L D U := by
  intro k hk
  by_contra! le
  exact (finite_iff_not_all P).mp h ((long_iff P bits central).mp (length_down P le hk))

private def consecutive (t : Fin s) :
    (Fin (s+1) × Fin n → ℤ) →+ Vec n × Vec n where
  toFun x := (fun i => x (t.castSucc,i),fun i => x (t.succ,i))
  map_zero' := rfl
  map_add' _ _ := rfl

def lengthCheck (k : ℕ) : Bool :=
  Feasibility.check (fun t : Fin k × Fin r => (P.lhs t.2).comp (consecutive t.1))
    (fun t => P.rhs t.2)

theorem lengthCheck_iff (k : ℕ) : lengthCheck P k = true ↔ Length P k := by
  rw [lengthCheck,Feasibility.check_iff]
  constructor
  · rintro ⟨x,h⟩
    let y (t : ℕ) : Vec n := if ht : t < k+1 then fun i => x (⟨t,ht⟩,i) else 0
    refine ⟨_,y,rfl,fun i hi j => ?_⟩
    simp only [y,dif_pos (show i < k+1 by omega),dif_pos (show i+1 < k+1 by omega)]
    exact h (⟨i,hi⟩,j)
  · rintro ⟨_,x,_,hx⟩
    exact ⟨fun p => x p.1.val p.2,fun p => hx p.1.val p.1.isLt p.2⟩

def runtimeCheck (L D U : ℕ) : Bool := !lengthCheck P (bound n L D U)

theorem runtimeCheck_iff (bits : InputBits P L) (central : CentralBounds P D U) :
    runtimeCheck P L D U = true ↔ FiniteRuntime P := by
  rw [runtimeCheck,Bool.not_eq_true',← Bool.not_eq_true,lengthCheck_iff,
    long_iff P bits central,finite_iff_not_all]

theorem integer_time :
    ∃ (s : ℕ) (p : Fin s → Fin r) (D U m : ℕ) (_ : NeZero m)
      (W : Matrix (Fin s) (Fin s) ℚ[X]),
      Function.Injective p ∧ Trim P p D U ∧
      m < 2^(modulusWidth n (inputWidth P)) ∧ Correct (subA P p) (subB P p) W m ∧
      (timeCheck P p U m W = false ↔ FiniteRuntime P) ∧
      (runtimeCheck P (inputWidth P) D U = true ↔ FiniteRuntime P) ∧
      (FiniteRuntime P → ∀ k, Length P k → k < bound n (inputWidth P) D U) := by
  obtain ⟨s,p,D,U,inj,trim⟩ := trim_exists P
  obtain ⟨m,W,le,spec⟩ := selected_test P (input_bits P) inj
  haveI : NeZero m := ⟨spec.pos.ne'⟩
  have c : CentralBounds P D U := ⟨s,p,inj,trim⟩
  refine ⟨s,p,D,U,m,inferInstance,W,inj,trim,le,spec,?_,
    runtimeCheck_iff P (input_bits P) c,uniform_bound P (input_bits P) c⟩
  rw [← Bool.not_eq_true,timeCheck_iff trim spec,finite_iff_not_all]

end SLC.IntegerLift
