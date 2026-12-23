import SLC.Paper.IntegerUnroll
import SLC.Paper.PolySearch

/-!
# Proposition 63 over the integers, using rational input inequalities

A candidate consists of a time cap and one rational affine component.
Its failures are closed polyhedral tests on the final edge of a prefix.
Doubling the component and shifting it by one makes both tests strict.
-/

namespace SLC.Reachable.Integral
open Ranking System
variable {n r s : ℕ} (P : Rows n r) (S : Rows n s)

def badSource (f : Affine n) : Rows n 1 :=
  clearRows (Matrix.of (fun _ => -f.coeff)) 0 (fun _ => f.constant)

def badDrop (f : Affine n) : Rows n 1 :=
  clearRows (Matrix.of (fun _ => -f.coeff)) (Matrix.of (fun _ => f.coeff)) (fun _ => -1)

theorem badSource_iff (f : Affine n) (x y : Vec n) :
    (badSource f).Step x y ↔ f.eval x ≤ 0 := by
  rw [badSource,clearRows_correct]
  simp [rationalStep,Affine.eval,neg_mul,Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

theorem badDrop_iff (f : Affine n) (x y : Vec n) :
    (badDrop f).Step x y ↔ f.eval x - f.eval y ≤ 1 := by
  rw [badDrop,clearRows_correct]
  simp [rationalStep,Affine.eval,neg_mul,Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

def accepts (N : ℕ) (f : Affine n) : Bool :=
  !(check P S P N) && avoids P S (badSource f) N && avoids P S (badDrop f) N

theorem accepts_iff (N : ℕ) (f : Affine n) : accepts P S N f = true ↔
    (∀ t x, x ∈ layer P.Step (start S) t → t ≤ N) ∧
      ∀ x y, reach P S x y → 0 < f.eval x ∧ 1 < f.eval x - f.eval y := by
  simp only [accepts,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨cap,src⟩,drop⟩
    refine ⟨(cap_iff P S N).mp cap,fun x y e => ?_⟩
    exact ⟨lt_of_not_ge (fun h => (avoids_iff P S _ cap).mp src x y e
      ((badSource_iff _ _ _).mpr h)),lt_of_not_ge (fun h => (avoids_iff P S _ cap).mp drop x y e
      ((badDrop_iff _ _ _).mpr h))⟩
  · rintro ⟨time,h⟩
    have cap := (cap_iff P S N).mpr time
    refine ⟨⟨cap,(avoids_iff P S _ cap).mpr ?_⟩,(avoids_iff P S _ cap).mpr ?_⟩
    · exact fun x y e bad => (h x y e).1.not_ge ((badSource_iff _ _ _).mp bad)
    · exact fun x y e bad => (h x y e).2.not_ge ((badDrop_iff _ _ _).mp bad)

def amplify (f : Affine n) : Affine n := ⟨fun i => 2 * f.coeff i,2 * f.constant + 1⟩

theorem amplify_eval (f : Affine n) (x : Vec n) :
    (amplify f).eval x = 2 * f.eval x + 1 := by
  simp only [amplify,Affine.eval,mul_assoc,← Finset.mul_sum]
  ring

variable (init : (start S).Finite) (next : ∀ x, {y | P.Step x y}.Finite)

include init next in
theorem witness_iff : HasDepth (reach P S) ↔ ∃ N f, accepts P S N f = true := by
  have geometric := proposition63_integer P.Step (start S) init next
  constructor
  · intro r
    obtain ⟨N,cap⟩ := (geometric.1.mp r).1
    obtain ⟨f,rank⟩ := geometric.2.mp r
    refine ⟨N,amplify f,(accepts_iff _ _ _ _).mpr ⟨cap,?_⟩⟩
    intro x y e
    obtain ⟨i,on,_,dec⟩ := rank _ _ e
    rw [amplify_eval,amplify_eval]
    constructor
    · linarith only [on]
    · linarith only [dec i le_rfl]
  · rintro ⟨N,f,test⟩
    obtain ⟨_,ok⟩ := (accepts_iff _ _ _ _).mp test
    exact ⟨0,fun _ => f,fun x y e => ⟨0,(ok x y e).1.le,
      fun j hj => False.elim ((Fin.not_lt_zero j) hj),fun _ _ => (ok x y e).2.le⟩⟩

def search (u : ℕ) : Bool :=
  accepts P S u.unpair.1 ⟨fun i => rational (Coding.pick u.unpair.2.unpair.1 i.val),
    rational u.unpair.2.unpair.2⟩

include init next in
theorem search_iff : HasDepth (reach P S) ↔ ∃ u, search P S u = true := by
  rw [witness_iff P S init next]
  constructor
  · rintro ⟨N,⟨a,b⟩,yes⟩
    let code := fun i => if hi : i < n then rationalCode (a ⟨i,hi⟩) else 0
    refine ⟨Nat.pair N (Nat.pair (Coding.pack n code) (rationalCode b)),?_⟩
    have e : (fun i : Fin n => rational (Coding.pick (Coding.pack n code) i.val)) = a := by
      funext i
      rw [Coding.unpack _ _ _ i.isLt]
      simp [code,i.isLt,read_code]
    simp only [search,Nat.unpair_pair,read_code,e]
    exact yes
  · rintro ⟨u,hyes⟩
    exact ⟨u.unpair.1,⟨fun i => rational (Coding.pick u.unpair.2.unpair.1 i.val),
      rational u.unpair.2.unpair.2⟩,hyes⟩

end SLC.Reachable.Integral

