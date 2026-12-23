import SLC.Paper.Unrolling
import SLC.Paper.LocalFields
import SLC.Coding

/-!
# A Boolean certificate search for Proposition 63

Guess a runtime bound and a rational affine form. Every test of that guess
is a finite rational feasibility problem. Strict margins suffice on each
prefix because the geometric theorem supplies a normalized ranking.
-/

namespace SLC.Reachable.System
open Chain Finset
variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  (P : System n I J ℚ)

theorem no_path (N : ℕ) : P.path N = false ↔
    ∀ t x, x ∈ layer P.step P.start t → t ≤ N := by
  rw [← Bool.not_eq_true,P.path_iff]
  constructor
  · intro h t x hx
    by_contra! lt
    obtain ⟨u,init,run,_⟩ := (layer_iff _ _ _ _).mp hx
    exact h ⟨u,(P.prefix_iff _ _).mpr ⟨init,fun i hi => run i (hi.trans_le lt)⟩⟩
  · rintro h ⟨u,hu⟩
    exact Nat.not_succ_le_self _ (h _ _ (P.at_layer hu le_rfl))

def accepts (N : ℕ) (a : State n ℚ) (b : ℚ) : Bool :=
  !(P.path N) && decide (∀ t : Fin N, P.margins t.val a b = true)

theorem accepts_iff (N : ℕ) (a : State n ℚ) (b : ℚ) :
    P.accepts N a b = true ↔
    (∀ t x, x ∈ layer P.step P.start t → t ≤ N) ∧
    ∀ x y, P.reach x y → 0 < row a x + b ∧ 0 < row a x - row a y := by
  simp only [accepts,Bool.and_eq_true,Bool.not_eq_true',P.no_path,decide_eq_true_eq,P.margins_iff]
  constructor
  · rintro ⟨time,test⟩
    refine ⟨time,?_⟩
    intro x y e
    obtain ⟨t,u,ok,rfl,rfl⟩ := (P.reach_iff _ _).mp e
    exact test ⟨t,time _ _ (P.at_layer ok le_rfl)⟩ u ok
  · rintro ⟨time,test⟩
    exact ⟨time,fun t u hu => test _ _ ((P.reach_iff _ _).mpr ⟨t.val,u,hu,rfl,rfl⟩)⟩

theorem witness_iff (h : P.LocalBounds) :
    Ranked P.reach ↔ ∃ N a b, P.accepts N a b = true := by
  constructor
  · intro r
    obtain ⟨N,hn⟩ := P.bounded_of_rank h r
    obtain ⟨a,b,g⟩ := (P.geometric h).2.mp r
    refine ⟨N,a,b+1,(P.accepts_iff _ _ _).mpr ⟨hn,?_⟩⟩
    intro x y e
    obtain ⟨i,_,on,_,drop⟩ := g _ _ e
    constructor
    · linarith only [on]
    · linarith only [drop 0 (Nat.zero_le i)]
  · rintro ⟨N,a,b,yes⟩
    obtain ⟨time,test⟩ := (P.accepts_iff _ _ _).mp yes
    refine (P.geometric h).1.mpr ⟨⟨N,time⟩,?_⟩
    rintro ⟨F,inst,x,y,edge,w,nn,sw,zero⟩
    let d (i : F) := row a (y i - x i)
    have pos : (univ : Finset F).Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at sw
      exact zero_ne_one sw
    obtain ⟨i,_,top⟩ := exists_max_image univ d pos
    have neg : d i < 0 := by
      unfold d
      rw [map_sub]
      linarith only [(test _ _ (edge i)).2]
    apply (lt_irrefl (0 : ℚ))
    calc
      0 = row a (∑ j, w j • (y j - x j)) := by rw [zero,map_zero]
      _ ≤ ∑ j, w j * d i := by
        rw [map_sum]
        refine sum_le_sum fun j hj => ?_
        rw [map_smul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (top _ hj) (nn j)
      _ = d i := by rw [← sum_mul,sw,one_mul]
      _ < 0 := neg

def rational (k : ℕ) : ℚ := (Coding.signed k.unpair.1 : ℚ) / (k.unpair.2 : ℚ)

def rationalCode (x : ℚ) := Nat.pair (Nat.pair x.num.toNat (-x.num).toNat) x.den

theorem read_code (x : ℚ) : rational (rationalCode x) = x := by
  unfold rational rationalCode Coding.signed
  rw [Nat.unpair_pair,Nat.unpair_pair]
  change (↑((x.num.toNat : ℤ) - (-x.num).toNat) : ℚ) / x.den = x
  rw [show (x.num.toNat : ℤ) - (-x.num).toNat = x.num by omega,Rat.num_div_den]

def search (u : ℕ) : Bool :=
  P.accepts u.unpair.1 (fun i => rational (Coding.pick u.unpair.2.unpair.1 i.val))
    (rational u.unpair.2.unpair.2)

theorem search_iff (h : P.LocalBounds) :
    Ranked P.reach ↔ ∃ u, P.search u = true := by
  rw [P.witness_iff h]
  constructor
  · rintro ⟨N,a,b,yes⟩
    let code := fun i => if hi : i < n then rationalCode (a ⟨i,hi⟩) else 0
    refine ⟨Nat.pair N (Nat.pair (Coding.pack n code) (rationalCode b)),?_⟩
    have e : (fun i : Fin n => rational (Coding.pick (Coding.pack n code) i.val)) = a := by
      funext i
      rw [Coding.unpack _ _ _ i.isLt]
      simp [code,i.isLt,read_code]
    simp only [search,Nat.unpair_pair,read_code,e]
    exact yes
  · rintro ⟨u,hyes⟩
    exact ⟨u.unpair.1,fun i => rational (Coding.pick u.unpair.2.unpair.1 i.val),
      rational u.unpair.2.unpair.2,hyes⟩

theorem search_real_iff (h : P.real.LocalBounds) :
    Ranked P.real.reach ↔ ∃ u, P.search u = true :=
  (P.common_real_iff h).symm.trans
    ((P.common_iff (P.local_down h)).trans (P.search_iff (P.local_down h)))

end SLC.Reachable.System

