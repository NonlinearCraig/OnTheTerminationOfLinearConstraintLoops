import SLC.Paper.ChainComplete

/-!
# Corollary 38, the collapse of depth in one variable

A direct argument applies even to a relation that is not convex. The
first slope gives descent on every edge. Each active component certifies
a lower bound for the same slope. There are only finitely many bounds.
-/
namespace SLC.OneVariable

open Finset

variable {K X : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem estimate {u v w x y : K}
    (first : 1 ≤ u*x - u*y) (active : 0 ≤ v*x + w) (drop : 1 ≤ v*x - v*y) :
    0 ≤ u*x + |(u/v)*w| := by
  have a : 0 < u*(x-y) := by rw [mul_sub]; exact zero_lt_one.trans_le first
  have b : 0 < v*(x-y) := by rw [mul_sub]; exact zero_lt_one.trans_le drop
  have nz : v ≠ 0 := left_ne_zero_of_mul b.ne'
  have pos : 0 < u/v := by
    rw [← mul_div_mul_right u v (right_ne_zero_of_mul b.ne')]
    exact div_pos a b
  have h := mul_nonneg pos.le active
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ nz] at h
  exact h.trans (add_le_add le_rfl (le_abs_self _))

theorem collapse (R : X → X → Prop) (z : X → K) (d : ℕ) (a b : ℕ → K)
    (first : ∀ x y, R x y → 1 ≤ a 0 * z x - a 0 * z y)
    (active : ∀ x y, R x y → ∃ i < d, 0 ≤ a i * z x + b i ∧ 1 ≤ a i * z x - a i * z y) :
    ∃ c, ∀ x y, R x y → 0 ≤ a 0 * z x + c ∧ 1 ≤ a 0 * z x - a 0 * z y := by
  refine ⟨∑ i ∈ range d, |a 0 / a i * b i|,fun x y e => ⟨?_,first x y e⟩⟩
  obtain ⟨i,hi,hx,hy⟩ := active x y e
  exact (estimate (first x y e) hx hy).trans (add_le_add le_rfl
    (single_le_sum (f := fun j => |a 0 / a j * b j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hi)))

theorem field {R : K → K → Prop} (h : Chain.HasRanking K R) :
    ∃ f b, Chain.Rank (K := K) R 1 f b := by
  obtain ⟨d,_,a,b,rank⟩ := h
  have unit (i : ℕ) (x : K) : a i 1 * x = a i x := by
    rw [mul_comm,← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have first (x y) (e : R x y) : 1 ≤ a 0 1*x - a 0 1*y := by
    obtain ⟨i,_,_,_,drop⟩ := rank x y e
    simpa only [unit] using drop 0 (Nat.zero_le i)
  have active (x y) (e : R x y) :
      ∃ i < d, 0 ≤ a i 1*x + b i ∧ 1 ≤ a i 1*x - a i 1*y := by
    obtain ⟨i,hi,on,_,drop⟩ := rank x y e
    exact ⟨i,hi,by simpa only [unit] using on,by simpa only [unit] using drop i le_rfl⟩
  obtain ⟨c,hc⟩ := collapse R id d (fun i => a i 1) b first active
  refine ⟨fun _ => a 0,fun _ => c,fun x y e => ?_⟩
  have hc' := hc x y e
  simp only [id_eq,unit] at hc'
  exact ⟨0,by decide,hc'.1,by intros; omega,fun _ _ => hc'.2⟩

open Ranking

theorem integer {R : Vec 1 → Vec 1 → Prop} (h : HasDepth R) :
    ∃ f : Affine 1, Multiphase (k := 0) R (fun _ => f.eval) := by
  obtain ⟨k,f,rank⟩ := h
  let atIndex := fun i => f (Fin.ofNat (k+1) i)
  let a := fun i => (atIndex i).coeff 0
  let b := fun i => (atIndex i).constant
  let z := fun x : Vec 1 => (x 0 : ℚ)
  have ev (i : Fin (k+1)) (x : Vec 1) : (f i).eval x = a i.val * z x + b i.val := by
    simp [Affine.eval,a,b,z,atIndex,Fin.ofNat,Nat.mod_eq_of_lt i.isLt,add_comm]
  have act (x y) (e : R x y) : ∃ i < k+1, 0 ≤ a i*z x + b i ∧ 1 ≤ a i*z x - a i*z y := by
    obtain ⟨i,hx,_,hy⟩ := rank x y e
    have drop := hy i le_rfl
    simp only [ev,add_sub_add_right_eq_sub] at hx drop
    exact ⟨i,i.isLt,hx,drop⟩
  have drop (x y) (e : R x y) : 1 ≤ a 0*z x - a 0*z y := by
    have h₀ := first_drops rank e
    rw [ev,ev,add_sub_add_right_eq_sub] at h₀
    exact h₀
  obtain ⟨c,hc⟩ := collapse R z (k+1) a b drop act
  refine ⟨⟨fun _ => a 0,c⟩,fun x y e => ⟨0,?_,fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim,
    fun j _ => ?_⟩⟩
  · simpa [Affine.eval,z,add_comm] using (hc x y e).1
  · simpa [Affine.eval,z] using (hc x y e).2

end SLC.OneVariable
