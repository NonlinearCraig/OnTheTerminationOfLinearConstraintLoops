import SLC.Paper.RootThresholdConjugates
import SLC.Paper.RootThresholdPell

/-!
# Separation for nonzero signed square-root sums

The integral polynomial can have zero as a root. Removing its full power
of X leaves a nonzero integer constant coefficient. The distinguished
factor contributes exactly the signed sum, and all other factors are
bounded above by the same number.
-/

namespace SLC.RootThreshold

open Polynomial Finset

/-- Removing zero factors does not increase the bound when the common
upper bound is at least one. -/
private theorem remove_zeros (l : List ℝ) {u : ℝ} (hu : 1 ≤ u)
    (bound : ∀ x ∈ l, |x| ≤ u) :
    ∃ (k : ℕ) (g : ℝ[X]), factors l = X^k * g ∧ g.eval 0 ≠ 0 ∧ |g.eval 0| ≤ u^l.length := by
  induction l with
  | nil => exact ⟨0,1,by simp [factors_nil],by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨k,g,eq,nz,le⟩ := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    rw [factors_cons,eq,List.length_cons]
    by_cases hx : x = 0
    · refine ⟨k+1,g,by rw [hx,map_zero,sub_zero,pow_succ',mul_assoc],nz,?_⟩
      exact le.trans (pow_le_pow_right₀ hu (Nat.le_succ _))
    · refine ⟨k,(X-C x)*g,by ring,by simp [hx,nz],?_⟩
      rw [eval_mul,eval_sub,eval_X,eval_C,zero_sub,abs_mul,abs_neg,pow_succ']
      exact mul_le_mul (bound _ List.mem_cons_self) le (abs_nonneg _) (zero_le_one.trans hu)

private theorem factor_out {x : ℝ} {l : List ℝ} (h : x ∈ l) :
    ∃ t : List ℝ, factors l = (X-C x)*factors t ∧ t.length = l.length-1 ∧ ∀ y ∈ t, y ∈ l := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  refine ⟨a ++ b,?_,?_,?_⟩
  · rw [factors_append,factors_cons,factors_append]
    ring
  · simp
  · intro y hy
    rcases List.mem_append.mp hy with g | g
    · exact List.mem_append.mpr (Or.inl g)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ g))

/-- A nonzero root in a real factorization of an integral monic polynomial.
No nonvanishing assumptions on the remaining factors are required. -/
theorem root_separation (p : ℤ[X]) (l : List ℝ) {x u : ℝ}
    (hp : p.map (Int.castRingHom ℝ) = factors l) (member : x ∈ l)
    (bound : ∀ y ∈ l, |y| ≤ u) (hu : 1 ≤ u) (hx : x ≠ 0) :
    1 ≤ |x| * u^(l.length-1) := by
  obtain ⟨t,eq,len,sub⟩ := factor_out member
  obtain ⟨k,g,hg,nz,le⟩ := remove_zeros t hu (fun y hy => bound _ (sub y hy))
  have fact : p.map (Int.castRingHom ℝ) = X^k * ((X-C x)*g) := by
    rw [hp,eq,hg]
    ring
  have coeff : ((p.coeff k : ℤ) : ℝ) = -x * g.eval 0 := by
    have h := coeff_X_pow_mul ((X-C x)*g) k 0
    rw [zero_add,← fact,coeff_map,coeff_zero_eq_eval_zero] at h
    simpa using h
  have nonzero : p.coeff k ≠ 0 := by
    intro h
    exact (mul_ne_zero (neg_ne_zero.mpr hx) nz) (coeff.symm.trans (by simp [h]))
  have pos : 1 ≤ |p.coeff k| := by
    have h := abs_pos.mpr nonzero
    omega
  have first : 1 ≤ |((p.coeff k : ℤ) : ℝ)| := by exact_mod_cast pos
  rw [coeff,abs_mul,abs_neg] at first
  rw [← len]
  exact first.trans (mul_le_mul_of_nonneg_left le (abs_nonneg _))

theorem separation {m : ℕ} (a : Fin m → ℕ) (σ : Fin m → Bool) (r : Fin m → ℝ)
    (sq : ∀ i, r i * r i = (a i : ℝ)) (b : ℕ) (hb : ∀ i, |r i| ≤ (b : ℝ))
    (hn : (∑ i, value (σ i) (r i)) ≠ 0) :
    1 ≤ |∑ i, value (σ i) (r i)| * ((m : ℝ) * b)^(2^m - 1) := by
  let v (i : Fin m) := value (σ i) (r i)
  have hv (i : Fin m) : v i * v i = (a i : ℝ) := by
    cases h : σ i <;> simp [v,value,h,sq]
  have ub (i : Fin m) : |v i| ≤ (b : ℝ) := by
    cases h : σ i <;> simpa [v,value,h] using hb i
  obtain ⟨p,l,hp,mem,hl,hu⟩ := conjugates univ a v hv (b : ℝ) ub
  simp only [card_univ,Fintype.card_fin] at hl hu
  have small : 0 < (m : ℝ)*b := lt_of_lt_of_le (abs_pos.mpr hn) (hu _ mem)
  have pos : 1 ≤ (m : ℝ)*b := by
    have h : 0 < m*b := by exact_mod_cast small
    exact_mod_cast (show 1 ≤ m*b from h)
  rw [← hl]
  exact root_separation p l hp mem hu pos hn

end SLC.RootThreshold
