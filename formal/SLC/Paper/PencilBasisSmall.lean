import SLC.Paper.IntegerHullKernel
import SLC.Paper.PencilBasisSpace

/-! A small scaled integral solution. Select independent columns first
so the bound depends on the number of equations, not unknowns. -/

namespace SLC.PencilBasis
open IntegerHull.Box

def smallBound (m H : ℕ) := radius (m+1) H

theorem smallBound_pos (m H : ℕ) : 0 < smallBound m H := radius_pos _ _

private theorem radius_mono {m n H : ℕ} (h : m ≤ n) : radius m H ≤ radius n H :=
  (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 h)) 1) m).trans
      (Nat.pow_le_pow_right (by omega) h)

theorem small_solution {C I : Type} [Fintype C] [Fintype I]
    (a : C → I → ℤ) (v : I → ℤ) {H : ℕ}
    (ha : ∀ c i, (a c i).natAbs ≤ H) (hv : ∀ i, (v i).natAbs ≤ H)
    (solve : ∃ x : C → ℚ, ∀ i, ∑ c, x c*(a c i : ℚ) = (v i : ℚ)) :
    ∃ (d : ℤ) (z : C → ℤ), d ≠ 0 ∧ d.natAbs ≤ smallBound (Fintype.card I) H ∧
      (∀ c, (z c).natAbs ≤ smallBound (Fintype.card I) H) ∧ ∀ i, ∑ c, z c*a c i = d*v i := by
  classical
  let f : C → I → ℚ := fun c => up (a c)
  obtain ⟨κ,pick,inj,span,ind⟩ := exists_linearIndependent' ℚ f
  letI : Fintype κ := Fintype.ofInjective pick inj
  have mem : up v ∈ Submodule.span ℚ (Set.range (f ∘ pick)) := by
    rw [span,Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨x,hx⟩ := solve
    refine ⟨x,funext fun i => ?_⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,up] using hx i
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  let M (i : I) (j : Option κ) := Option.elim j (-(v i)) (fun k => a (pick k) i)
  let y (j : Option κ) := Option.elim j (1 : ℚ) x
  have hm (i : I) (j : Option κ) : (M i j).natAbs ≤ H := by
    cases j with
    | none => simpa [M] using hv i
    | some j => exact ha _ _
  have hy : y ≠ 0 := fun h => one_ne_zero (show (1 : ℚ) = 0 from congrFun h none)
  have hy' (i : I) (_ : i ∈ Finset.univ) : value (M i) y = 0 := by
    have h := congrFun hx i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,up,Function.comp_apply] at h
    rw [value_eq,Fintype.sum_option]
    simp only [y,M,Option.elim_some,Option.elim_none,Int.cast_neg,mul_one]
    simp_rw [mul_comm _ (x _)]
    rw [h,neg_add_cancel]
  obtain ⟨w,ne,hw,eq⟩ := small_kernel M hm Finset.univ y hy hy'
  have law (i : I) : ∑ j, w (some j)*a (pick j) i = w none*v i := by
    have h := eq i (Finset.mem_univ _)
    rw [value_eq,Fintype.sum_option] at h
    simp only [M,up,Option.elim_none,Option.elim_some,Int.cast_neg,neg_mul] at h
    have g : ∑ j, (w (some j) : ℚ)*(a (pick j) i : ℚ) = (w none : ℚ)*(v i : ℚ) := by
      simp_rw [mul_comm (↑(w (some _)) : ℚ)]
      linarith only [h]
    exact_mod_cast g
  have hn : w none ≠ 0 := by
    intro bad
    have zero : ∑ j, (w (some j) : ℚ) • (f ∘ pick) j = 0 := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,up,Function.comp_apply,Pi.zero_apply]
      have h := law i
      rw [bad,zero_mul] at h
      exact_mod_cast h
    have all := Fintype.linearIndependent_iff.mp ind _ zero
    apply ne
    funext j
    cases j with
    | none => simp [up,bad]
    | some j => exact all j
  have size (j : Option κ) : (w j).natAbs ≤ smallBound (Fintype.card I) H := by
    have le := ind.fintype_card_le_finrank
    rw [Module.finrank_pi] at le
    apply (hw j).trans
    apply radius_mono
    rw [Fintype.card_option]
    omega
  let z (c : C) := ∑ j, if pick j = c then w (some j) else 0
  refine ⟨w none,z,hn,size none,fun c => ?_,fun i => ?_⟩
  · by_cases h : ∃ j, pick j = c
    · obtain ⟨j,rfl⟩ := h
      unfold z
      rw [Finset.sum_eq_single j]
      · simpa using size (some j)
      · exact fun l _ hl => if_neg (fun e => hl (inj e))
      · simp
    · have e : z c = 0 := Finset.sum_eq_zero fun j _ => if_neg (fun hj => h ⟨j,hj⟩)
      simp [e]
  · simp only [z,Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa [ite_mul] using law i

theorem smallBound_bits {H m L : ℕ} (hb : H ≤ 2^L) :
    smallBound m H ≤ 2^((m+L+3)*(m+1)) := by
  have p : 1 ≤ (2 : ℕ)^(m+L+2) := Nat.pow_pos (by decide)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := m+1)).le) hb
  have e : (2 : ℕ)*2^(m+1)*2^L = 2^(m+L+2) := by
    rw [← pow_succ',← pow_add,show m+1+1+L = m+L+2 by omega]
  rw [e] at u
  rw [pow_succ]
  omega

end SLC.PencilBasis
