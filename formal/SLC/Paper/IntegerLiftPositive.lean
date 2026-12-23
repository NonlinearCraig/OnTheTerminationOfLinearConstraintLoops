import SLC.Paper.IntegerLiftBits

/-!
# Small positive solutions of integer systems for the midpoint argument

Use the signed small-solution theorem on a support of minimum cardinality.
If a nonnegative weight exceeds the signed bound, its difference from
the bounded solution gives a direction in which one more weight can vanish.
-/

namespace SLC.IntegerLift
open Finset PencilBasis

variable {J I : Type} [Fintype J] [Fintype I] (M : J → I → ℤ) {H : ℕ}

private theorem small_rational (b : I → ℤ) (hM : ∀ j i, (M j i).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H) (x : J → ℚ)
    (hx : ∀ i, ∑ j, x j * (M j i : ℚ) = (b i : ℚ)) :
    ∃ y : J → ℚ, (∀ j, y j ≤ (smallBound (Fintype.card I) H : ℚ)) ∧
      (∀ j, x j = 0 → y j = 0) ∧ ∀ i, ∑ j, y j * (M j i : ℚ) = (b i : ℚ) := by
  let N := fun j i => if x j = 0 then 0 else M j i
  have hn (j i) : (N j i).natAbs ≤ H := by
    unfold N
    split
    · simp
    · exact hM _ _
  have hex : ∃ w : J → ℚ, ∀ i, ∑ j, w j * (N j i : ℚ) = (b i : ℚ) := by
    refine ⟨x,fun i => ?_⟩
    rw [← hx]
    exact sum_congr rfl fun j _ => by by_cases e : x j = 0 <;> simp [N,e]
  obtain ⟨d,z,nd,_,hz,h⟩ := small_solution N b hn hb hex
  have dn : (d : ℚ) ≠ 0 := by exact_mod_cast nd
  let y := fun j => if x j = 0 then (0 : ℚ) else (z j : ℚ)/d
  refine ⟨y,?_,?_,?_⟩
  · intro j
    unfold y
    split
    · exact Nat.cast_nonneg _
    · apply (le_abs_self _).trans
      rw [abs_div]
      have le : (1 : ℚ) ≤ |(d : ℚ)| := by
        have a : (1 : ℤ) ≤ |d| := by have := abs_pos.mpr nd; omega
        exact_mod_cast a
      have a : |(z j : ℚ)| ≤ (smallBound (Fintype.card I) H : ℚ) := by
        have b : |z j| ≤ (smallBound (Fintype.card I) H : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hz j
        exact_mod_cast b
      exact (div_le_self (abs_nonneg _) le).trans a
  · exact fun j e => if_pos e
  · intro i
    apply mul_left_cancel₀ dn
    have e : ∑ j, (z j : ℚ) * (N j i : ℚ) = (d : ℚ)*(b i : ℚ) := by exact_mod_cast h i
    rw [← e,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases eq : x j = 0
    · simp [N,y,eq]
    · simp only [y,N,if_neg eq,← mul_assoc]
      rw [mul_comm _ (_ / _),div_mul_cancel₀ _ dn]

theorem small_nonnegative (b : I → ℤ) (hM : ∀ j i, (M j i).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H)
    (sol : ∃ x : J → ℚ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * (M j i : ℚ) = (b i : ℚ)) :
    ∃ w : J → ℚ, (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≤ (smallBound (Fintype.card I) H : ℚ)) ∧
      ∀ i, ∑ j, w j * (M j i : ℚ) = (b i : ℚ) := by
  let W : Set (J → ℚ) := {x | (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * (M j i : ℚ) = (b i : ℚ)}
  let active := fun x : J → ℚ => univ.filter fun j => 0 < x j
  obtain ⟨x,hx,least⟩ := Set.IsPWO.exists_minimalFor (fun x => (active x).card) W
    (Set.isPWO_of_wellQuasiOrderedLE _) sol
  obtain ⟨y,hy,off,eq⟩ := small_rational M b hM hb x hx.2
  refine ⟨x,hx.1,?_,hx.2⟩
  intro j
  by_contra! gt
  let a := fun j => x j - y j
  have pos : 0 < a j := sub_pos.mpr ((hy _).trans_lt gt)
  obtain ⟨k,hk,min⟩ := exists_min_image (active a) (fun i => x i / a i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,pos⟩⟩
  have pk := (mem_filter.mp hk).2
  let c := x k / a k
  have cn : 0 ≤ c := div_nonneg (hx.1 _) pk.le
  let u := fun i => x i - c * a i
  have sub : active u ⊂ active x := by
    constructor
    · intro i hi
      have h := (mem_filter.mp hi).2
      by_contra outside
      have z := le_antisymm (le_of_not_gt fun e => outside (mem_filter.mpr ⟨mem_univ i,e⟩))
        (hx.1 i)
      simp [u,a,z,off i z] at h
    · intro bad
      have ne : x k ≠ 0 := by
        intro e
        simp [a,e,off k e] at pk
      have hu := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ k,lt_of_le_of_ne' (hx.1 k) ne⟩))).2
      exact hu.ne' (sub_eq_zero.mpr (div_mul_cancel₀ _ pk.ne').symm)
  have good : u ∈ W := by
    constructor
    · intro i
      apply sub_nonneg.mpr
      rcases lt_or_ge 0 (a i) with p|p
      · exact (le_div_iff₀ p).mp (min i (mem_filter.mpr ⟨mem_univ i,p⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos cn p).trans (hx.1 _)
    · intro i
      simp only [u,a,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hx.2,eq,
        sub_self,mul_zero,sub_zero]
  have lt := card_lt_card sub
  exact lt.not_ge (least good lt.le)

theorem bounded_positive [Nonempty J] (hM : ∀ j i, (M j i).natAbs ≤ H)
    (x : J → ℚ) (px : ∀ j, 0 < x j) (hx : ∀ i, ∑ j, x j * (M j i : ℚ) = 0) :
    ∃ w : J → ℚ, (∀ j, 1 ≤ w j) ∧
      (∀ j, w j ≤ (smallBound (Fintype.card I) ((Fintype.card J)*H) : ℚ)+1) ∧
      ∀ i, ∑ j, w j * (M j i : ℚ) = 0 := by
  let b := fun i => -∑ j, M j i
  have hb (i) : (b i).natAbs ≤ Fintype.card J * H := by
    have h : |∑ j, M j i| ≤ (Fintype.card J : ℤ) * H := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j : J, (H : ℤ) := sum_le_sum fun j _ => by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hM j i
        _ = _ := by simp
    simp only [b,Int.natAbs_neg]
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  obtain ⟨k,_,min⟩ := exists_min_image univ x univ_nonempty
  have eq : ∃ z : J → ℚ, (∀ j, 0 ≤ z j) ∧ ∀ i, ∑ j, z j * (M j i : ℚ) = (b i : ℚ) := by
    refine ⟨fun j => (x k)⁻¹*x j-1,fun j => sub_nonneg.mpr ?_,fun i => ?_⟩
    · exact (le_inv_mul_iff₀ (px k)).mpr (by simpa using min j (mem_univ j))
    · simp [b,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hx]
  have a (j i) : (M j i).natAbs ≤ Fintype.card J * H :=
    (hM j i).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨y,py,hy,ey⟩ := small_nonnegative M b a hb eq
  refine ⟨fun j => y j+1,fun j => le_add_of_nonneg_left (py j),
    fun j => add_le_add_left (hy j) _,fun i => ?_⟩
  simp [add_mul,sum_add_distrib,ey,b]

end SLC.IntegerLift
