import SLC.Paper.IntegerHullSupport
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A small nonzero integer kernel vector

From a rational null vector, delete redundant equations until there
are fewer equations than variables. Two points of a finite box have
the same image. Their difference solves the original system. The
bound depends on the column count and entry height, not the row count.
-/

namespace SLC.IntegerHull.Box

open Finset

variable {C I : Type} [Fintype C] [Fintype I]

def value (a : C → ℤ) : (C → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ j, (a j:ℚ) * x j
  map_add' x y := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem value_eq (a : C → ℤ) (x : C → ℚ) :
    value a x = ∑ j, (a j:ℚ) * x j := rfl

def up (u : C → ℤ) : C → ℚ := fun j => u j

omit [Fintype I] in
private theorem cancel_eq (M : I → C → ℤ) [Fintype I] (w : I → ℚ) (x : C → ℚ) :
    ∑ i, w i * value (M i) x = ∑ j, (∑ i, w i * (M i j:ℚ)) * x j := by
  simp only [value_eq,mul_sum,← mul_assoc,sum_mul]
  rw [sum_comm]

private theorem fewer (M : I → C → ℤ) (S : Finset I) (x : C → ℚ)
    (ne : x ≠ 0) (hx : ∀ i ∈ S, value (M i) x = 0) :
    ∃ T : Finset I, T.card < Fintype.card C ∧
      ∀ y, (∀ i ∈ T, value (M i) y = 0) → ∀ i ∈ S, value (M i) y = 0 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card < Fintype.card C
    · exact ⟨S,small,fun _ hy => hy⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    change x k ≠ 0 at hk
    have bound : (univ.erase k).card < S.card := by
      have := Fintype.card_pos_iff.mpr (show Nonempty C from ⟨k⟩)
      rw [card_erase_of_mem (mem_univ _),card_univ]
      omega
    obtain ⟨w,hw,⟨l,hl⟩,eq⟩ := null_vector (univ.erase k) S (fun j i => (M i j:ℚ)) bound
    have others (j : C) (hj : j ≠ k) : ∑ i, w i * (M i j:ℚ) = 0 :=
      eq j (mem_erase.mpr ⟨hj,mem_univ _⟩)
    have sumx : ∑ i, w i * value (M i) x = 0 := by
      apply sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · rw [hx i hi,mul_zero]
      · rw [hw i hi,zero_mul]
    rw [cancel_eq,sum_eq_single k] at sumx
    · have all (j : C) : ∑ i, w i * (M i j:ℚ) = 0 := by
        by_cases hj : j = k
        · subst j
          exact (mul_eq_zero.mp sumx).resolve_right hk
        exact others j hj
      have mem : l ∈ S := by_contra fun no => hl (hw l no)
      obtain ⟨T,b,kept⟩ := ih (S.erase l) (erase_ssubset mem)
        (fun i hi => hx i (mem_of_mem_erase hi))
      refine ⟨T,b,fun y hy i hi => ?_⟩
      have rest := kept y hy
      by_cases h : i = l
      · subst i
        have sy : ∑ i, w i * value (M i) y = 0 := by simp [cancel_eq,all]
        rw [sum_eq_single l] at sy
        · exact (mul_eq_zero.mp sy).resolve_left hl
        · intro t _ ht
          by_cases ht' : t ∈ S
          · rw [rest t (mem_erase.mpr ⟨ht,ht'⟩),mul_zero]
          · rw [hw t ht',zero_mul]
        · simp
      exact rest i (mem_erase.mpr ⟨h,hi⟩)
    · intro j _ hj
      rw [others j hj,zero_mul]
    · simp

/-- A box of this radius suffices for m columns of height H. -/
def radius (m H : ℕ) := (2 * m * H + 1)^m

theorem radius_pos (m H : ℕ) : 0 < radius m H := Nat.pow_pos (by omega)

private theorem more (m t H : ℕ) (ht : t < m) :
    (2 * (m * H * radius m H) + 1)^t < (radius m H + 1)^m := by
  let B := radius m H
  have p := radius_pos m H
  have le : 2 * (m * H * B) + 1 ≤ (2 * m * H + 1) * B := by
    rw [add_mul,one_mul]
    exact (show 2 * (m * H * B) = 2 * m * H * B by ring) ▸ Nat.add_le_add_left p _
  calc
    _ ≤ ((2 * m * H + 1) * B)^t := Nat.pow_le_pow_left le _
    _ = (2 * m * H + 1)^t * B^t := mul_pow _ _ _
    _ ≤ B * B^(m-1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) ht.le)
      (Nat.pow_le_pow_right p (by omega))
    _ = B^m := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

private theorem bounded {H B : ℕ} (a : C → ℤ) (ha : ∀ j, (a j).natAbs ≤ H)
    (x : C → Fin (B+1)) :
    |∑ j, a j * ((x j).val:ℤ)| ≤ (↑(Fintype.card C * H * B) : ℤ) := by
  calc
    _ ≤ ∑ j, |a j * ((x j).val:ℤ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : C, (H:ℤ) * B := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have := ha j
      have := (x j).isLt
      exact mul_le_mul (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (abs_nonneg _) (by omega)
    _ = _ := by simp [mul_assoc]

theorem small_kernel (M : I → C → ℤ) {H : ℕ} (height : ∀ i j, (M i j).natAbs ≤ H)
    (S : Finset I) (x : C → ℚ) (ne : x ≠ 0) (hx : ∀ i ∈ S, value (M i) x = 0) :
    ∃ u : C → ℤ, up u ≠ 0 ∧ (∀ j, (u j).natAbs ≤ radius (Fintype.card C) H) ∧
      ∀ i ∈ S, value (M i) (up u) = 0 := by
  classical
  obtain ⟨T,b,ok⟩ := fewer M S x ne hx
  let B := radius (Fintype.card C) H
  let L := Fintype.card C * H * B
  let val (y : C → Fin (B+1)) (i : T) := ∑ j, M i j * ((y j).val:ℤ)
  have bound (y : C → Fin (B+1)) (i : T) : |val y i| ≤ (L:ℤ) := bounded (M i) (height i) y
  let encode (y : C → Fin (B+1)) (i : T) : Fin (2*L+1) :=
    ⟨(val y i + L).toNat,by have := abs_le.mp (bound y i); omega⟩
  have count : Fintype.card (T → Fin (2*L+1)) < Fintype.card (C → Fin (B+1)) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact more _ _ H b
  obtain ⟨y,z,yz,same⟩ := Fintype.exists_ne_map_eq_of_card_lt encode count
  let u (j : C) : ℤ := (y j).val - (z j).val
  refine ⟨u,?_,?_,ok _ ?_⟩
  · intro eq
    apply yz
    funext j
    apply Fin.ext
    have h : (u j:ℚ) = 0 := congrFun eq j
    have e : u j = 0 := by exact_mod_cast h
    unfold u at e
    omega
  · intro j
    change (u j).natAbs ≤ B
    unfold u
    have := (y j).isLt
    have := (z j).isLt
    omega
  · intro i hi
    let t : T := ⟨i,hi⟩
    have h : (val y t + L).toNat = (val z t + L).toNat := congrArg Fin.val (congrFun same t)
    have e : val y t = val z t := by
      have := abs_le.mp (bound y t)
      have := abs_le.mp (bound z t)
      omega
    simp only [value_eq,up,u,Int.cast_sub,mul_sub,sum_sub_distrib,sub_eq_zero]
    exact_mod_cast e

end SLC.IntegerHull.Box
