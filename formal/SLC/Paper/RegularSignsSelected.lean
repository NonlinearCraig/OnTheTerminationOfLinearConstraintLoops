import SLC.Paper.RegularSignsSupport
import SLC.Paper.RegularSignsAffine

/-!
# Simultaneous positivity of prescribed rows over either field

Every prescribed nonnegative coordinate with divergent sum passes the
polynomial test. This includes the constant scale as an additional
prescribed coordinate.
-/

namespace SLC.RegularSigns
open Chain Covers Homogeneous
open Polynomial (Degree BoundedSum)

variable {I J K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {d : ℕ} {φ : K →+* ℝ} [Fintype I] [Fintype J]
  {A B : I → Point K d →ₗ[K] K} {c : I → K}

theorem Polynomial.prescribed (ord : Monotone φ)
    (E : J → Point K d →ₗ[K] K) (rows : ∀ j, ∃ i, A i = E j ∧ B i = 0)
    (x : ℕ → Point K d) (run : ∀ n i, 0 ≤ A i (x n) + B i (x (n+1)))
    (slow : Slow φ x) (div : ∀ j, ¬ BoundedSum (fun n => φ (E j (x n)))) :
    ∃ z : ℕ → Point K d, (∀ n i, 0 ≤ A i (z n) + B i (z (n+1))) ∧
      (∀ j n, 1 ≤ E j (z n)) ∧ ∀ a : Point K d →ₗ[K] K, Degree d (fun n => a (z n)) := by
  obtain ⟨z,hz,deg,sel⟩ := Polynomial.common_witness A B E rows d
  refine ⟨z,hz,fun j => (sel j).1 ?_,deg⟩
  by_contra bad
  obtain ⟨i,ha,hb⟩ := rows j
  exact div j (Polynomial.failed_bound_field ord bad x run
    (fun n => by simpa only [ha,hb,LinearMap.zero_apply,add_zero] using run n i) slow)

/-- Normalize the output scale after preserving all prescribed coordinates
and the unit coordinate in one application of the polynomial alternative. -/
theorem affine_prescribed (ord : Monotone φ)
    (E : J → Point K d →ₗ[K] K)
    (rows : ∀ j, ∃ i, A i = E j ∧ B i = 0 ∧ c i = 0)
    (x : ℕ → Point K d) (run : ∀ n, Edge A B c (x n) (x (n+1))) (slow : Slow φ x)
    (div : ∀ j, ¬ BoundedSum (fun n => φ (E j (x n)))) :
    ∃ y : ℕ → Point K d, (∀ n, Edge A B c (y n) (y (n+1))) ∧
      (∀ j n, 0 < E j (y n)) ∧
      ∀ a : Point K d →ₗ[K] K, Degree (d+1) (fun n => a (y n)) := by
  let P : Unit ⊕ J → Point K (d+1) →ₗ[K] K := Sum.elim (fun _ => coordinate 0)
    (fun j => (E j).comp tail)
  have lifted (n : ℕ) : ∀ i, 0 ≤ source A c i (pack (x n)) + target B i (pack (x (n+1))) := by
    rw [valid,pack_zero,pack_zero,tail_pack,tail_pack]
    exact ⟨zero_le_one,rfl,fun i => by rw [mul_one]; exact run n i⟩
  have selected : ∀ j, ∃ i, source A c i = P j ∧ target B i = 0 := by
    rintro (u|j)
    · exact ⟨.inl (),rfl,rfl⟩
    obtain ⟨i,ha,hb,hc⟩ := rows j
    refine ⟨.inr (.inr i),?_⟩
    simp [P,source,target,ha,hb,hc]
  have unbounded : ∀ j, ¬ BoundedSum (fun n => φ (P j (pack (x n)))) := by
    rintro (u|j)
    · change ¬ BoundedSum (fun n => φ (pack (x n) 0))
      rintro ⟨C,hC⟩
      obtain ⟨n,hn⟩ := exists_nat_gt C
      exact hn.not_ge (by simpa [pack_zero] using hC n)
    simpa only [P,Sum.elim_inr,LinearMap.comp_apply,tail_pack] using div j
  obtain ⟨z,edges,unit,degree⟩ := Polynomial.prescribed ord P selected
    (fun n => pack (x n)) lifted (slow_pack slow) unbounded
  let s := z 0 0
  have pos : 0 < s := zero_lt_one.trans_le (unit (.inl ()) 0)
  have scale (n : ℕ) : z n 0 = s := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((valid A B c _ _).mp (edges n)).2.1.trans ih
  let y (n : ℕ) := s⁻¹ • tail (z n)
  refine ⟨y,fun n i => ?_,fun j n => ?_,fun a => ?_⟩
  · have row := ((valid A B c _ _).mp (edges n)).2.2 i
    rw [scale] at row
    simp only [y,map_smul,smul_eq_mul,← mul_add]
    rw [le_inv_mul_iff₀ pos,mul_comm s]
    exact row
  · rw [show y n = s⁻¹ • tail (z n) from rfl,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr pos) (zero_lt_one.trans_le (unit (.inr j) n))
  · simpa only [y,LinearMap.smul_apply,LinearMap.comp_apply,map_smul] using
      degree (s⁻¹ • (a.comp tail))

end SLC.RegularSigns
