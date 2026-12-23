import SLC.Paper.UniformFactor
import SLC.Paper.PencilBasisClear
import Mathlib.RingTheory.Polynomial.Content

/-! Clear the rational common divisor once. Every quotient by its
primitive integral representative is integral, with the same positive
scale for all entries and with the factor height proved by interpolation. -/

namespace SLC.Uniform
open Matrix Polynomial PencilBasis
noncomputable section

theorem lift_C (z : ℤ) : liftQ (C z) = C (z : ℚ) := by
  simp [liftQ]

theorem clear_den (p : ℚ[X]) :
    ∃ (d : ℤ) (z : ℤ[X]), d ≠ 0 ∧ liftQ z = C (d : ℚ)*p := by
  let M : Matrix (Fin 1) (Fin 1) ℚ[X] := Matrix.of fun _ _ => p
  obtain ⟨D,Z,hd,eq⟩ := clear_matrix M (n := p.natDegree) (fun _ _ => le_rfl)
  have e : liftQ (Z 0 0) = C D*p := congrArg (fun W => W 0 0) eq
  have ne : (D.den : ℚ) ≠ 0 := by exact_mod_cast D.den_pos.ne'
  refine ⟨D.num,C (D.den : ℤ)*Z 0 0,?_,?_⟩
  · intro h
    have hh := Rat.mul_den_eq_num D
    rw [h,Int.cast_zero] at hh
    exact (mul_ne_zero hd ne) hh
  · rw [map_mul,lift_C,e,← mul_assoc,← map_mul,Int.cast_natCast,mul_comm _ D,
      Rat.mul_den_eq_num]

theorem primitive_scale {g : ℚ[X]} (hg : g ≠ 0) :
    ∃ (c : ℚ) (G : ℤ[X]), 0 < c ∧ G.IsPrimitive ∧ g = C c * liftQ G := by
  obtain ⟨d,z,nd,ez⟩ := clear_den g
  have n : (d : ℚ) ≠ 0 := by exact_mod_cast nd
  let c := (z.content : ℚ)/d
  have e : g = C c * liftQ z.primPart := by
    apply mul_left_cancel₀ (C_ne_zero.mpr n)
    rw [← ez,← mul_assoc,← map_mul,show (d : ℚ)*c = z.content by
      unfold c; rw [mul_div_cancel₀ _ n],← lift_C,← map_mul,← z.eq_C_content_mul_primPart]
  rcases lt_trichotomy c 0 with neg | eq | pos
  · refine ⟨-c,-z.primPart,neg_pos.mpr neg,?_,?_⟩
    · exact fun a h => z.isPrimitive_primPart a (dvd_neg.mp h)
    · rw [map_neg,map_neg,neg_mul_neg,← e]
  · exact (hg (by rw [e,eq,map_zero,zero_mul])).elim
  · exact ⟨c,z.primPart,pos,z.isPrimitive_primPart,e⟩

theorem integral_quotient {f G : ℤ[X]} {p : ℚ[X]} (hg : G.IsPrimitive)
    (e : liftQ f = liftQ G * p) : ∃ P : ℤ[X], liftQ P = p ∧ f = G * P := by
  obtain ⟨d,z,nd,ez⟩ := clear_den p
  have e' : C d*f = G*z := by
    apply liftQ_injective
    rw [map_mul,lift_C,e,map_mul,ez,mul_left_comm]
  have div : C d ∣ z := by
    rw [← dvd_content_iff_C_dvd]
    have a : C d ∣ G*z := ⟨f,e'.symm⟩
    rwa [← dvd_content_iff_C_dvd,content_mul,hg.content_eq_one,one_mul] at a
  obtain ⟨P,rfl⟩ := div
  have he : liftQ P = p := by
    rw [map_mul,lift_C] at ez
    exact mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast nd : (d : ℚ) ≠ 0)) ez
  exact ⟨P,he,liftQ_injective (by rw [map_mul,he,e])⟩

theorem uniform_quotients {g : ℚ[X]} (hg : g ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ ∀ (f : ℤ[X]) (p : ℚ[X]) (d H : ℕ),
      liftQ f = g*p → f.natDegree ≤ d → Height f H →
      ∃ P : ℤ[X], liftQ P = C c*p ∧ P.natDegree ≤ d ∧ Height P (factorHeight d H) := by
  obtain ⟨c,G,pos,prim,e⟩ := primitive_scale hg
  refine ⟨c,pos,fun f p d H eq df hf => ?_⟩
  rw [e,mul_assoc,mul_left_comm] at eq
  obtain ⟨P,he,hf'⟩ := integral_quotient prim eq
  exact ⟨P,he,degree_quotient prim.ne_zero hf' df,factor_height prim.ne_zero hf' df hf⟩

end
end SLC.Uniform
