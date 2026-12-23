import SLC.Paper.SaturatedRank
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lemma 22. Saturating a polynomial kernel at every real parameter

Starting over the rationals or the reals, select independent original
rows, form the Gram adjugate and divide by a common factor. Show that the
result includes the values of all real polynomial solutions, even if the
coefficients used to compute the projector were rational.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {l r s : ℕ} {F : Type} [Field F]
  {L : Matrix (Fin l) (Fin s) F[X]} {D : Matrix (Fin r) (Fin s) F[X]}
  {g h : F[X]} {K : Matrix (Fin s) (Fin s) F[X]}

/-- A choice of original rows, independent over the polynomial domain
and sufficient to test every polynomial column. -/
structure Selected (L : Matrix (Fin l) (Fin s) F[X]) (D : Matrix (Fin r) (Fin s) F[X]) :
    Prop where
  independent : Independent D
  rows : ∀ i, ∃ j, D i = L j
  same : ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0

theorem select (L : Matrix (Fin l) (Fin s) F[X]) :
    ∃ r ≤ s, ∃ D : Matrix (Fin r) (Fin s) F[X], Selected L D := by
  obtain ⟨r, le, D, ind, rows, same⟩ := select_rows L
  exact ⟨r, le, D, ind, rows, same⟩

theorem Reduction.extend (q : Reduction D g K h) (sel : Selected L D)
    {A : Type} [CommRing A] [IsDomain A] (f : F[X] →+* A) (ne : f g ≠ 0) :
    Acts (L.map f) (K.map f) (f h) := by
  have p := q.acts sel.same
  constructor
  · exact congrArg (fun T : Matrix (Fin s) (Fin s) F[X] => T.map f) p.symm
  · rw [← Matrix.map_mul, p.kill]
    exact Matrix.map_zero f (map_zero f)
  · intro y sol
    have dy : D.map f *ᵥ y = 0 := by
      funext i
      obtain ⟨j, eq⟩ := sel.rows i
      change (fun t => f (D i t)) ⬝ᵥ y = 0
      rw [eq]
      exact congrFun sol j
    have rawEq : f g • K.map f = (f g * f h) • (1 : Matrix (Fin s) (Fin s) A) -
        (Dᵀ * (gram D).adjugate).map f * D.map f := by
      have e := congrArg (fun T : Matrix (Fin s) (Fin s) F[X] => T.map f) q.numer.symm
      change (g • K).map f = (raw D (gram D).adjugate (gram D).det).map f at e
      rw [raw, q.denom] at e
      rw [← Matrix.map_mul]
      apply Matrix.ext
      intro i j
      simpa [-Matrix.map_mul, Matrix.one_apply, apply_ite f] using congrArg (fun T => T i j) e
    have eq := congrArg (fun T => T *ᵥ y) rawEq
    simp only [smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, dy, mulVec_zero,
      sub_zero, ← smul_smul] at eq
    funext i
    exact mul_left_cancel₀ ne (congrFun eq i)

/-- Choose the global sign without changing the coprimality witness
or the projector. -/
theorem Reduction.orient (q : Reduction D g K h) (e : F →+* ℝ) :
    ∃ g' K' h', Reduction D g' K' h' ∧ ∀ t : ℝ, 0 < h'.eval₂ e t := by
  have p := q.acts (L := D) (fun _ => Iff.rfl)
  have ne (t : ℝ) : h.eval₂ e t ≠ 0 := p.den_ne (eval₂RingHom e t) q.primitive
  have same (a b : ℝ) (ha : h.eval₂ e a ≤ 0) (hb : 0 ≤ h.eval₂ e b) : False := by
    obtain ⟨z, hz⟩ := intermediate_value_univ a b (h.continuous_eval₂ e) ⟨ha, hb⟩
    exact ne z hz
  rcases (ne 0).lt_or_gt with neg | pos
  · refine ⟨-g, -K, -h, q.flip, fun t => ?_⟩
    rw [eval₂_neg, neg_pos]
    exact lt_of_not_ge fun ht => same 0 t neg.le ht
  · exact ⟨g, K, h, q, fun t => lt_of_not_ge fun ht => same t 0 ht pos.le⟩

/-- All conclusions about a single real fiber, keeping the original
coefficient field for matrix construction. -/
structure Fiber (L : Matrix (Fin l) (Fin s) F[X]) (r : ℕ)
    (K : Matrix (Fin s) (Fin s) F[X]) (h : F[X]) (e : F →+* ℝ) (t : ℝ) : Prop where
  positive : 0 < h.eval₂ e t
  kill : L.map (eval₂RingHom e t) * K.map (eval₂RingHom e t) = 0
  rank : ((Q K h).map (eval₂RingHom e t)).rank = r
  image : ∀ v, (∃ x, K.map (eval₂RingHom e t) *ᵥ x = v) ↔ (Q K h).map (eval₂RingHom e t) *ᵥ v = 0
  values : ∀ v, (∃ y, L.map (mapRingHom e) *ᵥ y = 0 ∧ evalRingHom t ∘ y = v) ↔
    ∃ x, K.map (eval₂RingHom e t) *ᵥ x = v

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem lemma22 (sel : Selected L D) (lt : r < s) (e : F →+* ℝ) :
    ∃ g K h, Reduction D g K h ∧ Acts L K h ∧ ∀ t, Fiber L r K h e t := by
  obtain ⟨_, _, _, q₀⟩ := reduce D lt sel.independent.gram_ne
  obtain ⟨g, K, h, q, pos⟩ := q₀.orient e
  have p := q.acts sel.same
  have pr := q.extend sel (mapRingHom e) (Polynomial.map_ne_zero q.nonzero)
  refine ⟨g, K, h, q, p, fun t => ?_⟩
  let f := eval₂RingHom e t
  have ne : f h ≠ 0 := (pos t).ne'
  refine ⟨pos t, p.kill_map f, q.rank f ne, p.image_iff f ne, ?_⟩
  intro v
  have onto : Function.Surjective (evalRingHom t) := fun a => ⟨C a, eval_C⟩
  have ne' : evalRingHom t (mapRingHom e h) ≠ 0 := by
    change (h.map e).eval t ≠ 0
    rw [eval_map]
    exact ne
  rw [pr.values (evalRingHom t) ne' onto]
  have eq : (K.map (mapRingHom e)).map (evalRingHom t) = K.map f := by
    ext i j
    exact eval_map e t
  rw [eq]

/-- For a nonzero polynomial solution the strict rank inequality follows
from row selection. No row basis or rank promise is required as input. -/
theorem saturate (L : Matrix (Fin l) (Fin s) F[X]) (e : F →+* ℝ)
    {y : Fin s → F[X]} (sol : L *ᵥ y = 0) (ny : y ≠ 0) :
    ∃ r < s, ∃ D : Matrix (Fin r) (Fin s) F[X], ∃ g K h,
      Selected L D ∧ Reduction D g K h ∧ Acts L K h ∧ ∀ t, Fiber L r K h e t := by
  obtain ⟨r, le, D, sel⟩ := select L
  have lt : r < s := lt_of_le_of_ne le (by
    intro eq
    subst r
    exact ny (sel.independent.full ((sel.same _).mpr sol)))
  obtain ⟨g, K, h, q, p, fib⟩ := lemma22 sel lt e
  exact ⟨r, lt, D, g, K, h, sel, q, p, fib⟩

end
end SLC.Saturated
