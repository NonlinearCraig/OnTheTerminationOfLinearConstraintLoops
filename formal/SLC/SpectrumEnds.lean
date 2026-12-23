import SLC.SpectrumEndsMinimum
import SLC.SpectrumEndsBounds
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Integral transition polyhedra for the endpoints of Theorem 37

The bounded box is obtained by interpolation first in the second
coordinate and then in the first. A decrement edge or identity edge
lies between two integer edges. Each interpolation uses the same
weights on the sources and on the targets.
-/

namespace SLC.SpectrumEnds

open SLC.Spectrum

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem box_vertical {t : ℕ} {u : ℤ} (hl : 0 ≤ u) (hu : u ≤ (t : ℤ)-1)
    {v : F} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Hull (box t) ![(u : F),v] ![(u : F)+2*v-1,v] := by
  refine Hull.segment hv hv' (fun z => ![(u : F),z]) (fun z => ![(u : F)+2*z-1,z])
    ?_ ?_ ?_ ?_
  · intro a
    funext j
    fin_cases j <;> simp; ring
  · intro a
    funext j
    fin_cases j <;> simp; ring
  · have e : box t ![u,0] ![u-1,0] := by simp [box,hl,hu]
    convert Hull.basic (F := F) e using 1 <;> funext j <;> fin_cases j <;> simp [embed]
  · have e : box t ![u,1] ![u+2-1,1] := by simp [box,hl,hu]
    convert Hull.basic (F := F) e using 1 <;> funext j <;> fin_cases j <;> simp [embed]

theorem box_hull (t : ℕ) (x y : Fin 2 → F) :
    MatrixStep (boxRows t) x y ↔ Hull (boxRows t).Step x y := by
  refine ⟨?_,fun h => h.matrixStep⟩
  rw [box_matrix_iff,boxRows_eq]
  rintro ⟨lo,hi,v,v',a,b⟩
  have lo' : (↑(0 : ℤ) : F) ≤ x 0 := by simpa
  have hi' : x 0 ≤ (↑((t : ℤ)-1) : F) := by simpa
  have ok : 0 ≤ (t : ℤ)-1 := by exact_mod_cast lo'.trans hi'
  have h := Hull.segment lo' hi' (fun z => ![z,x 1]) (fun z => ![z+2*x 1-1,x 1])
    (by intro c; funext j; fin_cases j <;> simp; ring)
    (by intro c; funext j; fin_cases j <;> simp <;> ring)
    (box_vertical le_rfl ok v v') (box_vertical ok le_rfl v v')
  convert h using 1 <;> funext j <;> fin_cases j <;> simp [a,b]

variable [Archimedean F]

private theorem down_top (t : Option ℕ) (x : F) (h : ∀ n, t = some n → x ≤ (n : F)) :
    ∃ u : ℤ, x ≤ (u : F) ∧ upper t u := by
  cases t with
  | none =>
    obtain ⟨u,hu⟩ := exists_int_ge x
    exact ⟨u,hu,trivial⟩
  | some n => exact ⟨n,by simpa using h n rfl,le_rfl⟩

theorem down_hull (t : Option ℕ) (x y : Fin 1 → F) :
    MatrixStep (downRows t) x y ↔ Hull (downRows t).Step x y := by
  refine ⟨?_,fun h => h.matrixStep⟩
  rw [down_matrix_iff,downRows_eq]
  rintro ⟨lo,hi,a⟩
  obtain ⟨u,hu,up⟩ := down_top t (x 0) hi
  have lu : 1 ≤ u := by exact_mod_cast lo.trans hu
  have first : down t ![1] ![0] := by
    refine ⟨le_rfl,?_,by simp⟩
    cases t <;> simp only [upper] at up ⊢
    exact lu.trans up
  have last : down t ![u] ![u-1] := ⟨lu,up,rfl⟩
  have h := Hull.segment (R := down t) lo hu (fun z => ![z]) (fun z => ![z-1])
    (by intro c; funext j; fin_cases j; simp)
    (by intro c; funext j; fin_cases j; simp; ring)
    (by convert Hull.basic (F := F) first using 1 <;> funext j <;> fin_cases j <;> simp [embed])
    (by convert Hull.basic (F := F) last using 1 <;> funext j <;> fin_cases j <;> simp [embed])
  convert h using 1 <;> funext j <;> fin_cases j <;> simp [a]

theorem identity_hull (x y : Fin 1 → F) :
    MatrixStep identityRows x y ↔ Hull identityRows.Step x y := by
  refine ⟨?_,fun h => h.matrixStep⟩
  rw [identity_matrix_iff,identityRows_eq]
  intro a
  obtain ⟨l,hl⟩ := exists_int_le (x 0)
  obtain ⟨u,hu⟩ := exists_int_ge (x 0)
  have h := Hull.segment (R := identity) hl hu (fun z => ![z]) (fun z => ![z])
    (by intro c; funext j; fin_cases j; simp)
    (by intro c; funext j; fin_cases j; simp)
    (by convert Hull.basic (F := F) (show identity ![l] ![l] from rfl) using 1 <;>
      funext j <;> fin_cases j <;> simp [embed])
    (by convert Hull.basic (F := F) (show identity ![u] ![u] from rfl) using 1 <;>
      funext j <;> fin_cases j <;> simp [embed])
  convert h using 1 <;> funext j <;> fin_cases j <;> simp [a]

end SLC.SpectrumEnds
