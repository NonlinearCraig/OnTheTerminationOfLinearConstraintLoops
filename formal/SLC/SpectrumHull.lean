import SLC.SpectrumRows
import SLC.SpectrumEndsMatrix
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases

/-!
# Integer hull of the four-coordinate spectrum graph

Interpolate first in x and then in u. At each endpoint both coordinates
depend affinely on y and s with integral coefficients. Bounding y and s
between integers then reduces the graph to integer edges. The unrestricted
fourth coordinate, when present without a timer, is bracketed by two
ordinary integers.
-/

namespace SLC.Spectrum

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {M : ℕ} {t : Option ℕ}

private def Supported (M : ℕ) (t : Option ℕ) (x : Point F) :=
  Hull (Step M t) x (advance t x)

omit [IsStrictOrderedRing F] in
private theorem basic {x : Vec 4} (h : eligible M t x) : Supported M t (embed F x) := by
  have eq : advance t (embed F x) = embed F (advance t x) := by
    funext i
    fin_cases i <;> simp [advance,embed]
  unfold Supported
  rw [eq]
  exact .basic ((over_int _ _ _ _).mp ((over_iff _ _ _ _).mpr ⟨h,rfl⟩))

private theorem segment {l x u : F} (hl : l ≤ x) (hu : x ≤ u) (f : F → Point F)
    (aff : ∀ a, f (a*l+(1-a)*u) = a • f l + (1-a) • f u)
    (h₁ : Supported M t (f l)) (h₂ : Supported M t (f u)) :
    Supported M t (f x) := by
  refine Hull.segment hl hu f (fun r => advance t (f r)) aff ?_ h₁ h₂
  intro a
  dsimp only
  rw [aff]
  funext i
  fin_cases i <;> simp [advance,smul_eq_mul] <;> ring

variable [Archimedean F]

private theorem from_nat (l : ℕ) {x : F} (hl : (l : F) ≤ x) (f : F → Point F)
    (aff : ∀ a u, f (a*l+(1-a)*u) = a • f l + (1-a) • f u)
    (base : ∀ n : ℕ, l ≤ n → Supported M t (f n)) :
    Supported M t (f x) := by
  obtain ⟨u,hu⟩ := exists_nat_gt x
  exact segment hl hu.le f (fun a => aff a u) (base l le_rfl)
    (base u (Nat.cast_le.mp (hl.trans hu.le)))

/-- Fix integral affine choices for the left and right endpoint
coordinates. Their interpolation in the two independent nonnegative
directions remains in the hull. -/
private theorem slopes {Y S : F} (hy : 1 ≤ Y) (hs : 0 ≤ S)
    (m k c d : ℤ) (hm : 0 ≤ m ∧ m ≤ M) (hk : 0 ≤ k ∧ k ≤ K t)
    (ok : ∀ s : ℤ, 0 ≤ s →
      0 ≤ enabled t * (c+d*s) ∧ enabled t * (c+d*s) ≤ ceiling t * s) :
    Supported M t ![(m : F)*Y + k*S,Y,S,(c : F) + d*S] := by
  refine from_nat 1 (by simpa using hy : (1 : ℕ) ≤ Y)
    (fun y => ![(m : F)*y + k*S,y,S,(c : F) + d*S]) ?_ ?_
  · intro a u
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  intro y hy'
  refine from_nat 0 (by simpa using hs : (0 : ℕ) ≤ S)
    (fun s => ![(m : F)*y + k*s,(y : F),s,(c : F) + d*s]) ?_ ?_
  · intro a u
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  intro s _
  let z : Vec 4 := ![m*y+k*s,(y : ℤ),(s : ℤ),c+d*s]
  have eligibleZ : eligible M t z := by
    have yn : 0 ≤ (y : ℤ) := by omega
    have sn : 0 ≤ (s : ℤ) := by omega
    exact ⟨show (1 : ℤ) ≤ y by omega,sn,add_nonneg (mul_nonneg hm.1 yn) (mul_nonneg hk.1 sn),
      add_le_add (mul_le_mul_of_nonneg_right hm.2 yn) (mul_le_mul_of_nonneg_right hk.2 sn),
      ok s sn⟩
  have ze : embed F z = ![(m : F)*y+k*s,(y : F),(s : F),(c : F)+d*s] := by
    funext i
    fin_cases i <;> simp [z,embed]
  dsimp only
  rw [← ze]
  exact basic eligibleZ
private theorem timer_interval (ht : ∀ n, t = some n → 1 ≤ n)
    {Y S U : F} (hy : 1 ≤ Y) (hs : 0 ≤ S)
    (hu : 0 ≤ (enabled t : F) * U ∧ (enabled t : F) * U ≤ (ceiling t : F) * S)
    (m k : ℤ) (hm : 0 ≤ m ∧ m ≤ M) (hk : 0 ≤ k ∧ k ≤ K t) :
    Supported M t ![(m : F)*Y + k*S,Y,S,U] := by
  let f : F → Point F := fun u => ![(m : F)*Y + k*S,Y,S,u]
  have aff (l r a : F) : f (a*l+(1-a)*r) = a • f l + (1-a) • f r := by
    funext i
    fin_cases i <;> simp [f,smul_eq_mul] <;> ring
  cases t with
  | none =>
    obtain ⟨N,hN⟩ := exists_nat_gt |U|
    obtain ⟨lo,hi⟩ := abs_le.mp hN.le
    have fixed (c : ℤ) : Supported M none (f c) := by
      simpa [f] using slopes hy hs m k c 0 hm hk (by simp [enabled,ceiling])
    refine segment lo hi f (aff _ _) ?_ ?_
    · simpa only [Int.cast_neg,Int.cast_natCast] using fixed (-(N : ℤ))
    · simpa only [Int.cast_natCast] using fixed N
  | some n =>
    have hn : 1 ≤ n := ht _ rfl
    have nn : 0 ≤ ceiling (some n) := by
      rw [ceiling]
      exact mul_nonneg (by omega) (by have := K_pos (some n); omega)
    simp only [enabled,Int.cast_one,one_mul] at hu
    refine segment hu.1 hu.2 f (aff _ _) ?_ ?_
    · simpa [f] using slopes hy hs m k 0 0 hm hk (by
        intro s h
        simpa using mul_nonneg nn h)
    · simpa [f] using slopes hy hs m k 0 (ceiling (some n)) hm hk (by
        intro s h
        simpa [enabled] using mul_nonneg nn h)

private theorem support (ht : ∀ n, t = some n → 1 ≤ n)
    {x : Point F} (h : eligible M t x) : Supported M t x := by
  obtain ⟨hy,hs,lo,hi,hu⟩ := h
  let f : F → Point F := fun z => ![z,x 1,x 2,x 3]
  have e : f (x 0) = x := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  refine segment lo hi f ?_ ?_ ?_
  · intro a
    funext i
    fin_cases i <;> simp [f,smul_eq_mul] <;> ring
  · simpa [f] using timer_interval ht hy hs hu 0 0
      (show 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ M by omega) (by have := K_pos t; omega)
  · simpa [f] using timer_interval ht hy hs hu M (K t) ⟨by omega,le_rfl⟩
      ⟨by have := K_pos t; omega,le_rfl⟩

/-- Over any Archimedean ordered field, the graph cut out by the
fourteen rows is exactly the convex hull of its integer edges. -/
theorem rows_hull (M : ℕ) (t : Option ℕ) (ht : ∀ n, t = some n → 1 ≤ n)
    (x y : Fin 4 → F) :
    MatrixStep (rows M t) x y ↔ Hull (rows M t).Step x y := by
  refine ⟨fun h => ?_,fun h => h.matrixStep⟩
  have e : Over M t x y := by
    simp only [MatrixStep,rows_A,rows_B] at h
    exact h
  obtain ⟨hh,rfl⟩ := (over_iff _ _ _ _).mp e
  rw [rows_eq]
  exact support ht hh

end SLC.Spectrum
