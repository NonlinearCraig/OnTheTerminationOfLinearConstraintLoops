import SLC.Paper.IntegerLiftMinor

/-!
# Lifting a compatible residue word through polynomial matrix identities

The correction is made on the integral basis rows. This avoids any
rational division of a residue word. Only the final projection uses the
degree-one bound for V.
-/

namespace SLC.IntegerLift
open Polynomial Finset

abbrev rat := Int.castRingHom ℚ

variable {N S R : Type} [Fintype N] [Fintype S] [Fintype R]
    [DecidableEq N] [DecidableEq R] [DecidableEq S]
    (M : Matrix S N ℤ[X]) (E : Matrix R N ℤ[X])
    (U : Matrix R S ℤ[X]) (V : Matrix S R ℚ[X]) (I : R → N)
    (b : Word S ℤ)

noncomputable def rational {ι κ : Type} (A : Matrix κ ι ℤ[X]) : Matrix κ ι ℚ[X] :=
  A.map (Polynomial.mapRingHom rat)

noncomputable def P₀ : Matrix S S ℚ[X] := 1 - V * rational U

def Residue (m : ℕ) (r : Word N (ZMod m)) : Prop :=
  run (M.map (Polynomial.mapRingHom (Int.castRingHom (ZMod m)))) r =
    castWord (Int.castRingHom (ZMod m)) b

omit [Fintype S] [DecidableEq N] [DecidableEq S] in
theorem integral_error {m : ℕ} (r : Word N (ZMod m)) (hr : Residue M b m r) :
    ∃ x : Word N ℤ, ∃ d : Word S ℤ, b = run M x + (m : ℤ) • d := by
  let x : Word N ℤ := fun j t => (r j t).cast
  let f := Int.castRingHom (ZMod m)
  have e : castWord f x = r := by funext j t; exact ZMod.intCast_zmod_cast _
  have h : castWord f (run M x) = castWord f b := by rw [← run_map,e]; exact hr
  refine ⟨x,fun i t => (b i t - run M x i t)/(m : ℤ),?_⟩
  funext i t
  have d : (m : ℤ) ∣ b i t - run M x i t :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (congrFun (congrFun h i) t)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.mul_ediv_cancel' d,add_sub_cancel]

omit [DecidableEq S] in
theorem basis_correction (hE : E = U * M)
    (r : Word N (ZMod (modulus E I))) (hr : Residue M b (modulus E I) r) (k : ℕ) :
    ∃ x : Word N ℤ, Agree k (run E x) (run U b) := by
  obtain ⟨x,d,h⟩ := integral_error M b r hr
  obtain ⟨y,hy⟩ := minor_lift E I k (run U d)
  refine ⟨x+y,?_⟩
  rw [run_add,h,run_add,run_smul,← run_mul,← hE]
  intro i t ht
  simp only [Pi.add_apply,hy i t ht]

omit [Fintype N] [DecidableEq N] [DecidableEq R] in
theorem projector (hE : E = U * M) (hM : rational M = V * rational E) :
    P₀ U V * rational M = 0 := by
  have up : rational E = rational U * rational M := by
    rw [hE,rational,Matrix.map_mul]
    rfl
  rw [P₀,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,← up,← hM,sub_self]

omit [DecidableEq N] [DecidableEq R] in
theorem project_prefix (hM : rational M = V * rational E)
    (hV : ∀ i j, (V i j).natDegree ≤ 1) (hb : run (P₀ U V) (castWord rat b) = 0)
    {ℓ : ℕ} {x : Word N ℤ} (hx : Agree (ℓ+1) (run E x) (run U b)) :
    Agree ℓ (run M x) b := by
  have eq : run V (castWord rat (run U b)) = castWord rat b := by
    rw [P₀,run_sub,run_one,run_mul,rational,run_map,sub_eq_zero] at hb
    exact hb.symm
  have lift : castWord rat (run M x) = run V (castWord rat (run E x)) := by
    rw [← run_map,← run_map]
    change run (rational M) _ = run V (run (rational E) _)
    rw [hM,run_mul]
  have hx' : Agree (ℓ+1) (castWord rat (run E x)) (castWord rat (run U b)) := by
    intro j t ht
    exact congrArg rat (hx j t ht)
  intro i t ht
  have fit : Fits V (ℓ+1) t := by
    intro a j d hd
    have := (le_natDegree_of_mem_supp d hd).trans (hV a j)
    omega
  have h : castWord rat (run M x) i t = castWord rat b i t := by
    rw [lift,run_local hx' fit,eq]
  exact Int.cast_injective (α := ℚ) h

theorem lift_word (hE : E = U * M) (hM : rational M = V * rational E)
    (hV : ∀ i j, (V i j).natDegree ≤ 1) (hb : run (P₀ U V) (castWord rat b) = 0)
    (r : Word N (ZMod (modulus E I))) (hr : Residue M b (modulus E I) r) (ℓ : ℕ) :
    ∃ x : Word N ℤ, Agree ℓ (run M x) b := by
  obtain ⟨x,hx⟩ := basis_correction M E U I b hE r hr (ℓ+1)
  exact ⟨x,project_prefix M E U V b hM hV hb hx⟩

omit [DecidableEq N] [DecidableEq R] in
theorem necessary (hE : E = U * M) (hM : rational M = V * rational E)
    {ℓ : ℕ} {x : Word N ℤ} (hx : Agree ℓ (run M x) b) (m : ℕ) :
    (∃ r : Word N (ZMod m), Agree ℓ
      (run (M.map (Polynomial.mapRingHom (Int.castRingHom (ZMod m)))) r)
      (castWord (Int.castRingHom (ZMod m)) b)) ∧
    (∀ t, Fits (P₀ U V) ℓ t → ∀ i, run (P₀ U V) (castWord rat b) i t = 0) := by
  constructor
  · refine ⟨castWord (Int.castRingHom (ZMod m)) x,?_⟩
    rw [run_map]
    exact fun i t ht => congrArg _ (hx i t ht)
  · have h : Agree ℓ (castWord rat (run M x)) (castWord rat b) :=
      fun i t ht => congrArg rat (hx i t ht)
    intro t fit i
    rw [← run_local h fit,← run_map]
    change run (P₀ U V) (run (rational M) _) i t = _
    rw [← run_mul,projector M E U V hE hM,run_zero]
    rfl

end SLC.IntegerLift
