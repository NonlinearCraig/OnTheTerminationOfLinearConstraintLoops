import SLC.Paper.Saturated
import SLC.Paper.SeparationGlue
import SLC.Paper.SeparationInverse
import SLC.Paper.BernsteinRat

/-!
# Theorem 24. The fixed-support polynomial criterion

The input arrays are the rows in the chosen support. The Boolean flag
is true for ranking and false for runtime. Both tests use all real
parameters of the open interval. The proofs give a finite degree
without a numerical bound on that degree.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {n r s : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {A B : Fin s → Fin n → F} {c : Fin s → F} {ranking : Bool}
  {D : Matrix (Fin r) (Fin s) F[X]} {g h : F[X]} {K : Matrix (Fin s) (Fin s) F[X]}

/-- A polynomial certificate with exactly the prescribed support. -/
def Certificate (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) : Prop :=
  ∃ (d : ℕ) (Y : Fin s → F[X]), Dual.PolyKernel A B d Y ∧ (∀ i, Y i ≠ 0) ∧
    0 < ∑ i, (if ranking then (Y i).coeff 0 else Dual.atOne (Y i)) * c i

theorem Certificate.rank_lt (cert : Certificate A B c ranking) (e : F →+* ℝ)
    (he : StrictMono e) : genericRank (pencil A B) < s := by
  obtain ⟨d,Y,ker,supp,obj⟩ := cert
  have hs : 0 < s := by
    by_contra! h
    have z : s = 0 := Nat.eq_zero_of_le_zero h
    subst s
    simp at obj
  obtain ⟨r,lt,D,_,_,_,sel,_⟩ := necessary24 e he hs ker supp c
  exact sel.generic_rank.trans_lt lt

theorem Certificate.conditions (cert : Certificate A B c ranking) (e : F →+* ℝ)
    (he : StrictMono e) (p : Acts (pencil A B) K h) :
    Conditions (realQ e K h) (e ∘ c) ranking := by
  have hs := Nat.zero_lt_of_lt (cert.rank_lt e he)
  obtain ⟨d,Y,ker,supp,obj⟩ := cert
  have a := necessary_of_acts e he hs ker supp p c
  refine ⟨a.interior, ?_⟩
  cases ranking
  · exact a.runtime obj
  · exact a.ranking obj

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem map_pencil (A B : Fin s → Fin n → F) (e : F →+* ℝ) :
    (pencil A B).map (mapRingHom e) = pencil (fun i => e ∘ A i) (fun i => e ∘ B i) := by
  apply Matrix.ext
  intro i j
  simp [pencil]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem map_Q (K : Matrix (Fin s) (Fin s) F[X]) (h : F[X]) (e : F →+* ℝ) :
    realQ e K h = Q (K.map (mapRingHom e)) (mapRingHom e h) := by
  apply Matrix.ext
  intro i j
  by_cases eq : i = j <;> simp [realQ,Q,eq]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Sufficiency, first over the reals. This holds for every reduced
projector from a valid row selection. -/
theorem sufficient24 (e : F →+* ℝ) (sel : Selected (pencil A B) D)
    (red : Reduction D g K h) (cond : Conditions (realQ e K h) (e ∘ c) ranking) :
    Certificate (fun i => e ∘ A i) (fun i => e ∘ B i) (e ∘ c) ranking := by
  haveI : Nonempty (Fin s) := by
    by_contra ne
    letI : IsEmpty (Fin s) := not_nonempty_iff.mp ne
    obtain ⟨v,mem,_⟩ := cond.1 (1/2) (by norm_num) (by norm_num)
    simpa using mem.2.2
  have p := red.extend sel (mapRingHom e) (Polynomial.map_ne_zero red.nonzero)
  rw [map_pencil] at p
  have nz (t : ℝ) : (mapRingHom e h).eval t ≠ 0 := by
    change (h.map e).eval t ≠ 0
    rw [eval_map]
    exact (red.acts sel.same).den_ne (eval₂RingHom e t) red.primitive
  rw [map_Q] at cond
  have family := local_family p nz cond
  have mem : point ranking ∈ Set.Icc (0:ℝ) 1 := by cases ranking <;> norm_num [point]
  obtain ⟨z,eq,pos,obj⟩ := family.glue mem
  exact inverse eq pos obj

theorem criterion_real {A B : Fin s → Fin n → ℝ} {D : Matrix (Fin r) (Fin s) ℝ[X]}
    {g h : ℝ[X]} {K : Matrix (Fin s) (Fin s) ℝ[X]}
    (sel : Selected (pencil A B) D) (red : Reduction D g K h)
    (c : Fin s → ℝ) (ranking : Bool) :
    Certificate A B c ranking ↔ Conditions (Q K h) c ranking := by
  have id : realQ (RingHom.id ℝ) K h = Q K h := by
    apply Matrix.ext
    intro i j
    simp [realQ]
  rw [← id]
  exact ⟨fun cert => cert.conditions (RingHom.id ℝ) (fun _ _ h => h) (red.acts sel.same),
    fun cond => sufficient24 (c := c) (RingHom.id ℝ) sel red cond⟩

theorem criterion_rat {A B : Fin s → Fin n → ℚ} {D : Matrix (Fin r) (Fin s) ℚ[X]}
    {g h : ℚ[X]} {K : Matrix (Fin s) (Fin s) ℚ[X]}
    (sel : Selected (pencil A B) D) (red : Reduction D g K h)
    (c : Fin s → ℚ) (ranking : Bool) :
    Certificate A B c ranking ↔ Conditions (realQ (Rat.castHom ℝ) K h) (fun i => (c i:ℝ)) ranking := by
  constructor
  · intro cert
    exact cert.conditions (Rat.castHom ℝ) (fun _ _ h => Rat.cast_lt.mpr h) (red.acts sel.same)
  · intro cond
    obtain ⟨d,Y,ker,supp,obj⟩ := sufficient24 (c := c) (Rat.castHom ℝ) sel red cond
    exact ⟨d, rat_poly (A := A) (B := B) (c := c) ranking ker supp obj⟩

/-- Theorem 24 for rational inputs, including selection and reduction.
The same projector works for all right sides and both tests. -/
theorem theorem24_rat (A B : Fin s → Fin n → ℚ) (lt : genericRank (pencil A B) < s) :
    ∃ D : Matrix (Fin (genericRank (pencil A B))) (Fin s) ℚ[X], ∃ g K h,
      Selected (pencil A B) D ∧ Reduction D g K h ∧
      (∀ t, Fiber (pencil A B) (genericRank (pencil A B)) K h (Rat.castHom ℝ) t) ∧
      ∀ c ranking, Certificate A B c ranking ↔
        Conditions (realQ (Rat.castHom ℝ) K h) (fun i => (c i:ℝ)) ranking := by
  obtain ⟨D,g,K,h,sel,red,_,fib⟩ := lemma22_generic _ lt (Rat.castHom ℝ)
  exact ⟨D,g,K,h,sel,red,fib,criterion_rat sel red⟩

/-- Theorem 24 for real inputs. -/
theorem theorem24_real (A B : Fin s → Fin n → ℝ) (lt : genericRank (pencil A B) < s) :
    ∃ D : Matrix (Fin (genericRank (pencil A B))) (Fin s) ℝ[X], ∃ g K h,
      Selected (pencil A B) D ∧ Reduction D g K h ∧
      (∀ t, Fiber (pencil A B) (genericRank (pencil A B)) K h (RingHom.id ℝ) t) ∧
      ∀ c ranking, Certificate A B c ranking ↔ Conditions (Q K h) c ranking := by
  obtain ⟨D,g,K,h,sel,red,_,fib⟩ := lemma22_generic _ lt (RingHom.id ℝ)
  exact ⟨D,g,K,h,sel,red,fib,criterion_real sel red⟩

end
end SLC.Saturated
