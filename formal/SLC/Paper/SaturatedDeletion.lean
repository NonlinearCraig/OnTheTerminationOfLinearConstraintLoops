import SLC.Paper.SaturatedSeparator

/-! # Theorem 27. A deletion preserves every possible degree -/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {s n d : ℕ} {F : Type} [Field F] [LinearOrder F]
  {A B : Fin (s+1) → Fin n → F} {c : Fin (s+1) → F} {ranking : Bool}

theorem restrict {Y : Fin (s+1) → F[X]} (ker : Dual.PolyKernel A B d Y)
    {i : Fin (s+1)} (nil : Y i = 0) :
    Dual.PolyKernel (A ∘ i.succAbove) (B ∘ i.succAbove) d (Y ∘ i.succAbove) := by
  refine ⟨fun j => ker.1 _, fun j => ker.2.1 _, fun j => ?_⟩
  have eq := ker.2.2 j
  rw [Fin.sum_univ_succAbove _ i, nil, mul_zero, zero_add] at eq
  exact eq

def pad (i : Fin (s+1)) (Y : Fin s → F[X]) : Fin (s+1) → F[X] :=
  Fin.insertNth (α := fun _ => F[X]) i 0 Y

theorem extend_zero (i : Fin (s+1)) {Y : Fin s → F[X]}
    (ker : Dual.PolyKernel (A ∘ i.succAbove) (B ∘ i.succAbove) d Y) :
    Dual.PolyKernel A B d (pad i Y) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [i.forall_iff_succAbove]
    simpa [pad] using ker.1
  · rw [i.forall_iff_succAbove]
    simpa [pad] using ker.2.1
  · rw [Fin.sum_univ_succAbove _ i]
    simpa [pad] using ker.2.2 j

theorem delete_iff (i : Fin (s+1))
    (nil : ∀ (d : ℕ) (Y : Fin (s+1) → F[X]), Dual.PolyKernel A B d Y → Y i = 0) :
    Sparse A B c ranking ↔
      Sparse (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove) ranking := by
  constructor
  · rintro ⟨d,Y,ker,obj⟩
    refine ⟨d,Y ∘ i.succAbove,restrict ker (nil d Y ker),?_⟩
    rw [Fin.sum_univ_succAbove _ i] at obj
    simpa [nil d Y ker, Dual.atOne] using obj
  · rintro ⟨d,Y,ker,obj⟩
    refine ⟨d,pad i Y,extend_zero i ker,?_⟩
    rw [Fin.sum_univ_succAbove _ i]
    simpa [pad, Dual.atOne] using obj

variable [IsStrictOrderedRing F] {e : F →+* ℝ}

/-- A valid projector for the current matrix. Deletion always requests
a fresh projector for the smaller matrix. -/
structure Projector (e : F →+* ℝ) {s : ℕ} (A B : Fin s → Fin n → F) where
  D : Matrix (Fin (genericRank (pencil A B))) (Fin s) F[X]
  g : F[X]
  K : Matrix (Fin s) (Fin s) F[X]
  h : F[X]
  select : Selected (pencil A B) D
  reduced : Reduction D g K h
  fiber : ∀ t, Fiber (pencil A B) (genericRank (pencil A B)) K h e t

namespace Projector

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem acts {A B : Fin s → Fin n → F} (P : Projector e A B) : Acts (pencil A B) P.K P.h :=
  P.reduced.acts P.select.same

theorem exists_of_lt (e : F →+* ℝ) {A B : Fin s → Fin n → F}
    (lt : genericRank (pencil A B) < s) : Nonempty (Projector e A B) := by
  obtain ⟨D,g,K,h,sel,red,_,fib⟩ := lemma22_generic _ lt e
  exact ⟨⟨D,g,K,h,sel,red,fib⟩⟩

def R {A B : Fin s → Fin n → F} (P : Projector e A B) := realQ e P.K P.h

def CanDelete (P : Projector e A B) (i : Fin (s+1)) : Prop :=
  ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ w, Separator (P.K.map (eval₂RingHom e t)) w ∧ 0 < w i

omit [IsStrictOrderedRing F] [LinearOrder F] in
theorem canDelete_iff (P : Projector e A B) :
    (∃ i, P.CanDelete i) ↔ ¬ Interior P.R := by
  rw [R, fails_interior P.fiber]
  constructor
  · rintro ⟨_,t,ht,w,z,_⟩
    exact ⟨t,ht,w,z⟩
  · rintro ⟨t,ht,w,z⟩
    obtain ⟨i,gt⟩ := z.positive
    exact ⟨i,t,ht,w,z,gt⟩

theorem remove (P : Projector e A B) (he : StrictMono e) {i : Fin (s+1)}
    (step : P.CanDelete i) :
    Sparse A B c ranking ↔
      Sparse (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove) ranking := by
  obtain ⟨t,ht,w,z,pos⟩ := step
  exact delete_iff i fun _ _ ker => z.vanish he (P.fiber t) P.acts ht pos ker

end Projector
end
end SLC.Saturated
