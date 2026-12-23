import SLC.Sharp

/-! The two one-dimensional examples with unbounded runtime. -/

namespace SLC.SpectrumFields

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def scalar (k : K) : K →ₗ[K] K := k • LinearMap.id

def decA : Fin 3 → (K →ₗ[K] K) := ![scalar 1,scalar 1,scalar (-1)]
def decB : Fin 3 → (K →ₗ[K] K) := ![scalar 0,scalar (-1),scalar 1]
def decC : Fin 3 → K := ![1,1,-1]

def dec : K → K → Prop := Chain.Edge decA decB decC

theorem dec_iff (x y : K) : dec x y ↔ 1 ≤ x ∧ y = x-1 := by
  simp [dec,decA,decB,decC,Chain.Edge,Fin.forall_fin_succ,scalar]
  intro _
  constructor
  · rintro ⟨a,b⟩
    linarith only [a,b]
  · rintro rfl
    constructor <;> linarith

theorem dec_runtime (n : ℕ) : ∃ x, PathFrom (dec (K := K)) x n := by
  refine ⟨_,fun i => (n:K)-i,rfl,fun j hj => (dec_iff _ _).mpr ?_⟩
  have h : (j:K)+1 ≤ n := by exact_mod_cast hj
  push_cast
  exact ⟨by linarith,by ring⟩

theorem dec_depth (k : ℕ) :
    (∃ a b, Chain.Rank (K := K) (dec (K := K)) k a b) ↔ 1 ≤ k := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨_,hi,_⟩ := h _ _ ((dec_iff 1 _).mpr ⟨le_rfl,rfl⟩)
    omega
  · intro hk
    refine ⟨fun _ => LinearMap.id,fun _ => 0,fun x y step => ?_⟩
    obtain ⟨hx,rfl⟩ := (dec_iff _ _).mp step
    refine ⟨0,hk,?_,fun _ hj => (Nat.not_lt_zero _ hj).elim,fun _ _ => ?_⟩
    · simpa using (zero_le_one.trans hx)
    · simp

def idA : Bool → (K →ₗ[K] K) := fun b => scalar (if b then 1 else -1)
def idB : Bool → (K →ₗ[K] K) := fun b => scalar (if b then -1 else 1)

def stay : K → K → Prop := Chain.Edge idA idB (fun _ => 0)

theorem stay_iff (x y : K) : stay x y ↔ y = x := by
  simp [stay,idA,idB,Chain.Edge,scalar]
  constructor
  · rintro ⟨a,b⟩
    linarith only [a,b]
  · rintro rfl
    constructor <;> linarith

theorem stay_runtime (n : ℕ) : ∃ x, PathFrom (stay (K := K)) x n :=
  ⟨0,fun _ => 0,rfl,fun _ _ => (stay_iff _ _).mpr rfl⟩

theorem stay_depth (k : ℕ) : ¬ ∃ a b, Chain.Rank (K := K) (stay (K := K)) k a b := by
  rintro ⟨_,_,h⟩
  obtain ⟨i,_,_,_,drop⟩ := h _ _ ((stay_iff 0 0).mpr rfl)
  have no := drop i le_rfl
  rw [sub_self] at no
  exact zero_lt_one.not_ge no

end SLC.SpectrumFields
