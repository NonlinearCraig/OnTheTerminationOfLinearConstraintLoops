import SLC.SpectrumEndsRows
import SLC.OneVariable
import SLC.SharpInteger

/-!
# The minimum dimension in Corollary 38

A tuple with k+1 entries has positive depth. The lower bound for
integer relations does not assume determinism or convexity. The upper
bound is given by seven fixed-form integer rows in two coordinates.
-/

namespace SLC.SpectrumEnds

open SLC.Ranking

def ExactDepth {n : ℕ} (R : Vec n → Vec n → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ k, (∃ f : Fin (k+1) → Affine n,
    Multiphase R (fun i => (f i).eval)) ↔ d ≤ k+1

theorem DepthOne.exactDepth {n : ℕ} {R : Vec n → Vec n → Prop} (h : DepthOne R) :
    ExactDepth R 1 := by
  obtain ⟨f,rank⟩ := h
  refine ⟨le_rfl,fun k => ⟨fun _ => by omega,fun _ => ⟨fun _ => f,?_⟩⟩⟩
  intro x y e
  obtain ⟨i,hx,_,drop⟩ := rank x y e
  exact ⟨0,hx,fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim,fun _ _ => drop i le_rfl⟩

private theorem dim_zero {R : Vec 0 → Vec 0 → Prop} (h : HasDepth R) : DepthOne R := by
  obtain ⟨k,f,h⟩ := h
  refine ⟨f 0,fun x y e => ?_⟩
  have eq : x = y := funext fun i => Fin.elim0 i
  have drop := first_drops h e
  rw [eq,sub_self] at drop
  exact (not_le_of_gt zero_lt_one drop).elim

theorem integer_lower {d n : ℕ} {R : Vec n → Vec n → Prop} (hd : 2 ≤ d)
    (h : ExactDepth R d) : 2 ≤ n := by
  have finite : HasDepth R := ⟨d,(h.2 d).mpr (by omega)⟩
  have impossible : ¬ DepthOne R := by
    rintro ⟨f,r⟩
    have := (h.2 0).mp ⟨fun _ => f,r⟩
    omega
  match n with
  | 0 => exact (impossible (dim_zero finite)).elim
  | 1 => exact (impossible (OneVariable.integer finite)).elim
  | _+2 => omega

private def source (i : Fin 2) : Vec 2 × Vec 2 →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.1 i) (fun _ _ => rfl)

private def target (i : Fin 2) : Vec 2 × Vec 2 →+ ℤ :=
  AddMonoidHom.mk' (fun x => x.2 i) (fun _ _ => rfl)

def sharpRows (M : ℕ) : Rows 2 7 where
  lhs := ![source 0,M • source 1-source 0,source 1,
    source 0+source 0-source 1-target 0,target 0-source 0-source 0+source 1,
    source 1+source 1-target 1,target 1-source 1-source 1]
  rhs := ![0,0,1,0,0,0,0]

theorem sharp_eq (M : ℕ) : (sharpRows M).Step = Sharp.ZStep M := by
  funext x y
  apply propext
  simp [Rows.Step,sharpRows,Sharp.ZStep,Sharp.Step,Sharp.guard,Sharp.advance,
    Fin.forall_fin_succ,source,target]
  omega

theorem sharp_realizes (M : ℕ) :
    HasEdge (sharpRows M).Step ∧ Deterministic (sharpRows M).Step ∧
    ExactDepth (sharpRows M).Step (M+1) ∧ Runtime (sharpRows M).Step (2*M+1) := by
  rw [sharp_eq]
  refine ⟨?_,?_,⟨Nat.succ_pos _,(Sharp.integers M).1⟩,Sharp.integer_time M⟩
  · exact ⟨![0,1],![-1,2],by simp [Sharp.ZStep,Sharp.Step,Sharp.guard,Sharp.advance]⟩
  · intro x y z a b
    have eq : (y 0,y 1) = (z 0,z 1) := a.2.trans b.2.symm
    funext j
    fin_cases j
    · exact (Prod.mk.inj eq).1
    · exact (Prod.mk.inj eq).2

/-- Both directions of the minimum dimension statement, with the same
ranking convention on the one- and two-coordinate sides. -/
theorem integer_minimum {d : ℕ} (hd : 2 ≤ d) :
    (∀ n (R : Vec n → Vec n → Prop), ExactDepth R d → 2 ≤ n) ∧
    ∃ rows : Rows 2 7, HasEdge rows.Step ∧ Deterministic rows.Step ∧
      ExactDepth rows.Step d ∧ Runtime rows.Step (2*d-1) := by
  refine ⟨fun _ _ => integer_lower hd,sharpRows (d-1),?_⟩
  have h := sharp_realizes (d-1)
  rwa [show d-1+1 = d by omega,show 2*(d-1)+1 = 2*d-1 by omega] at h

theorem field_minimum (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (hd : 2 ≤ d) :
    (∀ (R : K → K → Prop),
      ¬ (∀ j, (∃ a b, Chain.Rank (K := K) R j a b) ↔ d ≤ j)) ∧
    (∀ j, Sharp.HasRank (2 : K) ((d-1 : ℕ) : K) j ↔ d ≤ j) := by
  constructor
  · intro R h
    have has : Chain.HasRanking K R := ⟨d,by omega,(h d).mpr le_rfl⟩
    have := (h 1).mp (OneVariable.field has)
    omega
  · intro j
    rw [Sharp.rank_threshold (by norm_num) (Nat.cast_nonneg _)]
    rw [show (2:K) - 1 = 1 by norm_num,one_mul,Nat.cast_lt]
    omega

end SLC.SpectrumEnds
