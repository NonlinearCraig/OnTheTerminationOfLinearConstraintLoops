import SLC.Paper.PeriodicSAT
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A finite family of rotating bit blocks

Cell zero is the front of its block. The extra coordinate indexed by
none is the clock. The linear part permutes every coordinate, fixing
the clock, and the offset increments just that last coordinate.
-/

namespace SLC.Periodic
open AffineThreshold

structure Schedule (B : Type) where
  period : B → ℕ
  positive : ∀ b, 0 < period b
  flag : B → ℕ → Bool
  periodic : ∀ b t, flag b (t % period b) = flag b t

namespace Schedule
variable {B : Type} (S : Schedule B)

abbrev Cell := Σ b : B, Fin (S.period b)
abbrev Vars := Option S.Cell
abbrev Row := Fin 3 ⊕ S.Cell × Bool × Bool

def front (b : B) : S.Cell := ⟨b,⟨0,S.positive b⟩⟩

def shift (b : B) : Equiv.Perm (Fin (S.period b)) :=
  letI : NeZero (S.period b) := ⟨(S.positive b).ne'⟩
  Equiv.addRight 1

def rotate : Equiv.Perm S.Cell := Equiv.sigmaCongrRight S.shift

def perm : Equiv.Perm S.Vars := S.rotate.optionCongr

theorem rotate_index (b : B) (i : Fin (S.period b)) :
    (S.shift b i).val = (i.val + 1) % S.period b := by
  letI : NeZero (S.period b) := ⟨(S.positive b).ne'⟩
  change (i + 1).val = _
  rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod]

theorem read_next (b : B) (i : Fin (S.period b)) (j : ℕ) :
    S.flag b ((S.shift b i).val + j) = S.flag b (i.val + (j+1)) := by
  rw [S.rotate_index,← S.periodic _ (_ + j),Nat.mod_add_mod,
    show i.val+1+j = i.val+(j+1) by omega,S.periodic]

variable (K : Type) [Field K]

def bit (b : B) (j : ℕ) : K := if S.flag b j then 1 else 0

def initial (i : S.Cell) : K := S.bit K i.1 i.2.val

def orbit (j : ℕ) : S.Vars → K
  | none => (j : K)
  | some ⟨b,i⟩ => S.bit K b (i.val + j)

def dummy (j : ℕ) : S.Vars → K
  | none => (j : K)+1
  | some _ => 1

def pick (i : S.Vars) : (S.Vars → K) →ₗ[K] K := (columns K _).read i

variable [Fintype B]

def fronts : (S.Vars → K) →ₗ[K] K where
  toFun z := ∑ b, z (some (S.front b))
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a z := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

def loop (k : ℕ) : Loop K (S.Vars → K) S.Row where
  G
    | .inl n => ![S.pick K none,-S.pick K none,S.fronts K] n
    | .inr (i,false,false) => S.pick K (some i)
    | .inr (i,false,true) => -S.pick K (some i)
    | .inr (i,true,false) => S.pick K none + S.pick K (some i)
    | .inr (i,true,true) => S.pick K none - S.pick K (some i)
  b
    | .inl n => ![0,-(k : K),1] n
    | .inr (_,false,false) => 0
    | .inr (_,false,true) => -1
    | .inr (i,true,false) => S.initial K i
    | .inr (i,true,true) => -S.initial K i
  F :=
    { toFun := fun z i => z (S.perm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  u
    | none => 1
    | some _ => 0

theorem permutation (k : ℕ) (z : S.Vars → K) (i : S.Vars) :
    (S.loop K k).F z i = z (S.perm i) := rfl

theorem jordan (k : ℕ) (z : S.Vars → K) (h : K) :
    let R := (S.loop K k).lift.diff.F (z,h)
    (∀ i, R.1 (some i) = z (some (S.rotate i))) ∧ R.1 none = z none + h ∧ R.2 = h := by
  change (∀ i, ((z,h) + ((S.loop K k).homogeneous (z,h),h) - (z,h)).1 (some i) = _) ∧
    ((z,h) + ((S.loop K k).homogeneous (z,h),h) - (z,h)).1 none = _ ∧
    ((z,h) + ((S.loop K k).homogeneous (z,h),h) - (z,h)).2 = _
  rw [add_sub_cancel_left]
  refine ⟨fun i => ?_,?_,rfl⟩
  · change z (some (S.rotate i)) + h * 0 = _
    rw [mul_zero,add_zero]
  · change z none + h * 1 = _
    rw [mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]

structure Domain (k : ℕ) (z : S.Vars → K) : Prop where
  lo : 0 ≤ z none
  hi : z none ≤ (k : K)
  marked : 1 ≤ ∑ b, z (some (S.front b))
  box : ∀ i, 0 ≤ z (some i) ∧ z (some i) ≤ 1
  pin : ∀ i, S.initial K i ≤ z none + z (some i) ∧ -S.initial K i ≤ z none - z (some i)

theorem edge (k : ℕ) (z w : S.Vars → K) :
    (S.loop K k).Edge z w ↔ S.Domain K k z ∧ w none = z none + 1 ∧
      ∀ i, w (some i) = z (some (S.rotate i)) := by
  rw [Loop.edge_iff]
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨⟨g (.inl 0),neg_le_neg_iff.mp (g (.inl 1)),g (.inl 2),
      fun i => ⟨g (.inr (i,false,false)),neg_le_neg_iff.mp (g (.inr (i,false,true)))⟩,
      fun i => ⟨g (.inr (i,true,false)),g (.inr (i,true,true))⟩⟩,rfl,fun i => ?_⟩
    exact add_zero _
  · rintro ⟨g,t,f⟩
    constructor
    · rintro (q|⟨i,_|_,_|_⟩)
      · fin_cases q
        · exact g.lo
        · exact neg_le_neg g.hi
        · exact g.marked
      · exact (g.box i).1
      · exact neg_le_neg (g.box i).2
      · exact (g.pin i).1
      · exact (g.pin i).2
    · funext i
      cases i with
      | none => exact t
      | some i => exact (f i).trans (add_zero _).symm

omit [Fintype B] in
theorem bit_box (b : B) (j : ℕ) : 0 ≤ S.bit K b j ∧ S.bit K b j ≤ 1 := by
  unfold bit
  split <;> simp

theorem fronts_iff (j : ℕ) :
    1 ≤ ∑ b, S.orbit K j (some (S.front b)) ↔ ∃ b, S.flag b j = true := by
  have val (b) : S.orbit K j (some (S.front b)) = S.bit K b j := by simp [orbit,front]
  simp only [val]
  constructor
  · intro sum
    by_contra! no
    simp [bit,no] at sum
    exact one_pos.not_ge sum
  · rintro ⟨b,hb⟩
    have eq : S.bit K b j = 1 := by simp [bit,hb]
    exact eq.symm.le.trans (Finset.single_le_sum
      (fun b _ => (S.bit_box K b j).1) (Finset.mem_univ b))

end Schedule
end SLC.Periodic
