import SLC.SpectrumDepth
import SLC.SpectrumTime
import SLC.SpectrumRows
import SLC.SpectrumEndsMinimum

/-!
# Every pair of positive finite or infinite integer bounds (Theorem 37)

The optional numbers are finite when present. For each pair one set of
integer matrices witnesses both the whole depth profile and the whole
set of legal path lengths, with no premise about initial states.
-/
namespace SLC.Spectrum

open Ranking SpectrumEnds

def Positive (d : Option ℕ) : Prop := ∀ n, d = some n → 1 ≤ n

structure Joint {n r : ℕ} (P : Rows n r) (d t : Option ℕ) : Prop where
  live : HasEdge P.Step
  unique : Deterministic P.Step
  ranks : ∀ k, (∃ f : Fin (k+1) → Affine n, Multiphase P.Step (fun i => (f i).eval)) ↔
    ∃ m, d = some m ∧ m ≤ k+1
  paths : ∀ l, (∃ x, PathFrom P.Step x l) ↔ ∀ m, t = some m → l ≤ m

theorem slack (M : ℕ) (t : Option ℕ) (ht : Positive t) :
    Joint (rows M t) (some (M+2)) t := by
  constructor <;> rw [rows_eq]
  · exact nonempty M t ht
  · exact fun _ _ _ => deterministic
  · intro k
    rw [depth M t ht]
    simp
  · exact runtime M t ht

theorem decrement (t : Option ℕ) (ht : Positive t) :
    Joint (downRows t) (some 1) t := by
  have root : SpectrumEnds.upper t 1 := by
    cases t with
    | none => exact trivial
    | some n =>
      change (1 : ℤ) ≤ n
      exact_mod_cast ht n rfl
  constructor <;> rw [downRows_eq]
  · exact down_edge root
  · exact down_det _
  · intro k
    rw [(down_depth _).exactDepth.2]
    simp
  · intro l
    cases t with
    | none => exact ⟨fun _ m eq => by contradiction,fun _ => down_unbounded _⟩
    | some n => simpa using down_runtime n l

private theorem absent {n : ℕ} {R : Vec n → Vec n → Prop} (h : ¬ HasDepth R) (k : ℕ) :
    (∃ f : Fin (k+1) → Affine n, Multiphase R (fun i => (f i).eval)) ↔
      ∃ m : ℕ, none = some m ∧ m ≤ k+1 :=
  ⟨fun a => (h ⟨k,a⟩).elim,by rintro ⟨_,e,_⟩; contradiction⟩

theorem box (n : ℕ) (hn : 1 ≤ n) : Joint (boxRows n) none (some n) := by
  obtain ⟨e,d,h,r,_⟩ := box_realizes hn
  exact ⟨e,d,absent h,fun l => by simpa using r l⟩

theorem identity : Joint identityRows none none := by
  obtain ⟨e,d,h,r,_⟩ := identity_realizes
  exact ⟨e,d,absent h,fun l => ⟨fun _ m eq => by contradiction,fun _ => r l⟩⟩

end SLC.Spectrum

namespace SLC

theorem theorem37_integer (d t : Option ℕ) (hd : Spectrum.Positive d) (ht : Spectrum.Positive t) :
    ∃ n ≤ 4, ∃ r ≤ 14, ∃ P : Rows n r, Spectrum.Joint P d t := by
  cases d with
  | none =>
    cases t with
    | none => exact ⟨1,by decide,2,by decide,_,Spectrum.identity⟩
    | some n => exact ⟨2,by decide,8,by decide,_,Spectrum.box n (ht n rfl)⟩
  | some d =>
    match d with
    | 0 => exact (Nat.not_succ_le_zero 0 (hd 0 rfl)).elim
    | 1 => exact ⟨1,by decide,4,by decide,_,Spectrum.decrement t ht⟩
    | m+2 => exact ⟨4,le_rfl,14,le_rfl,_,Spectrum.slack m t ht⟩

end SLC
