import SLC.SpectrumUpdate
import SLC.SpectrumEnds

/-!
# The integer half of Theorem 37, including all data bounds

At infinity the corresponding parameter is omitted. In the data length
estimate this contributes log2 0 = 0. All witnesses are nonempty and
have a single integer affine update on their domain.
-/
namespace SLC
open Spectrum SpectrumEnds

theorem theorem37_integer_data (d t : Option ℕ) (hd : Positive d) (ht : Positive t) :
    ∃ n ≤ 4, ∃ r ≤ 14, ∃ P : Rows n r, Realization P d t := by
  cases d with
  | none =>
    cases t with
    | none =>
      refine ⟨1,by decide,2,by decide,identityRows,Spectrum.identity,identity_update,identity_hull,?_⟩
      exact payload_le (by decide) (by decide) identity_entry_bound (by simp)
    | some n =>
      refine ⟨2,by decide,8,by decide,boxRows n,Spectrum.box n (ht n rfl),
        box_update n,box_hull n,?_⟩
      exact payload_le (by decide) (by decide) (box_entry_bound n) (by simp)
  | some d =>
    match d with
    | 0 => exact (Nat.not_succ_le_zero 0 (hd 0 rfl)).elim
    | 1 =>
      refine ⟨1,by decide,4,by decide,downRows t,decrement t ht,down_update t,down_hull t,?_⟩
      exact payload_le (by decide) (by decide) (down_entry_bound t) (by simp)
    | m+2 => exact ⟨4,le_rfl,14,le_rfl,_,main_realization m t ht⟩

end SLC
