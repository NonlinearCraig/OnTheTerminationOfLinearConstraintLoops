import SLC.Routes.CertCheck
import SLC.Concise.LabelsSizes

/-! # Polynomial magnitude widths for verification, including rejected words -/

namespace SLC.FixedCert
open Labels Finset

variable {d r b : ℕ}

def workBits (d b : ℕ) := width d b + b + d + 2

theorem den_small (w : Word d b) : Labels.Small (width d b + 1) (den w : ℤ) := by
  rw [Labels.small_iff,Int.natAbs_natCast]
  exact (w 0).isLt.le

theorem num_small (w : Word d b) : FitsVec (width d b) (num w) := by
  intro j
  have h := (w j.succ).isLt.trans_eq (pow_succ (2 : ℕ) (width d b))
  have eq : (2:ℤ)^width d b = ((2 ^ width d b : ℕ) : ℤ) := by simp
  unfold Labels.Small num
  rw [eq,abs_le]
  omega

theorem rhs_small (w : Word d b) (c m : ℤ)
    (hc : c.natAbs ≤ 2^b) (hm : m.natAbs ≤ 1) :
    Labels.Small (workBits d b) (den w * c + m) := by
  have prod : Labels.Small (width d b+1+b) (den w * c) := by
    unfold Labels.Small
    rw [abs_mul,pow_add]
    exact mul_le_mul (den_small w) (Labels.small_iff.mpr hc) (abs_nonneg _) (by positivity)
  have one : Labels.Small 0 m := Labels.small_iff.mpr (by simpa using hm)
  exact (prod.add (one.widen (Nat.zero_le _))).widen (by unfold workBits; omega)

private theorem partial_dot (w : Word d b) (a : Vec d) (ha : ∀ j, (a j).natAbs ≤ 2^b)
    (s : Finset (Fin d)) :
    Labels.Small (width d b+b+d) (∑ j ∈ s, a j * num w j) := by
  let p : Vec d := fun j => if j ∈ s then a j else 0
  have hp : FitsVec b p := by
    intro j
    rw [Labels.small_iff]
    unfold p
    split
    · exact ha j
    · simp
  simpa only [p,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using
    sum_bound p (num w) hp (num_small w)

/-- The estimates allow arbitrary partial sums on both sides of a dot
product, including singleton products and the two complete sums. -/
theorem verifier_bounds (P : Rows d r) (strict : Fin r → Bool)
    (size : IntegerHull.Box.Height P (2^b)) (w : Word d b) (i : Fin r) :
    Labels.Small (workBits d b) (den w * P.rhs i + margin strict i) ∧
      ∀ s t : Finset (Fin d), Labels.Small (workBits d b)
        ((∑ j ∈ s, P.A i j * num w j) + ∑ j ∈ t, P.B i j * num w j) := by
  obtain ⟨c,a,g⟩ := size i
  refine ⟨rhs_small w _ _ c ?_,fun s t => ?_⟩
  · unfold margin
    split <;> decide
  · exact ((partial_dot w (P.A i) a s).add (partial_dot w (P.B i) g t)).widen
      (by unfold workBits; omega)

end SLC.FixedCert
