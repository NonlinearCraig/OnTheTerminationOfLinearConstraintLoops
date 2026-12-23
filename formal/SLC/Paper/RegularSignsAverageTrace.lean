import SLC.Paper.RegularSignsAverageStep

/-! # Overlap and polynomial cancellation for averaged windows -/

open Polynomial

namespace SLC.RegularSigns.Shift.Average
open Finset
noncomputable section

variable {β η : ℝ} {u : Seq} {A : ℕ → Obs} {b : ℕ}

def trace (A : ℕ → Obs) : Module.End ℝ Seq := LinearMap.pi A

theorem trace_apply (A : ℕ → Obs) (u : Seq) (m) : trace A u m = A m u := rfl

theorem OK.lag_ok (ok : OK β u) (hb : 0 < β) (i : ℕ) : OK β (lag i u) := by
  obtain ⟨M,hM⟩ := ok.upper hb i
  refine ⟨fun n => ok.1 _,M,fun n => ?_⟩
  have h : part β u i n ≤ M := hM (Set.mem_range_self n)
  simpa only [part,lag_apply,Nat.add_comm i] using h

theorem OK.overlap (ok : OK β u) (hb : 0 < β) (η : ℝ) (i : ℕ) :
    avg η β (lag i u) = η • lag (i+1) u + β • avg η β (lag (i+1) u) := by
  funext j
  have eq : total β (lag i u) (j+1+1) = total β (lag (i+1) u) (j+1) := by
    simp only [total,part,lag_apply,show ∀ k, j+1+1+k+i = j+1+k+(i+1) by intro k; omega]
  simp only [avg,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [(ok.lag_ok hb i).split hb (j+1),eq,lag_apply,lag_apply,
    show j+1+i = j+(i+1) by omega]
  ring

def Tracks (η β : ℝ) (b : ℕ) (A : ℕ → Obs) (u : Seq) :=
  ∀ i ≤ b, ∀ m, A (m+1) (lag i u) = A m (avg η β (lag i u))

theorem Tracks.next (h : Tracks η β b A u) (ok : OK β u) (hb : 0 < β) (i : ℕ) (hi : i < b) :
    act X (trace A (lag i u)) = act (C η + C β * X) (trace A (lag (i+1) u)) := by
  rw [act_add,act_const,act_mul,act_const,show act X = forward by rw [act,aeval_X]]
  funext m
  change A (m+1) (lag i u) = η * A m (lag (i+1) u) + β * A (m+1) (lag (i+1) u)
  rw [h i hi.le,h (i+1) hi,ok.overlap hb,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem Tracks.power (h : Tracks η β b A u) (ok : OK β u) (hb : 0 < β)
    (i : ℕ) (hi : i ≤ b) :
    act (X^i) (trace A u) = act ((C η + C β * X)^i) (trace A (lag i u)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',act_mul,ih (by omega),commute,h.next ok hb i hi,← act_mul,pow_succ]

theorem Tracks.warp_eq (h : Tracks η β b A u) (ok : OK β u) (hb : 0 < β)
    (p : ℝ[X]) (deg : p.natDegree ≤ b) :
    act (warp η β b p) (trace A u) = act ((C η + C β * X)^b) (trace A (act p u)) := by
  let D := C η + C β * X
  conv => rhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg)]
  rw [warp,act_sum,act_sum,map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  change act (_ * D^(b-i)) _ = act (D^b) _
  rw [act_mul,commute,act_mul,act_const,h.power ok hb i le,act_mul,act_const,map_smul,map_smul,
    map_smul]
  have eq : act (X^i) u = lag i u := funext fun n => act_shift u i n
  rw [eq,← act_mul,← pow_add,Nat.sub_add_cancel le]

variable {I J : Type} [Fintype J]

theorem kernel {Q : I → J → ℝ[X]} {v : J → Seq}
    (h : ∀ j, Tracks η β b A (v j)) (ok : ∀ j, OK β (v j)) (hb : 0 < β)
    (deg : ∀ i j, (Q i j).natDegree ≤ b) (eq : Kernel Q v) :
    Kernel (fun i j => warp η β b (Q i j)) (fun j => trace A (v j)) := by
  intro i
  simp only [rows,fun j => (h j).warp_eq (ok j) hb _ (deg i j),← map_sum]
  rw [show ∑ j, act (Q i j) (v j) = 0 from eq i,map_zero,map_zero]

end
end SLC.RegularSigns.Shift.Average
