import SLC.Paper.PeriodicRotate

/-!
# Full runs, dummy runs and the SAT threshold

The clock forces the initial table on every full run. The data update
reads the periodic marks in order. The dummy run instead starts at
time one and all data equal to one.
-/

namespace SLC.Periodic
open AffineThreshold

namespace Schedule
variable {B : Type} (S : Schedule B) (K : Type) [Field K]
  [LinearOrder K] [IsStrictOrderedRing K] [Fintype B]

omit [Fintype B] [LinearOrder K] [IsStrictOrderedRing K] in
theorem orbit_step (j : ℕ) (i : S.Cell) :
    S.orbit K (j+1) (some i) = S.orbit K j (some (S.rotate i)) := by
  rcases i with ⟨b,i⟩
  change S.bit K b (i.val + (j+1)) = S.bit K b ((S.shift b i).val + j)
  rw [bit,bit,S.read_next]

theorem full (k : ℕ) :
    (S.loop K k).Path (k+1) ↔ ∀ j < k+1, ∃ b, S.flag b j = true := by
  constructor
  · rintro ⟨z,walk⟩
    have step (j) (hj : j < k+1) := (S.edge K k _ _).mp (walk j hj)
    have ticks (j) (hj : j ≤ k) : z j none = z 0 none + j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [(step i (by omega)).2.1,ih (by omega),Nat.cast_succ,add_assoc]
    have start : z 0 none = 0 := by
      linarith [(step 0 (by omega)).1.lo,(step k (by omega)).1.hi,ticks k le_rfl]
    have eq (j) (hj : j ≤ k) (i : S.Cell) :
        z j (some i) = S.orbit K j (some i) := by
      induction j generalizing i with
      | zero =>
        obtain ⟨lo,hi⟩ := (step 0 (by omega)).1.pin i
        change z 0 (some i) = S.initial K i
        linarith
      | succ j ih =>
        rw [(step j (by omega)).2.2,ih (by omega),S.orbit_step]
    intro j hj
    rw [← S.fronts_iff K]
    simp only [← eq j (by omega)]
    exact (step j hj).1.marked
  · intro marks
    refine ⟨S.orbit K,fun j hj => ?_⟩
    rw [S.edge]
    refine ⟨⟨Nat.cast_nonneg _,?_,(S.fronts_iff K j).mpr (marks j hj),?_,?_⟩,
      Nat.cast_succ _,S.orbit_step K j⟩
    · change (j : K) ≤ k
      exact_mod_cast Nat.le_of_lt_succ hj
    · rintro ⟨b,i⟩
      exact S.bit_box K b (i.val+j)
    · rintro ⟨b,i⟩
      change S.bit K b i.val ≤ (j : K) + S.bit K b (i.val+j) ∧
        -S.bit K b i.val ≤ (j : K) - S.bit K b (i.val+j)
      cases j with
      | zero => simp
      | succ j =>
        have pos : (1 : K) ≤ ↑(j+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
        obtain ⟨a,b'⟩ := S.bit_box K b i.val
        obtain ⟨d,e⟩ := S.bit_box K b (i.val+(j+1))
        constructor <;> linarith

theorem gap [Nonempty B] (k : ℕ) : (S.loop K k).TimeGap k := by
  constructor
  · refine ⟨S.dummy K,fun j hj => ?_⟩
    rw [S.edge]
    have pos := Nat.cast_nonneg (α := K) j
    refine ⟨⟨?_,?_,?_,fun _ => ⟨zero_le_one,le_rfl⟩,?_⟩,?_,fun _ => rfl⟩
    · exact add_nonneg pos zero_le_one
    · change (j : K) + 1 ≤ k
      exact_mod_cast hj
    · obtain ⟨b⟩ := ‹Nonempty B›
      exact Finset.single_le_sum
        (f := fun _ : B => (1 : K)) (fun _ _ => zero_le_one) (Finset.mem_univ b)
    · rintro ⟨b,i⟩
      change S.bit K b i.val ≤ (j : K)+1+1 ∧ -S.bit K b i.val ≤ (j : K)+1-1
      obtain ⟨lo,hi⟩ := S.bit_box K b i.val
      constructor <;> linarith
    · simp [dummy]
  · rintro ⟨z,walk⟩
    have step (j) (hj : j < k+1+1) := (S.edge K k _ _).mp (walk j hj)
    have ticks (j) (hj : j ≤ k+1) : z j none = z 0 none + j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [(step i (by omega)).2.1,ih (by omega),Nat.cast_succ,add_assoc]
    have top := (step (k+1) (by omega)).1.hi
    rw [ticks _ le_rfl,Nat.cast_succ] at top
    linarith [(step 0 (by omega)).1.lo]

theorem time_iff (k : ℕ) : (S.loop K k).Time k ↔
    ∃ j < k+1, ∀ b, S.flag b j = false := by
  rw [Loop.Time,S.full]
  push Not
  simp

end Schedule

namespace Formula
variable {s c : ℕ} (F : Formula s c) (p : Moduli s)
  (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def schedule : Schedule (Block s c) where
  period := F.period p
  positive := F.period_pos p
  flag := F.flag p
  periodic := F.flag_period p

def runtime := (F.schedule p).loop K (p.total-1)
def depth := (F.runtime p K).lift

theorem thresholds (hs : 1 ≤ s) :
    ((F.runtime p K).Time (p.total-1) ↔ F.Satisfiable) ∧
    ((F.depth p K).Depth (p.total-1) ↔ F.Satisfiable) ∧
    (F.runtime p K).TimeGap (p.total-1) ∧ (F.depth p K).DepthGap (p.total-1) := by
  have hN := p.total_ge hs
  have hk : 1 ≤ p.total-1 := by omega
  have ht : (F.runtime p K).Time (p.total-1) ↔ F.Satisfiable := by
    rw [runtime,Schedule.time_iff,show p.total-1+1 = p.total by omega]
    exact F.unmarked_iff p
  letI : Nonempty (Block s c) := ⟨.inl ⟨0,hs⟩⟩
  have gap := (F.schedule p).gap K (p.total-1)
  exact ⟨ht,((F.runtime p K).lift_iff (columns K _) hk).trans ht,gap,
    (F.runtime p K).lift_gap (columns K _) gap⟩

theorem prop55 (hs : 1 ≤ s) :
    let q := firstPrimes s
    let k := q.total-1
    let T := F.runtime q K
    let D := F.depth q K
    let S := F.schedule q
    (T.Time k ↔ F.Satisfiable) ∧ (D.Depth k ↔ F.Satisfiable) ∧ T.TimeGap k ∧ D.DepthGap k ∧
    (∀ z i, T.F z i = z (S.perm i)) ∧
    (∀ z h, let R := D.diff.F (z,h)
            (∀ i, R.1 (some i) = z (some (S.rotate i))) ∧ R.1 none = z none + h ∧ R.2 = h) := by
  let q := firstPrimes s
  obtain ⟨ht,hd,gt,gd⟩ := F.thresholds q K hs
  exact ⟨ht,hd,gt,gd,(F.schedule q).permutation K _,(F.schedule q).jordan K _⟩

end Formula
end SLC.Periodic
