import SLC.Paper.DualBridge
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# The sharp two-coordinate system in Theorem 36

The source guard is checked before the update, including on the last
edge. The orbit calculation uses products only and consequently also
applies to the integer system. The displacement orbit replaces a by a−1.
-/

namespace SLC.Sharp

section Orbit

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {a b : K} {k : ℕ}

def advance (a : K) (u : K × K) := (a*u.1-u.2,a*u.2)

def guard (b h : K) (u : K × K) : Prop := h ≤ u.2 ∧ 0 ≤ u.1 ∧ u.1 ≤ b*u.2

def Step (a b : K) (u v : K × K) : Prop := guard b 1 u ∧ v = advance a u

def orbit (a : K) (u : K × K) : ℕ → K × K
  | 0 => u
  | n+1 => advance a (orbit a u n)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem orbit_eq (a : K) (u : K × K) (n : ℕ) :
    (orbit a u n).2 = a^n * u.2 ∧
    a * (orbit a u n).1 = a^n * (a*u.1 - n*u.2) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    simp only [orbit,advance,ih.1,pow_succ,Nat.cast_succ]
    constructor
    · ring
    · rw [mul_sub,ih.2]
      ring

private theorem source_bound (ha : 0 < a) {u : K × K} (hg : guard b 1 u)
    (hx : 0 ≤ (orbit a u k).1) : (k : K) ≤ a*b := by
  have eq := (orbit_eq a u k).2
  have h := mul_nonneg ha.le hx
  rw [eq] at h
  have hm := sub_nonneg.mp (nonneg_of_mul_nonneg_right h (pow_pos ha k))
  have hu := mul_le_mul_of_nonneg_left hg.2.2 ha.le
  rw [← mul_assoc] at hu
  exact le_of_mul_le_mul_right (hm.trans hu) (zero_lt_one.trans_le hg.1)

private theorem optimal (ha : 0 < a) (hk : (k : K) ≤ a*b) :
    guard b 0 (orbit a (b,1) k) := by
  obtain ⟨hy,hx⟩ := orbit_eq a (b,1) k
  simp only [mul_one] at hy hx
  refine ⟨by rw [hy]; exact (pow_pos ha k).le,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ ha
    rw [hx]
    exact mul_nonneg (pow_pos ha k).le (sub_nonneg.mpr hk)
  · apply le_of_mul_le_mul_left _ ha
    rw [hx,hy]
    linarith only [mul_nonneg (pow_pos ha k).le (Nat.cast_nonneg (α := K) k)]

theorem runtime_threshold (ha : 1 ≤ a) (k : ℕ) :
    (∃ x, PathFrom (Step a b) x (k+1)) ↔ (k : K) ≤ a*b := by
  have pos := zero_lt_one.trans_le ha
  constructor
  · rintro ⟨_,x,_,run⟩
    have at_time (j : ℕ) (hj : j ≤ k) : x j = orbit a (x 0) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [(run j (by omega)).2,orbit,← ih (by omega)]
    apply source_bound pos (run 0 (Nat.succ_pos _)).1
    rw [← at_time k le_rfl]
    exact (run k (Nat.lt_succ_self k)).1.2.1
  · intro h
    refine ⟨_,orbit a (b,1),rfl,fun j hj => ⟨⟨?_,?_⟩,rfl⟩⟩
    · rw [(orbit_eq _ _ _).1,mul_one]
      exact one_le_pow₀ ha
    · exact (optimal pos ((Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans h)).2

end Orbit

/-- Three guard rows and the two orientations of each update equation. -/
inductive Facet
  | x | cap | y | dx | negDx | dy | negDy
  deriving Fintype

section Field

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def form (u v : K) : (K × K) →ₗ[K] K where
  toFun x := u*x.1 + v*x.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring

def A (a b : K) : Facet → (K × K) →ₗ[K] K
  | .x => form 1 0
  | .cap => form (-1) b
  | .y => form 0 1
  | .dx => form a (-1)
  | .negDx => form (-a) 1
  | .dy => form 0 a
  | .negDy => form 0 (-a)

def B : Facet → (K × K) →ₗ[K] K
  | .dx => form (-1) 0
  | .negDx => form 1 0
  | .dy => form 0 (-1)
  | .negDy => form 0 1
  | _ => 0

def rhs (h : K) : Facet → K
  | .y => h
  | _ => 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem form_apply (a b : K) (u : K × K) : form a b u = a*u.1+b*u.2 := rfl

theorem edge_iff (a b h : K) (u v : K × K) :
    Chain.Edge (A a b) B (rhs h) u v ↔ guard b h u ∧ v = advance a u := by
  constructor
  · intro e
    have hx := e .x
    have hc := e .cap
    have hy := e .y
    have dx := e .dx
    have nx := e .negDx
    have dy := e .dy
    have ny := e .negDy
    simp only [A,B,rhs,form_apply,LinearMap.zero_apply] at hx hc hy dx nx dy ny
    exact ⟨⟨by linarith,by linarith,by linarith⟩,Prod.ext
      (by simp only [advance]; linarith) (by simp only [advance]; linarith)⟩
  · rintro ⟨⟨hy,hx,hc⟩,rfl⟩ i
    cases i <;> simp only [A,B,rhs,advance,form_apply,LinearMap.zero_apply] <;> linarith

theorem edge_eq (a b : K) : Chain.Edge (A a b) B (rhs 1) = Step a b :=
  funext fun u => funext fun v => propext (edge_iff a b 1 u v)

private theorem block (a b h : K) (u v : K × K) :
    (∀ i, rhs h i ≤ A a b i u + B i u + B i v) ↔
    guard b h u ∧ v = advance (a-1) u := by
  have eq : (∀ i, rhs h i ≤ A a b i u + B i u + B i v) ↔
      Chain.Edge (A a b) B (rhs h) u (u+v) := by
    simp only [Chain.Edge,map_add,add_assoc]
  rw [eq,edge_iff]
  apply and_congr_right
  intro _
  rw [eq_comm,← sub_eq_iff_eq_add',eq_comm]
  have diff : advance a u - u = advance (a-1) u := by
    apply Prod.ext <;> simp only [advance,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [diff]

variable {a b : K}

/-- There are d homogeneous sources following the initial legal source.
For a = 1 the first displacement has negative first coordinate. -/
theorem chain_threshold (ha : 1 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    Chain.Displacements (A a b) B (rhs 1) d ↔ (d : K) ≤ (a-1)*b := by
  have hz : rhs (0 : K) = fun _ => 0 := by funext i; cases i <;> rfl
  have start : guard b 1 (b,1) := ⟨le_rfl,hb,by simp⟩
  cases d with
  | zero =>
    exact ⟨fun _ => by rw [Nat.cast_zero]; exact mul_nonneg (sub_nonneg.mpr ha) hb,
      fun _ => ⟨(b,1),fun _ => advance (a-1) (b,1),
        (block _ _ _ _ _).mpr ⟨start,rfl⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ d =>
    constructor
    · rintro ⟨u,y,first,rest⟩
      obtain ⟨legal,eq⟩ := (block _ _ _ _ _).mp first
      have later (i : ℕ) (hi : i ≤ d) :
          guard b 0 (y i) ∧ y (i+1) = advance (a-1) (y i) := by
        apply (block a b 0 _ _).mp
        rw [hz]
        exact rest i (Nat.lt_succ_of_le hi)
      have res (i : ℕ) (hi : i ≤ d) : y i = orbit (a-1) u (i+1) := by
        induction i with
        | zero => exact eq
        | succ i ih => rw [(later i (by omega)).2,ih (by omega)]; rfl
      rcases ha.eq_or_lt with eq1 | gt
      · have neg := (later 0 (Nat.zero_le _)).1.2.1
        rw [eq,← eq1] at neg
        simp [advance] at neg
        linarith only [neg,legal.1]
      · apply source_bound (sub_pos.mpr gt) legal
        rw [← res d le_rfl]
        exact (later d le_rfl).1.2.1
    · intro h
      have hg : 0 < a-1 := pos_of_mul_pos_left
        ((Nat.cast_pos.mpr (Nat.succ_pos d)).trans_le h) hb
      refine ⟨(b,1),fun i => orbit (a-1) (b,1) (i+1),
        (block _ _ _ _ _).mpr ⟨start,rfl⟩,fun j hj => ?_⟩
      have he := (block a b 0 (orbit (a-1) (b,1) (j+1)) _).mpr
        ⟨optimal hg ((Nat.cast_le.mpr (Nat.succ_le_of_lt hj)).trans h),rfl⟩
      rw [hz] at he
      exact he

def HasRank (a b : K) (d : ℕ) : Prop :=
  ∃ l c, Chain.Rank (K := K) (Step a b) d l c

theorem rank_threshold (ha : 1 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    HasRank a b d ↔ (a-1)*b < (d : K) := by
  cases d with
  | zero =>
    have edge : Step a b (b,1) (advance a (b,1)) := ⟨⟨le_rfl,hb,by simp⟩,rfl⟩
    exact ⟨fun ⟨_,_,h⟩ => by obtain ⟨_,hi,_⟩ := h _ _ edge; omega,
      fun h => by rw [Nat.cast_zero] at h; exact (h.not_ge (mul_nonneg (sub_nonneg.mpr ha) hb)).elim⟩
  | succ d =>
    unfold HasRank
    rw [← edge_eq, Dual.rank_iff_no_chain _ _ _ (Nat.succ_pos d), chain_threshold ha hb,not_le]

/-- Exact meaning of a least depth D and a greatest finite path length T. -/
def Exact (a b : K) (D T : ℕ) : Prop :=
  (∀ d, HasRank a b d ↔ D ≤ d) ∧
    ∀ t, (∃ x, PathFrom (Step a b) x t) ↔ t ≤ T

theorem exact_of_bounds (ha : 1 ≤ a) (hb : 0 ≤ b) {d t : ℕ}
    (hd : (d : K) ≤ (a-1)*b) (hd' : (a-1)*b < d+1)
    (ht : (t : K) ≤ a*b) (ht' : a*b < t+1) :
    Exact a b (d+1) (t+1) := by
  constructor
  · intro j
    rw [rank_threshold ha hb]
    constructor
    · intro h
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp (hd.trans_lt h))
    · intro h
      exact hd'.trans_le (by exact_mod_cast h)
  · rintro (_|j)
    · exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨(b,1),fun _ => (b,1),rfl,by simp⟩⟩
    · rw [runtime_threshold ha, Nat.succ_le_succ_iff]
      exact ⟨fun h => Nat.le_of_lt_succ (by exact_mod_cast h.trans_lt ht'),
        fun h => (Nat.cast_le.mpr h).trans ht⟩

/-- Theorem 36 for fields with a floor function. This includes ℚ and ℝ. -/
theorem fields [FloorRing K] (ha : 1 ≤ a) (hb : 0 ≤ b) :
    Exact a b (⌊(a-1)*b⌋₊ + 1) (⌊a*b⌋₊ + 1) :=
  exact_of_bounds ha hb (Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha) hb))
    (Nat.lt_floor_add_one _) (Nat.floor_le (mul_nonneg (zero_le_one.trans ha) hb))
    (Nat.lt_floor_add_one _)

end Field

end SLC.Sharp
