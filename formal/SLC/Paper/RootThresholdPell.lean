import SLC.Paper.AffineThresholdScale
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided rational approximants for Theorem 54

The k-th column starts at (0,1). Projecting onto the two left
eigenvectors gives an exact error identity for both ratios. The upper
ratio is already bounded by b after one step.
-/

namespace SLC.RootThreshold
variable {K : Type} [Field K]

def pell (a b : K) : K × K →ₗ[K] K × K where
  toFun z := ((b*z.1 + a*z.2)/(b+a),(z.1 + b*z.2)/(b+a))
  map_add' x y := by
    apply Prod.ext
    all_goals simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' c x := by
    apply Prod.ext
    all_goals simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring

def column (a b : K) (k : ℕ) := (pell a b)^[k] (0,1)
def lower (a b : K) (k : ℕ) := (column a b k).1 / (column a b k).2
def upper (a b : K) (k : ℕ) := a * (column a b k).2 / (column a b k).1
def approx (a b : K) (k : ℕ) (sign : Bool) := if sign then lower a b k else upper a b k
def value (sign : Bool) (x : K) := if sign then x else -x

theorem next (a b : K) (k : ℕ) :
    column a b (k+1) =
      ((b*(column a b k).1 + a*(column a b k).2)/(b+a),
       ((column a b k).1 + b*(column a b k).2)/(b+a)) :=
  Function.iterate_succ_apply' _ _ _

variable [LinearOrder K] [IsStrictOrderedRing K]

def Box (b : K) (x : K × K) : Prop := 0 ≤ x.1 ∧ x.1 ≤ b ∧ 0 ≤ x.2 ∧ x.2 ≤ b

theorem pell_box {a b : K} (ha : 1 ≤ a) (hb : a < b) {x : K × K} (hx : Box b x) :
    Box b (pell a b x) := by
  obtain ⟨p,q,u,v⟩ := hx
  have ap := zero_lt_one.trans_le ha
  have bp := ap.trans hb
  have pos := add_pos bp ap
  change 0 ≤ (b*x.1+a*x.2)/(b+a) ∧ (b*x.1+a*x.2)/(b+a) ≤ b ∧
    0 ≤ (x.1+b*x.2)/(b+a) ∧ (x.1+b*x.2)/(b+a) ≤ b
  rw [div_le_iff₀ pos,div_le_iff₀ pos]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left q bp.le,mul_le_mul_of_nonneg_left v ap.le]
  · nlinarith [mul_le_mul_of_nonneg_left v bp.le,mul_le_mul_of_nonneg_left ha bp.le]

theorem column_pos {a b : K} (ha : 1 ≤ a) (hb : a < b) (k : ℕ) :
    0 ≤ (column a b k).1 ∧ 0 < (column a b k).2 := by
  have ap := zero_lt_one.trans_le ha
  have bp := ap.trans hb
  induction k with
  | zero => exact ⟨le_rfl,zero_lt_one⟩
  | succ k h =>
    obtain ⟨p,q⟩ := h
    rw [next]
    constructor <;> dsimp only <;> positivity

theorem ratio_bounds {a b : K} (ha : 1 ≤ a) (hb : a < b) {k : ℕ} (hk : 1 ≤ k) :
    0 < (column a b k).1 ∧ 0 < lower a b k ∧ lower a b k ≤ b ∧
    0 < upper a b k ∧ upper a b k ≤ b := by
  obtain _|j := k
  · omega
  obtain ⟨p,q⟩ := column_pos ha hb j
  have ap := zero_lt_one.trans_le ha
  have bp := ap.trans hb
  have pos := add_pos bp ap
  have b2 : a ≤ b*b := hb.le.trans (le_mul_of_one_le_right bp.le (ha.trans hb.le))
  have pp : 0 < (column a b (j+1)).1 := by rw [next]; dsimp only; positivity
  have qp := (column_pos ha hb (j+1)).2
  refine ⟨pp,div_pos pp qp,?_,div_pos (mul_pos ap qp) pp,?_⟩
  · rw [lower,div_le_iff₀ qp,next]
    dsimp only
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right pos]
    linarith [mul_le_mul_of_nonneg_right b2 q.le]
  · rw [upper,div_le_iff₀ pp,next]
    dsimp only
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right pos]
    linarith [mul_le_mul_of_nonneg_right b2 p]

theorem approx_box {a b : K} (ha : 1 ≤ a) (hb : a < b) {k : ℕ} (hk : 1 ≤ k)
    (s : Bool) : 0 ≤ approx a b k s ∧ approx a b k s ≤ b := by
  obtain ⟨_,pl,lu,pu,uu⟩ := ratio_bounds ha hb hk
  cases s
  · exact ⟨pu.le,uu⟩
  · exact ⟨pl.le,lu⟩

def rho (b r : K) := (b-r)/(b+r)

theorem ratio_gap {a b r : K} (hr : 1 ≤ r) (sq : r*r = a) (hb : a < b) (k : ℕ) :
    r*(column a b k).2 - (column a b k).1 =
      rho b r ^ k * (r*(column a b k).2 + (column a b k).1) := by
  have rp := zero_lt_one.trans_le hr
  have ap := sq ▸ mul_pos rp rp
  have bp := ap.trans hb
  have pos := add_pos bp rp
  induction k with
  | zero => simp [column]
  | succ k ih =>
    have minus (p q : K) :
        r*((p+b*q)/(b+a)) - (b*p+a*q)/(b+a) =
        ((b-r)/(b+a)) * (r*q-p) := by rw [← sq]; ring
    have plus (p q : K) :
        r*((p+b*q)/(b+a)) + (b*p+a*q)/(b+a) =
        ((b+r)/(b+a)) * (r*q+p) := by rw [← sq]; ring
    rw [next]
    dsimp only
    rw [minus,plus,ih,pow_succ']
    unfold rho
    field_simp

theorem approx_error {a b r : K} (hr : 1 ≤ r) (sq : r*r = a) (hb : a < b)
    {k : ℕ} (hk : 1 ≤ k) (s : Bool) :
    0 ≤ value s r - value s (approx a b k s) ∧
    value s r - value s (approx a b k s) ≤ 2*b * rho b r ^ k := by
  have rp := zero_lt_one.trans_le hr
  have ra : r ≤ a := sq ▸ le_mul_of_one_le_right rp.le hr
  have ha := hr.trans ra
  have rb := ra.trans hb.le
  have pos := (column_pos ha hb k).2
  have first := (ratio_bounds ha hb hk).1
  have nonneg : 0 ≤ rho b r ^ k :=
    pow_nonneg (div_nonneg (sub_nonneg.mpr rb) (add_nonneg (rp.le.trans rb) rp.le)) _
  obtain ⟨low,top⟩ := approx_box ha hb hk s
  have eq : value s r - value s (approx a b k s) =
      rho b r ^ k * (r + approx a b k s) := by
    have gap := ratio_gap hr sq hb k
    cases s
    · change -r - -(a * (column a b k).2 / (column a b k).1) =
        rho b r ^ k * (r + a * (column a b k).2 / (column a b k).1)
      rw [show a * (column a b k).2 = r * (r * (column a b k).2) by rw [← mul_assoc,sq]]
      field_simp
      linarith [congrArg (fun x => r * x) gap]
    · change r - ((column a b k).1 / (column a b k).2) =
        rho b r ^ k * (r + (column a b k).1 / (column a b k).2)
      field_simp
      linarith
  rw [eq,mul_comm (2*b)]
  exact ⟨mul_nonneg nonneg (add_nonneg rp.le low),
    mul_le_mul_of_nonneg_left (by linarith) nonneg⟩

end SLC.RootThreshold
