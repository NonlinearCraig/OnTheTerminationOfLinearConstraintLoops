import SLC.Concise.LabelsMatrixReal

/-!
# From the input inequalities to a periodic guard problem

Neither a matrix nor a numerical bound on deviations is supplied.
The width counts unsigned magnitudes in the two dense matrices and
the constant terms, with one bit for each zero. All intermediate
bounds can be computed before starting the orbit search.
-/

namespace SLC.Labels
open IntegerHull.Box

variable {n r : ℕ} (P : Rows n r)

def inputBits := labelBits (fun i (_ : Fin 1) => P.rhs i) + labelBits P.A + labelBits P.B

theorem input_height : Height P (2^inputBits P) := by
  intro i
  have c := labelFits (fun i (_ : Fin 1) => P.rhs i) i 0
  unfold inputBits
  exact ⟨c.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun j => (labelFits P.A i j).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun j => (labelFits P.B i j).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def chosen := recover P (inputBits P)
def matrixWidth := matrixBits n (inputBits P)
def boxWidth := radiusBits n (inputBits P) (matrixWidth P) r
def data := search P (chosen P) (inputBits P) (matrixWidth P)

theorem choose_matrix (h : ∃ M, RealDeviation P M) :
    RealDeviation P (chosen P) ∧ MatrixSize (chosen P) (matrixWidth P) :=
  recover_correct P (input_height P) h

theorem data_correct (funct : Functional P) : Represents P (chosen P) (data P) :=
  search_correct P _ funct (input_height P) (recover_size P _)

def fitsBox (R : ℕ) (a : Label n r) : Bool := decide (∀ j i, (a j i).natAbs ≤ R)

theorem fitsBox_iff (R : ℕ) (a : Label n r) : fitsBox R a = true ↔ Inside R a :=
  by rw [fitsBox,decide_eq_true_eq]; rfl

def check (R : ℕ) (T : Table n r) (a : Label n r) (s : ℕ) : Bool :=
  fitsBox R a && decide (0 < s) && decide (s ≤ volume n r R) &&
  decide (replay T a s = a) &&
  (List.range s).all fun j => fitsBox R (replay T a j) && (T (replay T a j)).isSome

theorem check_iff (R : ℕ) (T : Table n r) (a : Label n r) (s : ℕ) :
    check R T a s = true ↔ Inside R a ∧ 0 < s ∧ s ≤ volume n r R ∧
      (∀ j < s, Inside R (replay T a j)) ∧ Cycle T a s := by
  simp only [check,Bool.and_eq_true,fitsBox_iff,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Option.isSome_iff_exists,Cycle]
  constructor
  · rintro ⟨⟨⟨⟨a,p⟩,len⟩,ret⟩,step⟩
    exact ⟨a,p,len,fun j le => (step j le).1,ret,fun j le => (step j le).2⟩
  · rintro ⟨a,p,len,all,ret,ok⟩
    exact ⟨⟨⟨⟨a,p⟩,len⟩,ret⟩,fun j le => ⟨all j le,ok j le⟩⟩

def offsetWidth := edgeBits n (inputBits P) r + matrixWidth P+n+1

theorem data_small (h : ∃ M, RealDeviation P M) (a : Label n r) (t : ℕ) :
    FitsVec (offsetWidth P) (offset (data P) a t) :=
  offset_bits P _ (choose_matrix P h).1 (input_height P) (choose_matrix P h).2
    Nat.lt_two_pow_self a t

theorem rhs_small (h : ∃ M, RealDeviation P M) (a : Label n r) (t : ℕ) (i : Fin r) :
    Small (offsetWidth P+inputBits P+n+1)
      (P.rhs i - P.lhs i (0,offset (data P) a t)) := by
  rw [Rows.lhs_eq]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add]
  have hp := input_height P i
  exact ((small_iff.mpr hp.1).widen (by omega : inputBits P ≤ offsetWidth P+inputBits P+n)).sub
    (sum_bound _ _ (fun j => small_iff.mpr (hp.2.2 j)) (data_small P h a t))

/-- The two parameters guessed for the periodic test have explicit
polynomial bit widths in the dimensions and the input encoding. -/
theorem guess_small {a : Label n r} {s : ℕ}
    (ok : check (2^boxWidth P) (data P) a s = true) :
    labelBits a ≤ n*(r*(boxWidth P+1)) ∧ 0 < s ∧ s ≤ 2^((boxWidth P+2)*r*n) := by
  obtain ⟨inside,pos,len,_⟩ := (check_iff _ _ _ _).mp ok
  exact ⟨bits_le inside,pos,len.trans (volume_bits _ _ _)⟩

/-- The deterministic case of Theorem 65, reduced to the periodic
guard problem of Proposition 68. Only P is used by the construction. -/
theorem periodic_from_input (funct : Functional P) (h : ∃ M, RealDeviation P M) :
    Nontermination P.Step ↔ ∃ a s, check (2^boxWidth P) (data P) a s = true ∧
      Passes P (chosen P) s (offset (data P) a) := by
  obtain ⟨deviation,size⟩ := choose_matrix P h
  refine Iff.trans (periodic_search P _ funct deviation (input_height P) size
    (ρ := r) Nat.lt_two_pow_self) ?_
  constructor
  · rintro ⟨a,inbox,s,pos,len,all,cycle,pass⟩
    exact ⟨a,s,(check_iff _ _ _ _).mpr ⟨inbox,pos,len,all,cycle⟩,pass⟩
  · rintro ⟨a,s,ok,pass⟩
    obtain ⟨inbox,pos,len,all,cycle⟩ := (check_iff _ _ _ _).mp ok
    exact ⟨a,inbox,s,pos,len,all,cycle,pass⟩

end SLC.Labels
