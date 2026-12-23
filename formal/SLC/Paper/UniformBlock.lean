import SLC.Paper.UniformTests

/-! A chosen square submatrix of a polynomial linear program. Coordinates
indexed by its columns are the basic variables. All other coordinates
are fixed to zero. We retain tests for *every* constraint row. -/

namespace SLC.Uniform
open Matrix Polynomial
noncomputable section

structure Program (I J : Type) where
  mat : Matrix I J ℤ[X]
  rhs : I → ℤ[X]
  cost : J → ℤ[X]

structure Block (I J : Type) (k : ℕ) where
  row : Fin k → I
  col : Fin k → J

namespace Program
variable {I J : Type} {k l d b r : ℕ} (P : Program I J) (B : Block I J k)

structure Sized (P : Program I J) (d b : ℕ) : Prop where
  mat : ∀ i j, Size (P.mat i j) d (2^b)
  rhs : ∀ i, Size (P.rhs i) d (2^b)
  cost : ∀ j, Size (P.cost j) d (2^b)

def matrix := P.mat.submatrix B.row B.col
def target := P.rhs ∘ B.row
def rowAt (i : I) := P.mat i ∘ B.col
def objective := P.cost ∘ B.col

def den := (P.matrix B).det
def coord := (P.matrix B).cramer (P.target B)
def checkRow (i : I) := residual (P.matrix B) (P.target B) (P.rowAt B i) (P.rhs i)
def value := residual (P.matrix B) (P.target B) (P.objective B) 0

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (f : ℤ[X] →+* F)

def BasicFeasible (x : Fin k → F) :=
  (∀ j, 0 ≤ x j) ∧ ∀ i, (f ∘ P.rowAt B i) ⬝ᵥ x = f (P.rhs i)

def Pass :=
  (∀ j, 0 ≤ f (signPoly (P.coord B j) (P.den B))) ∧ ∀ i, f (P.checkRow B i) = 0

omit [IsStrictOrderedRing F] in
theorem solved {x : Fin k → F} (hx : P.BasicFeasible B f x) :
    (P.matrix B).map f *ᵥ x = f ∘ P.target B :=
  funext fun i => hx.2 (B.row i)

theorem feasible_iff (ne : f (P.den B) ≠ 0) (x : Fin k → F) :
    P.BasicFeasible B f x ↔
      x = (fun j => f (P.coord B j) / f (P.den B)) ∧ P.Pass B f := by
  have eq := basic_iff (P.matrix B) (P.target B) f ne x
  constructor
  · intro hx
    have sol := P.solved B f hx
    refine ⟨eq.mp sol,fun j => ?_,fun i => ?_⟩
    · exact (test_coordinate _ _ _ ne x sol j).mp (hx.1 j)
    · exact (test_equation _ _ _ _ _ ne x sol).mp (hx.2 i)
  · rintro ⟨he,hn,hr⟩
    have sol := eq.mpr he
    exact ⟨fun j => (test_coordinate _ _ _ ne x sol j).mpr (hn j),
      fun i => (test_equation _ _ _ _ _ ne x sol).mpr (hr i)⟩

theorem pass_iff (ne : f (P.den B) ≠ 0) :
    P.Pass B f ↔ ∃ x, P.BasicFeasible B f x :=
  ⟨fun h => ⟨_,(P.feasible_iff B f ne _).mpr ⟨rfl,h⟩⟩,
    fun ⟨x,hx⟩ => ((P.feasible_iff B f ne x).mp hx).2⟩

omit [IsStrictOrderedRing F] in
theorem basic_value (ne : f (P.den B) ≠ 0) {x : Fin k → F} (hx : P.BasicFeasible B f x) :
    (f ∘ P.objective B) ⬝ᵥ x = f (P.value B) / f (P.den B) :=
  eval_objective _ _ _ _ ne x (P.solved B f hx)

def comparison (T : Block I J l) :=
  signPoly (comparePoly (P.value B) (P.den B) (P.value T) (P.den T)) (P.den B * P.den T)

theorem comparison_iff (T : Block I J l) (ne : f (P.den B) ≠ 0) (nt : f (P.den T) ≠ 0)
    {x : Fin k → F} {y : Fin l → F} (hx : P.BasicFeasible B f x) (hy : P.BasicFeasible T f y) :
    (f ∘ P.objective T) ⬝ᵥ y ≤ (f ∘ P.objective B) ⬝ᵥ x ↔ 0 ≤ f (P.comparison B T) := by
  rw [P.basic_value B f ne hx,P.basic_value T f nt hy]
  exact compare_iff _ _ _ _ _ ne nt

def boundDegree (r d : ℕ) := d+r*d

structure Bounds (P : Program I J) (B : Block I J k) (r d b : ℕ) : Prop where
  den : Size (P.den B) (boundDegree r d) (2^rowBits r d b)
  coord : ∀ j, Size (P.coord B j) (boundDegree r d) (2^rowBits r d b)
  row : ∀ i, Size (P.checkRow B i) (boundDegree r d) (2^rowBits r d b)
  value : Size (P.value B) (boundDegree r d) (2^rowBits r d b)

theorem bounds (hp : P.Sized d b) (le : k ≤ r) : P.Bounds B r d b := by
  have hm : ∀ i j, Size (P.matrix B i j) d (2^b) := fun i j => hp.mat (B.row i) (B.col j)
  have ht : ∀ i, Size (P.target B i) d (2^b) := fun i => hp.rhs (B.row i)
  have ld : d+k*d ≤ boundDegree r d := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _
  have lb : rowBits k d b ≤ rowBits r d b := by
    unfold rowBits detBits
    gcongr
  exact ⟨(size_det_bits hm).grow ld lb,fun j => (size_coord_bits hm ht j).grow ld lb,
    fun i => (size_row_bits hm ht (fun j => hp.mat i (B.col j)) (hp.rhs i)).grow ld lb,
    (size_row_bits hm ht (fun j => hp.cost (B.col j)) (Size.zero _ _)).grow ld lb⟩

def TestSize (r d b : ℕ) (p : ℤ[X]) :=
  Size p (4*boundDegree r d) (2^testBits (boundDegree r d) (rowBits r d b))

theorem tests (hp : P.Sized d b) (le : k ≤ r) :
    TestSize r d b (P.den B) ∧
    (∀ j, TestSize r d b (signPoly (P.coord B j) (P.den B))) ∧
    (∀ i, TestSize r d b (P.checkRow B i)) ∧
    (∀ {l : ℕ} (T : Block I J l), l ≤ r → TestSize r d b (P.comparison B T)) ∧
    TestSize r d b (critical (P.value B) (P.den B)) := by
  have h := P.bounds B hp le
  exact ⟨h.den.as_test,fun j => size_sign (h.coord j) h.den,fun i => (h.row i).as_test,
    fun T lt => size_compare h.value h.den (P.bounds T hp lt).value (P.bounds T hp lt).den,
    size_critical h.value h.den⟩

end Program
end
end SLC.Uniform
