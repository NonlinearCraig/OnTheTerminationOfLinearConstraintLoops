import SLC.Paper.MarkovEmbedTime
import SLC.Paper.MarkovTestAffine
import SLC.Paper.AffineThresholdScale

/-!
# From the depth clock to an ordinary column-vector input

The two extra state coordinates and the four clock guards are numbered
explicitly. The linear maps in both directions are inverse on every state,
so this change of coordinates preserves paths even for empty guards.
-/

namespace SLC.MarkovEmbed

open AffineThreshold

variable {n m k : ℕ}

abbrev ClockState (n : ℕ) := ((Fin n → ℚ) × ℚ) × ℚ
abbrev ClockIndex (m : ℕ) := Fin m ⊕ Bool × Bool

def append (n : ℕ) : ((Fin n → ℚ) × ℚ) →ₗ[ℚ] (Fin (n+1) → ℚ) where
  toFun z := Fin.snoc z.1 z.2
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;> simp
  map_smul' a x := by
    funext i
    cases i using Fin.lastCases <;> simp

def strip (n : ℕ) : (Fin (n+1) → ℚ) →ₗ[ℚ] ((Fin n → ℚ) × ℚ) where
  toFun x := (fun i => x i.castSucc,x (Fin.last n))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem strip_append (x : (Fin n → ℚ) × ℚ) : strip n (append n x) = x := by
  simp [strip,append]

theorem append_strip (x : Fin (n+1) → ℚ) : append n (strip n x) = x := by
  funext i
  cases i using Fin.lastCases <;> simp [strip,append]

def pack (n : ℕ) : ClockState n →ₗ[ℚ] (Fin (n+2) → ℚ) where
  toFun z := append (n+1) (append n z.1,z.2)
  map_add' x y := by
    rw [← map_add,Prod.fst_add,map_add]
    rfl
  map_smul' a x := by
    simp only [Prod.smul_fst,map_smul,RingHom.id_apply]
    rw [← map_smul (append (n+1))]
    rfl

def unpack (n : ℕ) : (Fin (n+2) → ℚ) →ₗ[ℚ] ClockState n where
  toFun x := (strip n (strip (n+1) x).1,(strip (n+1) x).2)
  map_add' x y := by
    rw [map_add,Prod.fst_add,map_add]
    rfl
  map_smul' a x := by
    simp only [map_smul,Prod.smul_fst,RingHom.id_apply]
    rfl

theorem unpack_pack (x : ClockState n) : unpack n (pack n x) = x := by
  change (strip n (strip (n+1) (append (n+1) (append n x.1,x.2))).1,
    (strip (n+1) (append (n+1) (append n x.1,x.2))).2) = x
  rw [strip_append,strip_append]

theorem pack_unpack (x : Fin (n+2) → ℚ) : pack n (unpack n x) = x := by
  change append (n+1) (append n (strip n (strip (n+1) x).1),(strip (n+1) x).2) = x
  rw [append_strip]
  exact append_strip x

def guards (m : ℕ) : ClockIndex m ≃ Fin (m+4) :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv

section Clock
variable (Q : Loop ℚ (ClockState n) (ClockIndex m))

def flatten : Loop ℚ (Fin (n+2) → ℚ) (Fin (m+4)) where
  G i := (Q.G ((guards m).symm i)).comp (unpack n)
  b i := Q.b ((guards m).symm i)
  F := (pack n).comp (Q.F.comp (unpack n))
  u := pack n Q.u

theorem flatten_edge (x y : ClockState n) :
    (flatten Q).Edge (pack n x) (pack n y) ↔ Q.Edge x y := by
  rw [Loop.edge_iff,Loop.edge_iff]
  simp only [flatten,LinearMap.comp_apply,unpack_pack,← map_add]
  have inj : Function.Injective (pack n) := Function.LeftInverse.injective unpack_pack
  refine and_congr ?_ inj.eq_iff
  constructor
  · intro h j
    simpa only [Equiv.symm_apply_apply] using h (guards m j)
  · exact fun h i => h _

theorem flatten_time (k : ℕ) : (flatten Q).Time k ↔ Q.Time k := by
  unfold Loop.Time Loop.Path
  apply not_congr
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i => unpack n (x i),fun i hi => (flatten_edge Q _ _).mp ?_⟩
    rw [pack_unpack,pack_unpack]
    exact h i hi
  · rintro ⟨x,h⟩
    exact ⟨fun i => pack n (x i),fun i hi => (flatten_edge Q _ _).mpr (h i hi)⟩

end Clock

variable (P : Loop ℚ (Fin n → ℚ) (Fin m))

def depthOrbit (k : ℕ) : Instance (order (m+4) (n+3)) (n+4) :=
  toOrbit (flatten (P.toTime k))

theorem depthOrbit_valid (k : ℕ) : (depthOrbit P k).valid := toOrbit_valid _

theorem depth_iff_hit (hk : 1 ≤ k) :
    P.Depth k ↔ (depthOrbit P k).hit (horizon (m+4) k) :=
  (P.toTime_iff (columns ℚ (Fin n)) hk).symm.trans
    ((flatten_time _ _).symm.trans (time_iff_hit _ hk))

theorem hit_iff_depth {d l N : ℕ} (L : Instance d l) (hN : 1 ≤ N) :
    L.hit N ↔ ((Markov.loop L.P L.p L.a L.c N).toDepth N).Depth N :=
  (Markov.hit_iff_time L.P L.p L.a L.c N).trans
    ((Markov.loop L.P L.p L.a L.c N).toDepth_iff Markov.coordinates hN).symm

/-- Both threshold tests reduce to promised instances at positive horizons.
Conversely an arbitrary Markov input reduces to either affine threshold;
these two implications need no numerical promises on the Markov input. -/
theorem theorem51 {d l N : ℕ} (hk : 1 ≤ k) (L : Instance d l) (hN : 1 ≤ N) :
    ((toOrbit P).valid ∧ 1 ≤ horizon m k ∧
      (P.Time k ↔ (toOrbit P).hit (horizon m k))) ∧
    ((depthOrbit P k).valid ∧ 1 ≤ horizon (m+4) k ∧
      (P.Depth k ↔ (depthOrbit P k).hit (horizon (m+4) k))) ∧
    (L.hit N ↔ (Markov.loop L.P L.p L.a L.c N).Time N) ∧
    (L.hit N ↔ ((Markov.loop L.P L.p L.a L.c N).toDepth N).Depth N) :=
  ⟨⟨toOrbit_valid P,horizon_pos _ _,time_iff_hit P hk⟩,
    ⟨depthOrbit_valid P k,horizon_pos _ _,depth_iff_hit P hk⟩,
    Markov.hit_iff_time _ _ _ _ _,hit_iff_depth L hN⟩

end SLC.MarkovEmbed
