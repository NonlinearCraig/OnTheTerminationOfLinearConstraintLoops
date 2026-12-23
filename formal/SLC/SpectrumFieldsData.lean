import SLC.SpectrumFieldsDataRows

/-! Theorem 37 with a single, explicitly bounded integer input valid over both fields. -/

namespace SLC.SpectrumFields

open Spectrum (MatrixStep payload payload_le lengthBound)
open SpectrumEnds (identityRows downRows identity_matrix_iff down_matrix_iff
  identity_entry_bound down_entry_bound)

variable {K X Y : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {d t : Option ℕ} {r n : ℕ}

def Verified (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {X : Type} [AddCommGroup X] [Module K X] (R : X → X → Prop) (d t : Option ℕ) : Prop :=
  (∃ x y, R x y) ∧ (∀ x y z, R x y → R x z → y = z) ∧ Exact K R d t

omit [IsStrictOrderedRing K] in
private theorem rank_transport {R : X → X → Prop} {S : Y → Y → Prop} (e : X →ₗ[K] Y)
    (eq : ∀ x y, R x y → S (e x) (e y)) (k : ℕ)
    (h : ∃ a b, Chain.Rank (K := K) S k a b) : ∃ a b, Chain.Rank (K := K) R k a b := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨fun i => (a i).comp e,b,fun x y r => h _ _ (eq x y r)⟩

private theorem path_transport {U V : Type} {R : U → U → Prop} {S : V → V → Prop} (e : U → V)
    (eq : ∀ x y, R x y → S (e x) (e y)) (k : ℕ) (h : ∃ x, PathFrom R x k) :
    ∃ y, PathFrom S y k := by
  obtain ⟨_,f,_,h⟩ := h
  exact ⟨_,fun j => e (f j),rfl,fun j hj => eq _ _ (h j hj)⟩

private theorem transfer {R : X → X → Prop} {S : Y → Y → Prop}
    (e : X ≃ₗ[K] Y) (eq : ∀ x y, R x y ↔ S (e x) (e y))
    (h : Verified K S d t) : Verified K R d t := by
  have rev (x y : Y) (edge : S x y) : R (e.symm x) (e.symm y) := by
    simpa only [eq,e.apply_symm_apply] using edge
  have fwd (x y : X) := (eq x y).mp
  obtain ⟨⟨x,y,edge⟩,det,depth,run⟩ := h
  refine ⟨⟨_,_,rev x y edge⟩,fun u v w a b => e.injective (det _ _ _ (fwd u v a) (fwd u w b)),?_,?_⟩
  · intro k
    exact Iff.trans ⟨rank_transport e.symm.toLinearMap rev k,rank_transport e.toLinearMap fwd k⟩
      (depth k)
  · intro k
    exact Iff.trans ⟨path_transport e fwd k,path_transport e.symm rev k⟩ (run k)

def pair : (Fin 2 → K) ≃ₗ[K] K × K where
  toFun x := (x 0,x 1)
  invFun x := ![x.1,x.2]
  left_inv x := by simp [funext_iff,Fin.forall_fin_succ]
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def single : (Fin 1 → K) ≃ₗ[K] K where
  toFun x := x 0
  invFun x := fun _ => x
  left_inv x := by simp [funext_iff,Fin.forall_fin_succ]
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Data (P : Rows n r) (d t : Option ℕ) : Prop :=
  payload P ≤ lengthBound d t ∧
  ∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    Verified F (MatrixStep (F := F) P) d t

theorem identity_data : Data identityRows none none := by
  refine ⟨payload_le (by decide) (by decide) identity_entry_bound (by simp),?_⟩
  intro F _ _ _
  apply transfer (S := stay) single
  · intro x y
    rw [identity_matrix_iff,stay_iff]
    rfl
  refine ⟨⟨0,0,(stay_iff _ _).mpr rfl⟩,?_,?_,?_⟩
  · exact fun _ _ _ h g => ((stay_iff _ _).mp h).trans ((stay_iff _ _).mp g).symm
  · intro k
    simpa using stay_depth (K := F) k
  · intro k
    exact ⟨by simp,fun _ => stay_runtime k⟩

theorem dec_data : Data (downRows none) (some 1) none := by
  refine ⟨payload_le (by decide) (by decide) (down_entry_bound none) (by simp),?_⟩
  intro F _ _ _
  apply transfer (S := dec) single
  · intro x y
    simp [down_matrix_iff,dec_iff,single]
  refine ⟨⟨1,_,(dec_iff _ _).mpr ⟨le_rfl,rfl⟩⟩,?_,?_,?_⟩
  · exact fun _ _ _ h g => ((dec_iff _ _).mp h).2.trans ((dec_iff _ _).mp g).2.symm
  · intro k
    simpa using dec_depth (K := F) k
  · intro k
    exact ⟨by simp,fun _ => dec_runtime k⟩

theorem slack_data (M : ℕ) : Data (slackRows M) (some (M+2)) none := by
  refine ⟨payload_le (by decide) (by decide) (slack_small M) (by simp),?_⟩
  intro F _ _ _
  rw [slack_matrix]
  refine ⟨⟨![0,1,0],_,(Slack.step_iff _ _ _).mpr ⟨by simp [Slack.guard],rfl⟩⟩,
    fun _ _ _ => Slack.deterministic M,?_,?_⟩
  · intro k
    simpa using Slack.depth (K := F) M k
  · intro k
    exact ⟨by simp,fun _ => Slack.runtime M k⟩

def update (a : K) : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![a*x 0-x 1,a*x 1]
  map_add' x y := by
    simp [funext_iff,Fin.forall_fin_succ]
    constructor <;> ring
  map_smul' c x := by
    simp [funext_iff,Fin.forall_fin_succ]
    constructor <;> ring

def LinearUpdate (P : Rows 2 r) : Prop :=
  ∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    ∃ f : (Fin 2 → F) →ₗ[F] (Fin 2 → F), ∀ x y, MatrixStep P x y → y = f x

theorem finite_data {m n : ℕ} (h : m ≤ n) :
    ∃ P : Rows 2 7, Data P (some (m+1)) (some (n+1)) ∧ LinearUpdate P := by
  obtain ⟨a,b,ha,hb,g,s,p,q,hq,le,hp,ea,eb⟩ := parameters h
  refine ⟨finiteRows p q,⟨payload_le (by decide) (by decide) (finite_small le hp) (by simp),?_⟩,?_⟩
  · intro F _ _ _
    have ha' : (1 : F) ≤ a := by exact_mod_cast ha
    have hb' : (0 : F) ≤ b := by exact_mod_cast hb
    have eq := Sharp.exact_of_bounds (d := m) (t := n) ha' hb'
      (by exact_mod_cast g.ge)
      (by exact_mod_cast (show (a-1)*b < m+1 by linarith))
      (by exact_mod_cast (show (n : ℚ) ≤ a*b by linarith))
      (by exact_mod_cast (show a*b < n+1 by linarith))
    apply transfer (S := Sharp.Step (a : F) (b : F)) pair
    · exact finite_matrix hq (by exact_mod_cast ea) (by exact_mod_cast eb)
    refine ⟨nonempty _ _ hb',fun _ _ _ => deterministic _ _,?_,?_⟩
    · simpa only [Sharp.HasRank,Option.some.injEq,exists_eq_left'] using eq.1
    · simpa using eq.2
  · intro F _ _ _
    refine ⟨update (a : F),fun x y e => ?_⟩
    have step := (finite_matrix (a := (a:F)) (b := (b:F)) hq
      (by exact_mod_cast ea) (by exact_mod_cast eb) x y).mp e
    exact (pair (K := F)).injective step.2

theorem theorem37_fields_data (d t : Option ℕ) (h : possible d t) :
    ∃ n ≤ 3, ∃ r ≤ 10, ∃ P : Rows n r, Data P d t := by
  cases d with
  | none =>
    cases t with
    | none => exact ⟨1,by decide,2,by decide,_,identity_data⟩
    | some _ => exact False.elim h
  | some m =>
    cases t with
    | none =>
      change 1 ≤ m at h
      match m with
      | 0 => omega
      | 1 => exact ⟨1,by decide,4,by decide,_,dec_data⟩
      | m+2 => exact ⟨3,le_rfl,10,le_rfl,_,slack_data m⟩
    | some n =>
      change 1 ≤ m ∧ m ≤ n at h
      obtain _|m := m
      · omega
      obtain _|n := n
      · omega
      obtain ⟨P,hP,_⟩ := finite_data (Nat.le_of_succ_le_succ h.2)
      exact ⟨2,by decide,7,by decide,P,hP⟩

end SLC.SpectrumFields
