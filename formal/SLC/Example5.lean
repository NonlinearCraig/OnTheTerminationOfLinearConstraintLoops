import SLC.Example5Checks
import SLC.Example5Funds

/-!
Adapted from the project's research/lean54-extra/Extra/FalseReturn.lean.

# Example 5 in the compiled conjunction

The five checkpoints occur on a single finite integer execution. The data are in
physical order. A checkpoint fixes the source vertex of its outgoing selector
and every clock, quota, counter and complement. It leaves both budgets free.
-/

namespace SLC.Example5

open SLC.Blocks SLC.Control SLC.Numeric
open SLC.Numbering (node flatten graph)
open SLC.Selectors (Graph Node)

section Paths

variable {X : Type} {R : X → X → Prop} {n m : ℕ} {x y : X}

private theorem from_path (p : PathFrom R x n) : ∃ y, Timed R n x y := by
  induction n generalizing x with
  | zero => exact ⟨x,.nil _⟩
  | succ n ih =>
    obtain ⟨w,h0,h⟩ := p
    obtain ⟨y,t⟩ := ih (x := w 1) ⟨fun i => w (i+1),rfl,
      fun i hi => h _ (Nat.succ_lt_succ hi)⟩
    rw [← h0]
    exact ⟨y,.cons (h 0 (Nat.zero_lt_succ n)) t⟩

end Paths

abbrev VertexType := Vertex (Hub Lab)

variable {v : ℕ} (σ : VertexType ≃ Fin v)

def matrix := Numbering.rows σ (compile ctl) (root .P) (root .Q)

def At (x : Point) (z : Vec (v+v+16)) : Prop :=
  ∃ e u, (graph σ (compile ctl)).src e = σ x.1 ∧ z = point e (flatten x.2) u

private theorem numbered {n : ℕ} {x y : Point} (path : Timed rel n x y) :
    Timed (graph σ (compile ctl)).Edge n (node σ x) (node σ y) :=
  Timed.map (node σ) (fun a b h => (Numbering.edge_iff σ (compile ctl) a b).mpr h) path

/-- Project a path of arbitrary length back to the physical graph. -/
private theorem unnumber {n : ℕ} {z t : Vec (v+v+16)} {x : Point}
    (path : Timed (matrix σ).Step n z t) (h : At σ x z) : ∃ y, Timed rel n x y := by
  induction path generalizing x with
  | nil => exact ⟨x,.nil _⟩
  | @cons n a b c edge _ ih =>
    obtain ⟨e,u,hs,rfl⟩ := h
    let G := graph σ (compile ctl)
    obtain ⟨f,y,u',rfl,k⟩ := project (G := G) (σ (root .P)) (σ (root .Q)) Numbering.weight edge
    let d : Point := (σ.symm (G.src f), Numbering.readState y)
    have src : G.src f = σ d.1 := (σ.apply_symm_apply _).symm
    have vec : flatten d.2 = y := Numbering.flatten_read y
    have here : At σ d (point f y u') := ⟨f,u',src,by rw [vec]⟩
    obtain ⟨last,rest⟩ := ih here
    refine ⟨last,.cons ?_ rest⟩
    apply (Numbering.edge_iff σ (compile ctl) x d).mp
    change G.Edge (σ x.1, flatten x.2) (σ d.1, flatten d.2)
    rw [← src, vec, ← hs]
    exact k

theorem no_eleven {z : Vec (v+v+16)} (atEnd : At σ atP z) : ¬PathFrom (matrix σ).Step z 11 := by
  intro h
  obtain ⟨_,path⟩ := from_path h
  obtain ⟨_,walk⟩ := unnumber σ path atEnd
  obtain ⟨w,h0,_,steps⟩ := walk.path
  exact cannot_continue ⟨w,h0,steps⟩

/-- The actual initial budgets are fixed before the selector is chosen. -/
def PaidStart (b : Vec 2) (z : Vec (v+v+16)) : Prop :=
  ∃ e, (graph σ (compile ctl)).src e = σ startPoint.1 ∧
    z = point e (flatten startPoint.2) b

/-- The intermediate state after four edges is the second slot of
the zero-test branch, despite the positive tested counter. -/
theorem through_claim :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ b : Vec 2, (∀ i, K ≤ b i) →
    ∃ z₀ z₁ zc z₂ z₃, PaidStart σ b z₀ ∧ At σ before z₁ ∧ At σ claimed zc ∧
      At σ atQ z₂ ∧ At σ atP z₃ ∧
      Timed (matrix σ).Step 4007 z₀ z₁ ∧ Timed (matrix σ).Step 4 z₁ zc ∧
      Timed (matrix σ).Step 32 zc z₂ ∧
      Timed (matrix σ).Step 1 z₂ z₃ := by
  let p := σ (root .P)
  let q := σ (root .Q)
  obtain ⟨b₂,tail⟩ := pay p q Numbering.weight (numbered σ back) 0
  obtain ⟨bc,middle⟩ := pay p q Numbering.weight (numbered σ after_claim) b₂
  obtain ⟨b₁,branch⟩ := pay p q Numbering.weight (numbered σ claim) bc
  obtain ⟨b₀,head⟩ := pay p q Numbering.weight (numbered σ honest) b₁
  refine ⟨max 0 (max (b₀ 0) (b₀ 1)),by omega,?_⟩
  intro b hb
  have large : ∀ i, b₀ i ≤ b i := by
    intro i
    have hi := hb i
    fin_cases i <;> exact le_trans (le_trans (by first | apply le_max_left | apply le_max_right)
      (le_max_right _ _)) hi
  obtain ⟨u₁,h₁,r₁⟩ := head b large
  obtain ⟨uc,hc,rc⟩ := branch u₁ h₁
  obtain ⟨u₂,h₂,r₂⟩ := middle uc hc
  obtain ⟨u₃,_,r₃⟩ := tail u₂ h₂
  have exitP := (Numbering.edge_iff σ (compile ctl) startPoint startPoint).mpr
    ⟨false,rfl,wait_zero⟩
  obtain ⟨e₃,g₃,_⟩ := exitP
  obtain ⟨e₂,g₂,s₃⟩ := r₃ e₃ g₃
  obtain ⟨ec,gc,s₂⟩ := r₂ e₂ g₂
  obtain ⟨e₁,g₁,sc⟩ := rc ec gc
  obtain ⟨e₀,g₀,s₁⟩ := r₁ e₁ g₁
  exact ⟨_,_,_,_,_,⟨e₀,g₀,rfl⟩,⟨e₁,u₁,g₁,rfl⟩,⟨ec,uc,gc,rfl⟩,
    ⟨e₂,u₂,g₂,rfl⟩,⟨e₃,u₃,g₃,rfl⟩,s₁,sc,s₂,s₃⟩

/-- One threshold suffices for every larger choice of both initial budgets. -/
theorem trace_with_reserves :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ b : Vec 2, (∀ i, K ≤ b i) →
    ∃ z : ℕ → Vec (v+v+16), (∀ t < 4044, (matrix σ).Step (z t) (z (t+1))) ∧
      PaidStart σ b (z 0) ∧ At σ before (z 4007) ∧ At σ atQ (z 4043) ∧
      At σ atP (z 4044) ∧ ¬PathFrom (matrix σ).Step (z 4044) 11 := by
  obtain ⟨K,hK,build⟩ := through_claim σ
  refine ⟨K,hK,fun b hb => ?_⟩
  obtain ⟨x,y,_,q,p,hx,hy,_,hq,hp,first,branch,second,third⟩ := build b hb
  obtain ⟨z,z₀,atError,atQeq,atPeq,hz⟩ := stitch first (branch.append second) third
  refine ⟨z,hz,?_,?_,?_,?_,?_⟩
  · rwa [z₀]
  · rwa [atError]
  · rwa [atQeq]
  · rwa [atPeq]
  · rw [atPeq]
    exact no_eleven σ hp

/-- The actual 4044-step return, for any consistent numbering of the vertices. -/
theorem trace :
    ∃ z : ℕ → Vec (v+v+16), (∀ t < 4044, (matrix σ).Step (z t) (z (t+1))) ∧
      At σ startPoint (z 0) ∧ At σ before (z 4007) ∧ At σ atQ (z 4043) ∧
      At σ atP (z 4044) ∧ ¬PathFrom (matrix σ).Step (z 4044) 11 := by
  obtain ⟨K,_,build⟩ := trace_with_reserves σ
  obtain ⟨z,h,⟨e,he,eq⟩,f⟩ := build (fun _ => K) (fun _ => le_rfl)
  exact ⟨z,h,⟨e,_,he,eq⟩,f⟩

/-- No other initial state can give an infinite run either. -/
theorem no_infinite :
    ¬ Coding.NT (DirectRows.input (Equiv.refl (Fin 3)) source 0 0 0) :=
  fun h => never_halts ((DirectRows.halts_iff (Equiv.refl (Fin 3)) source 0 0 0).mpr h)

/-- Use the same explicit numbering as the reduction in Theorem 6. -/
def numbering := DirectRows.vertices
  (DirectRows.hubs (DirectRows.labels (Equiv.refl (Fin 3)) 0 0))

theorem example5 :
    ¬ Machine.Halts source initial ∧
    ∃ z : ℕ → Vec _, (∀ t : ℕ, t < 4044 → (DirectRows.rows (Equiv.refl (Fin 3)) source 0 0 0).Step
      (z t) (z (t+1))) ∧ At numbering startPoint (z 0) ∧ At numbering before (z 4007) ∧
      At numbering atQ (z 4043) ∧ At numbering atP (z 4044) ∧
      ¬PathFrom (DirectRows.rows (Equiv.refl (Fin 3)) source 0 0 0).Step (z 4044) 11 :=
  ⟨never_halts,trace numbering⟩

end SLC.Example5
