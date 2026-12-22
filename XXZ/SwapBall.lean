module

public import XXZ.SwapNetwork

/-!
# Torus neighbourhoods of bounded multiplicity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}
  {σ τ : Config (Site L)} {T : Finset (Site L)} {q : ℝ}
  {I : Finset (Site L × Site L)} {S : Finset (Config (Site L))}

def Close (n : ℕ) (x y : Site L) := ∃ u, count u ≤ n ∧ x + project L u = y

theorem Close.refl (n : ℕ) (x : Site L) : Close n x x :=
  ⟨0,by simp [count],by simp⟩

theorem Close.symm (h : Close n x y) : Close n y x := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨-u,by simpa [count] using h,by rw [add_assoc,← project_add,add_neg_cancel,project_zero,add_zero]⟩

theorem Close.add (h : Close n x y) (g : Close m y z) : Close (n+m) x z := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,g,rfl⟩ := g
  refine ⟨u+v,?_,by simp [add_assoc]⟩
  simp only [count,Prod.fst_add,Prod.snd_add] at *
  omega

theorem Close.inc (h : Close n x y) (hn : n ≤ m) : Close m x y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨u,h.trans hn,rfl⟩

def around (n : ℕ) (x : Site L) := univ.filter (Close n x)

@[simp] theorem mem_around : y ∈ around n x ↔ Close n x y := by simp [around]

theorem around_card (n : ℕ) (x : Site L) : (around n x).card ≤ (2*n+1)^2 := by
  let I := Finset.Icc (-(n:ℤ)) n
  have hI : I.card = 2*n+1 := by unfold I; rw [Int.card_Icc]; omega
  have h : around n x ⊆ (I ×ˢ I).image (fun u => x + project L u) := by
    intro y hy
    obtain ⟨u,h,rfl⟩ := mem_around.mp hy
    refine mem_image.mpr ⟨u,?_,rfl⟩
    simp only [I,mem_product,mem_Icc]
    unfold count at h
    omega
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_product,hI,sq]))

def incident (n : ℕ) (i : Arc L) : Finset (Edge L) := around n i.1 ×ˢ univ

def arcs (n : ℕ) (T : Finset (Site L)) :=
  (T ×ˢ T).filter (fun i => Close n i.1 i.2)

theorem incident_overlap (n : ℕ) (T : Finset (Site L)) :
    overlap (arcs n T) (incident n) ((4*n+1:ℝ)^4) := by
  intro i
  let V := around (n+n) i.1
  have h : ((arcs n T).filter fun j => i ∈ incident n j) ⊆ V ×ˢ V := by
    intro j hj
    obtain ⟨hj,hi⟩ := mem_filter.mp hj
    have hn := (mem_around.mp (mem_product.mp hi).1).symm
    exact mem_product.mpr ⟨mem_around.mpr (hn.inc (by omega)),
      mem_around.mpr (hn.add (mem_filter.mp hj).2)⟩
  have hm : V.card ≤ (4*n+1)^2 := (around_card (n+n) _).trans (by rw [show 2*(n+n)=4*n by omega])
  have hp : _ ≤ (4*n+1)^2 * (4*n+1)^2 := (card_le_card h).trans (by rw [card_product]; exact Nat.mul_le_mul hm hm)
  rw [show (4*n+1:ℝ)^4 = (4*n+1)^2 * (4*n+1)^2 by ring]
  exact_mod_cast hp

theorem local_step (hc : Control ψ a p) (i : Arc L) (hi : i ∈ arcs n T) :
    Safe ψ (a^(2*n)) ((4*a^2)^(2*n)*p)
      (fun f => (4*a^2)^(2*n)*action ψ (incident n i) f) (turn i.1 i.2) := by
  obtain ⟨u,hu,hv⟩ := (mem_filter.mp hi).2
  rw [← hv]
  exact (short i.1 u (fun w hw b => mem_product.mpr
    ⟨mem_around.mpr ⟨w,hw.trans hu,rfl⟩,mem_univ b⟩)).safe hc (by omega)

theorem around_walk (h : Close n x y) : ∃ k, Walk univ k y x ∧ 2*k ≤ 2*n := by
  obtain ⟨u,hu,hx⟩ := h.symm
  rw [← hx]
  exact ⟨_,short y u fun _ _ _ => mem_univ _,by omega⟩

theorem Chain.rel {X : Type} {R S : X → X → Prop} {u v : X} (h : Chain R n u v)
    (hs : ∀ i j, R i j → S i j) : Chain S n u v := by
  induction h with
  | stop => exact .stop _
  | put hr _ ih => exact .put (hs _ _ hr) ih

def Via (ψ : Wave (Site L)) (δ : ℝ) (T : Finset (Site L)) (n m : ℕ)
    (x y : Site L) (σ : Config (Site L)) :=
  Chain (fun i j => (i,j) ∈ arcs n T ∧
    (i = x ∨ δ < Shear.rate ψ σ i false) ∧ (j = y ∨ δ < Shear.rate ψ σ j false)) m x y

theorem Via.rev (h : Via ψ δ T n m x y σ) : Via ψ δ T n m y x σ := by
  unfold Via at h ⊢
  suffices ∀ (X : Type) (R S : X → X → Prop) (x y : X), (∀ i j, R i j → S j i) →
      Chain R m x y → Chain S m y x by
    apply this _ _ _ _ _ _ h
    intro i j hij
    obtain ⟨hi,hx,hy⟩ := hij
    obtain ⟨he,hc⟩ := mem_filter.mp hi
    obtain ⟨hu,hv⟩ := mem_product.mp he
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,hc.symm⟩,hy,hx⟩
  clear h
  intro X R S u v h h'
  induction h' with
  | stop => exact .stop _
  | put h' _ ih => exact ih.cat (.put (h _ _ h') (.stop (n:=0) _))

end XY.Square.SwapTail
