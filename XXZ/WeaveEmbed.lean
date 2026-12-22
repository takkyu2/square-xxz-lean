module

public import XXZ.WeaveRoute

/-!
# Exact coordinates for cells and sites on rectangles smaller than the torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}

def tiles (L m ℓ : ℕ) (z : Point × Point) :=
  (Tile.grid ℓ).image fun i => atSite L (coord ℓ (coord m z,i))

theorem coord_grid (hx : Tile.Grid N x) (hi : Tile.Grid m i) : Tile.Grid (m*N) (coord m (x,i)) := by
  apply patch_lift (i:=x) _ hx
  simp only [Inside,loc,coord,origin,one_mul,Prod.fst_zero,Prod.snd_zero,zero_add]
  unfold Tile.Grid at hi
  omega

theorem coord_inj (hi : Tile.Grid m i) (hl : Tile.Grid m l) (h : coord m (x,i) = coord m (y,l)) :
    x = y ∧ i = l := by
  have unique (u v i l : ℕ) (hi : i < m) (hl : l < m) (he : m*u+i = m*v+l) : u = v ∧ i = l := by
    rcases lt_trichotomy u v with h|h|h
    · have ht := Nat.mul_le_mul_left m h
      rw [Nat.mul_succ] at ht
      omega
    · subst u; omega
    have ht := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at ht
    omega
  simp only [coord,origin,loc,Prod.fst_zero,Prod.snd_zero,zero_add,one_mul,Prod.mk.injEq] at h
  obtain ⟨a,b⟩ := unique _ _ _ _ hi.1 hl.1 h.1
  obtain ⟨c,d⟩ := unique _ _ _ _ hi.2 hl.2 h.2
  exact ⟨Prod.ext a c,Prod.ext b d⟩

theorem coord_surj (hm : 0 < m) (hx : Tile.Grid (m*N) x) :
    ∃ y i, Tile.Grid N y ∧ Tile.Grid m i ∧ coord m (y,i) = x := by
  obtain ⟨y,hy,he⟩ := patch_inside hx hm
  refine ⟨y,(x.1-m*y.1,x.2-m*y.2),hy,?_⟩
  simp only [Inside,loc,coord,origin,Tile.Grid,Prod.fst_zero,Prod.snd_zero,zero_add,one_mul] at he ⊢
  exact ⟨⟨by omega,by omega⟩,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

theorem tiles_cover (hm : 0 < m) (hl : 0 < ℓ) (hj : j ∈ Tile.patch L (ℓ*(m*N))) :
    ∃ x i, Tile.Grid N x ∧ Tile.Grid m i ∧ j ∈ tiles L m ℓ (x,i) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨z,l,hz,he,rfl⟩ := coord_surj hl (mem_grid.mp hy)
  obtain ⟨x,i,hx,hi,rfl⟩ := coord_surj hm hz
  exact ⟨x,i,hx,hi,mem_image.mpr ⟨l,mem_grid.mpr he,rfl⟩⟩

theorem small_cell (x : Point) (hi : Tile.Grid ℓ i) :
    Inside ℓ (loc 0 ℓ x) (coord ℓ (x,i)) := by
  simp only [Inside,loc,coord,origin,one_mul,Prod.fst_zero,Prod.snd_zero,zero_add]
  unfold Tile.Grid at hi
  omega

theorem tiles_link (L m ℓ : ℕ) (z v) (h : Adj 1 (coord m z) (coord m v)) :
    ∀ x ∈ tiles L m ℓ z, ∀ y ∈ tiles L m ℓ v, Close (4*ℓ) x y := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  exact within_cell (small_cell _ (mem_grid.mp hi)) (small_cell _ (mem_grid.mp hl)) h

end XY.Square.Weave
