module

public import XXZ.WeaveEmbed

/-!
# Translating the tests on a grid into the common origin convention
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

theorem coord_view (x y : Point) (h : Range d x y) (hi : Tile.Grid m i) (hl : Tile.Grid ℓ l) :
    Cloud.Inside (d*m*ℓ) (-atSite L (origin ℓ (origin m x)) + atSite L (coord ℓ (coord m (y,i),l))) := by
  have aux (x y i l : ℕ) (h₁ : x < y+d) (h₂ : y < x+d) (hi : i < m) (hl : l < ℓ) :
      ((↑(ℓ*(m*y+i)+l) : ℤ) - (↑(ℓ*(m*x)):ℤ)).natAbs ≤ d*m*ℓ+2 := by
    have ht := Nat.mul_le_mul_left m h₁
    have hu := Nat.mul_le_mul_left m h₂
    rw [Nat.mul_succ,Nat.mul_add] at ht hu
    have ha := Nat.mul_le_mul_left ℓ (show m*x ≤ m*y+i+m*d by omega)
    have hb := Nat.mul_le_mul_left ℓ (show m*y+i+1 ≤ m*x+m*d by omega)
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm m d,Nat.mul_comm ℓ (d*m)] at ha hb
    rw [Nat.mul_add ℓ]
    omega
  refine ⟨Tile.cell (coord ℓ (coord m (y,i),l))-Tile.cell (origin ℓ (origin m x)),?_,?_⟩
  · simp only [Tile.cell,coord,origin,loc,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_zero,Prod.snd_zero,zero_add,one_mul]
    exact max_le (aux _ _ _ _ h.1 h.2.1 hi.1 hl.1) (aux _ _ _ _ h.2.2.1 h.2.2.2 hi.2 hl.2)
  rw [neg_add_eq_sub,sub_eq_iff_eq_add,atSite,atSite,← project_add,sub_add_cancel]

theorem site_eq (hL : ℓ*(m*N) ≤ L) {z v : Point × Point}
    (hz : z ∈ beds N m) (hv : v ∈ beds N m) (hi : Tile.Grid ℓ i) (hl : Tile.Grid ℓ l)
    (he : atSite L (coord ℓ (coord m z,i)) = atSite L (coord ℓ (coord m v,l))) :
    z = v ∧ i = l := by
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  obtain ⟨hv₁,hv₂⟩ := mem_product.mp hv
  have h₁ := coord_grid (mem_grid.mp hz₁) (mem_grid.mp hz₂)
  have h₂ := coord_grid (mem_grid.mp hv₁) (mem_grid.mp hv₂)
  obtain ⟨hu,hw⟩ := coord_inj hi hl (at_inj hL (coord_grid h₁ hi) (coord_grid h₂ hl) he)
  obtain ⟨h₃,h₄⟩ := coord_inj (mem_grid.mp hz₂) (mem_grid.mp hv₂) hu
  exact ⟨Prod.ext h₃ h₄,hw⟩

theorem board (hL : ℓ*(m*N) ≤ L) :
    Board (tiles L m ℓ) (Tile.patch L (ℓ*(m*N))) N m ℓ := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,fun z _ v _ => tiles_link L m ℓ z v⟩
  · intro z hz y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hv⟩ := mem_product.mp hz
    exact patch_mem (coord_grid (coord_grid (mem_grid.mp hx) (mem_grid.mp hv)) (mem_grid.mp hi))
  · intro z hz
    rw [tiles,card_image_of_injOn,grid_card]
    exact fun i hi l hl he => (site_eq hL hz hz (mem_grid.mp hi) (mem_grid.mp hl) he).2
  · intro z hz v hv hn
    rw [disjoint_left]
    intro y hy hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,he⟩ := mem_image.mp hw
    exact hn (site_eq hL hz hv (mem_grid.mp hi) (mem_grid.mp hl) he.symm).1
  · exact fun z _ => tiles_link L m ℓ z z (Or.inl ⟨rfl,Or.inl rfl⟩)
  intro x d F hF he
  refine ⟨-atSite L (origin ℓ (origin m x)),?_⟩
  intro z hz y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact coord_view x z.1 (he z hz) (mem_grid.mp (mem_product.mp (hF hz)).2) (mem_grid.mp hi)

end XY.Square.Weave
