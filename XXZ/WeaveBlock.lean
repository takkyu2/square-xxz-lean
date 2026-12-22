module

public import XXZ.WeaveTest

/-!
# Small blocks and the two distinguished endpoints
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

abbrev bed (m : ℕ) (i : Point) := ({i} : Finset Point) ×ˢ Tile.grid m
abbrev beds (N m : ℕ) := Tile.grid N ×ˢ Tile.grid m

theorem block_card (m : ℕ) (i : Point) : (bed m i).card = m*m := by simp [bed]

theorem block_sub (hi : Tile.Grid N i) (m : ℕ) : bed m i ⊆ beds N m :=
  product_subset_product (singleton_subset_iff.mpr (mem_grid.mpr hi)) Subset.rfl

theorem Plot.base (hp : Plot U A T n s) (h : Scene ψ j T D c n σ) (ha : 0 < a) (hk : 0 < k)
    (hF : F ⊆ A) (he : checked ψ U F G a r k σ) (hG : G ⊆ A) :
    Span (mark ψ j D σ U) (fee a c k) F G := by
  by_cases hd : Disjoint F G
  · exact hp.span h ha hk hF hG hd (Remain.refl ..) (Remain.refl ..) he
  exact same (fun _ _ => value_pos h.floor.le) hF (fee_ge ha h.price k) hd

def Strip (g : Point × Point → ℝ) (t : ℝ) (i : Point) (X : Finset Point) :=
  ∀ l ∈ X, ∀ y ∈ X, g (i,l) ≤ t*g (i,y)

theorem Plot.edge (hp : Plot V (beds N m) T n s) (h : Scene ψ j T D c n σ) (ha : 0 < a)
    (hk : 0 < k) (hi : Tile.Grid N i) (he : tested ψ V (bed m i) 1 a r k σ) :
    Strip (mark ψ j D σ V) (fee a c k) i (Tile.grid m) := by
  have hj {l} (hl : l ∈ Tile.grid m) : {(i,l)} ∈ (bed m i).powersetCard 1 :=
    mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (mem_product.mpr ⟨mem_singleton_self _,hl⟩),
      card_singleton _⟩
  intro l hl y hy
  have hd := hp.base h ha hk ((mem_powersetCard.mp (hj hl)).1.trans (block_sub hi m))
    (he _ (hj hl) _ (hj hy)) ((mem_powersetCard.mp (hj hy)).1.trans (block_sub hi m))
  simpa only [Span,mem_singleton,exists_eq_left] using hd

theorem Plot.reduce (hp : Plot V (beds N m) T n s) (h : Scene ψ j T D c n σ) (ha : 0 < a)
    (hk : 0 < k) (hi : Tile.Grid N i) (hb : b ≤ m*m) (he : tested ψ V (bed m i) b a r k σ) :
    ∃ X ⊆ Tile.grid m, m*m ≤ X.card+2*b ∧ Strip (mark ψ j D σ V) (fee a c k) i X := by
  have hs : ∀ B ∈ (bed m i).powersetCard b, ∀ C ∈ (bed m i).powersetCard b,
      Span (mark ψ j D σ V) (fee a c k) B C := by
    intro B hB C hC
    exact hp.base h ha hk ((mem_powersetCard.mp hB).1.trans (block_sub hi m)) (he _ hB _ hC)
      ((mem_powersetCard.mp hC).1.trans (block_sub hi m))
  obtain ⟨U,hU,hu,hh⟩ := narrow (by rw [block_card]; exact hb)
    (zero_le_one.trans (fee_ge ha h.price _)) hs
  let X := U.image Prod.snd
  have ht (z : Point × Point) (hz : z ∈ U) : z.1 = i ∧ z.2 ∈ Tile.grid m := by
    simpa only [bed,mem_product,mem_singleton] using hU hz
  have h₁ (l) (hl : l ∈ X) : (i,l) ∈ U := by
    obtain ⟨⟨j,l⟩,hj,rfl⟩ := mem_image.mp hl
    exact ((show j = i from (ht _ hj).1) ▸ hj)
  have h₂ : X.card = U.card := card_image_of_injOn (fun z hz w hw e =>
    Prod.ext ((ht z hz).1.trans (ht w hw).1.symm) e)
  rw [block_card] at hu
  exact ⟨X,fun l hl => (ht _ (h₁ l hl)).2,by rwa [h₂],fun l hl y hy => hh _ (h₁ l hl) _ (h₁ y hy)⟩

end XY.Square.Weave
