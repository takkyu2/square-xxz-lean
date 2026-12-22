module

public import XXZ.WeaveLevels

/-!
# Block coordinates, adjacency and the windows needed by the large-scale tests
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

def origin (m : ℕ) (x : Point) := loc 0 m x
def coord (m : ℕ) (z : Point × Point) := loc (origin m z.1) 1 z.2

structure Board (V : Point × Point → Finset (Site L)) (T : Finset (Site L)) (N m ℓ : ℕ) : Prop
    extends Plot V (beds N m) T (4*ℓ) (ℓ*ℓ) where
  view : ∀ (x) (d) (F : Finset (Point × Point)), F ⊆ beds N m →
    (∀ z ∈ F, Range d x z.1) → InView V F (d*m*ℓ)
  link : ∀ i ∈ beds N m, ∀ l ∈ beds N m, Adj 1 (coord m i) (coord m l) →
    ∀ x ∈ V i, ∀ y ∈ V l, Close (4*ℓ) x y

theorem InView.inc (h : InView U A w) (hw : w ≤ H) : InView U A H := by
  obtain ⟨o,ho⟩ := h
  refine ⟨o,fun i hi x hx => ?_⟩
  obtain ⟨v,hv,he⟩ := ho i hi x hx
  exact ⟨v,hv.trans (Nat.add_le_add_right hw _),he⟩

theorem Board.small (hp : Board V T N m ℓ) (hi : Tile.Grid N i) :
    InView V (bed m i) (m*ℓ) := by
  have hh := hp.view i 1 _ (block_sub hi m) (by
    intro z hz
    have := mem_singleton.mp (mem_product.mp hz).1
    rw [this]; simp [Range])
  rwa [one_mul] at hh

theorem Board.large (hp : Board V T N m ℓ) (hx : Tile.Grid N x) (hy : Tile.Grid N y)
    (he : Range (2^e) x y) (hd : d ≤ N) (hu : d ≤ 2^e) :
    InView V ((row N d x ×ˢ Tile.grid m) ∪ (row N d y ×ˢ Tile.grid m)) ((2*2^e)*m*ℓ) := by
  refine hp.view x _ _ (union_subset (row_sub hx hd _) (row_sub hy hd _)) ?_
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact (row_mem hx hd (mem_product.mp hi).1).2.inc (by omega)
  exact (he.add (row_mem hy hd (mem_product.mp hi).1).2).inc (by omega)

theorem Board.one (hp : Board V T N m ℓ) (ht : Sample ψ a r u w)
    (hr : 0 < r) (ha : 2*r ≤ a) (hk : 0 < k)
    (hx : Tile.Grid N x) (hy : Tile.Grid N y) (he : Range (2^e) x y) (hd : d ≤ N) (hu : d ≤ 2^e)
    (hsize : u*(k*2^h+4)^2 ≤ d*(m*m)*(ℓ*ℓ)) (hview : 2*2^e*m*ℓ ≤ w) :
    Sure ψ (loss a r k) (checked ψ V (row N d x ×ˢ Tile.grid m)
      (row N d y ×ˢ Tile.grid m) a r (k*2^h)) := by
  have hs (x) : u*(k*2^h+4)^2 ≤ (row N d x ×ˢ Tile.grid m).card*(ℓ*ℓ) := by
    rwa [card_product,row_size,grid_card]
  have hl : k ≤ k*2^h := Nat.le_mul_of_pos_right _ (by positivity)
  apply (hp.toPlot.sure ht (hk.trans_le hl) (row_sub hx hd m) (row_sub hy hd m) (hs x) (hs y)
    ?_).mono (loss_mono hr ha hl) (fun _ h => h)
  convert (hp.large hx hy he hd hu).inc hview using 1
  congr 2
  exact Subsingleton.elim ..

end XY.Square.Weave
