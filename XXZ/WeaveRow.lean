module

public import XXZ.WeaveTrim

/-!
# Overlapping horizontal sets at arbitrary scales inside the observation grid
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

def Range (u : ℕ) (x y : Point) :=
  x.1 < y.1+u ∧ y.1 < x.1+u ∧ x.2 < y.2+u ∧ y.2 < x.2+u

theorem Range.symm (h : Range u x y) : Range u y x :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Range.eq (h : Range 1 x y) : x = y := by unfold Range at h; ext <;> omega

theorem Range.add (h : Range u x y) (g : Range d y i) : Range (u+d) x i := by
  unfold Range at *; omega

theorem Range.inc (h : Range d x y) (hd : d ≤ u) : Range u x y := by unfold Range at *; omega

theorem Range.of_grid (hx : Tile.Grid N x) (hy : Tile.Grid N y) : Range N x y := by
  unfold Range; unfold Tile.Grid at *; omega

def row (N d : ℕ) (x : Point) :=
  (Finset.range d).image fun t => (min x.1 (N-d)+t,x.2)

theorem row_size (N d : ℕ) (x : Point) : (row N d x).card = d := by
  rw [row,card_image_of_injective _ (by intro i j e; exact Nat.add_left_cancel (congrArg Prod.fst e)),
    card_range]

theorem row_mem (hx : Tile.Grid N x) (hd : d ≤ N) (hi : i ∈ row N d x) :
    Tile.Grid N i ∧ Range d x i := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  simp only [mem_range,Range,Tile.Grid] at *
  omega

theorem row_sub (hx : Tile.Grid N x) (hd : d ≤ N) (m : ℕ) :
    row N d x ×ˢ Tile.grid m ⊆ beds N m :=
  product_subset_product (fun _ hi => mem_grid.mpr (row_mem hx hd hi).1) Subset.rfl

def cut (X : Finset Point) (m : ℕ) (R : Point → Finset Point) :=
  (X ×ˢ Tile.grid m).filter fun z => z.2 ∈ R z.1

theorem Trim.mem (hr : Trim N m b R) (hX : X ⊆ Tile.grid N) {z : Point × Point} :
    z ∈ cut X m R ↔ z.1 ∈ X ∧ z.2 ∈ R z.1 := by
  rw [cut,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hr.sub _ (mem_grid.mp (hX h.1)) h.2⟩,h.2⟩⟩

theorem Trim.remain (hr : Trim N m b R) (hX : X ⊆ Tile.grid N) (hb : 4*(b:ℝ) ≤ r^2*(m*m:ℝ)) :
    Remain r (X ×ˢ Tile.grid m) (cut X m R) := by
  have h₀ : (cut X m R).card = ∑ i ∈ X, (R i).card := by
    rw [cut,Finset.card_filter,Finset.sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hr.sub i (mem_grid.mp (hX hi)) h)
  have h₁ : X.card*(m*m) ≤ (cut X m R).card + X.card*(2*b) := by
    have hc (k : ℕ) : X.card*k = ∑ _i ∈ X, k := by simp
    rw [h₀,hc (m*m),hc (2*b),← Finset.sum_add_distrib]
    exact sum_le_sum fun i hi => hr.size _ (mem_grid.mp (hX hi))
  rw [← grid_card m,← card_product] at h₁
  have h₂ : ((X ×ˢ Tile.grid m).card:ℝ) ≤ (cut X m R).card + X.card*(2*(b:ℝ)) := by exact_mod_cast h₁
  refine ⟨filter_subset ..,?_⟩
  rw [card_product,grid_card,Nat.cast_mul,Nat.cast_mul] at h₂ ⊢
  linarith only [h₂,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) X.card)]

end XY.Square.Weave
