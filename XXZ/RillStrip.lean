module

public import XXZ.RillStrain

/-!
# Overlap of a horizontal strip with its translates on an arbitrary torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def strip (L H : ℕ) : Finset (Site L) :=
  univ ×ˢ (range H).image (Nat.cast : ℕ → Coord L)

def flag (G : Finset (Site L)) (x : Site L) : ℝ := if x ∈ G then 1 else 0

def mark (H : ℕ) (z : Coord L) : ℝ := if z.val < H then 1 else 0

theorem unique_cast (hL : H ≤ L) :
    Set.InjOn (Nat.cast : ℕ → Coord L) ↑(range H) := by
  intro i hi j hj h
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  simpa only [ZMod.val_natCast_of_lt (n:=L+3) (a:=i) (by omega),
    ZMod.val_natCast_of_lt (n:=L+3) (a:=j) (by omega)] using congrArg ZMod.val h

theorem flag_eq (hL : H ≤ L) (x : Site L) : flag (strip L H) x = mark H x.2 := by
  have he : x ∈ strip L H ↔ x.2.val < H := by
    simp only [strip,mem_product,mem_univ,true_and,mem_image,mem_range]
    constructor
    · rintro ⟨n,hn,he⟩
      rw [← he,ZMod.val_natCast_of_lt (by omega)]
      exact hn
    exact fun h => ⟨_,h,ZMod.natCast_zmod_val _⟩
  rw [flag,mark,if_congr he rfl rfl]

theorem strip_size (hL : H ≤ L) : (strip L H).card = (L+3)*H := by
  rw [strip,card_product,card_univ,card_image_of_injOn (unique_cast hL),card_range,ZMod.card]

theorem strip_pos (hL : H ≤ L) (hH : 0 < H) : (0:ℝ) < (strip L H).card := by
  rw [strip_size hL]; positivity

def overlap (G : Finset (Site L)) (x : Site L) := (∑ y ∈ G, flag G (y+x))/(G.card:ℝ)

def share (H : ℕ) (z : Coord L) := ∑ j ∈ range H, mark H ((j:Coord L)+z)

theorem overlap_eq (hL : H ≤ L) (x : Site L) :
    overlap (strip L H) x = share H x.2 / H := by
  rw [overlap,strip_size hL]
  simp only [flag_eq hL]
  rw [strip,sum_product]
  simp only [sum_image (unique_cast hL),Prod.snd_add,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,Nat.cast_mul]
  rw [mul_div_mul_left _ _ (by positivity)]
  rfl

end XY.Square.Rill
