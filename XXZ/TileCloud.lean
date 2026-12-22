module

public import XXZ.TileEmbed
public import XXZ.TileBudget

/-!
# Regular samples lying in each square of the mesh
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}

  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}
  {d l w R : ℕ} {C : ℝ}

def tap (d n : ℕ) (i : Point) (j : ℕ) : Point := (d*n*i.1+d*j,d*n*i.2)
def cloud (L d n : ℕ) (i : Point) :=
  (range n).image (fun j => atSite L (tap d n i j))

theorem tap_inside (hd : 0 < d) (hj : j < n) :
    Inside (d*n) (loc 0 (d*n) i) (tap d n i j) := by
  have h := Nat.mul_lt_mul_of_pos_left hj hd
  simp only [Inside,loc,tap,Prod.fst_zero,Prod.snd_zero,zero_add]
  omega

theorem cloud_inside (hd : 0 < d) {z : Site L} (hz : z ∈ cloud L d n i) :
    ∃ x, Inside (d*n) (loc 0 (d*n) i) x ∧ z = atSite L x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact ⟨_,tap_inside hd (mem_range.mp hj),rfl⟩

theorem cloud_mesh (L n k : ℕ) (hd : 0 < d) :
    Mesh (cloud L d n) (Grid k) (patch L (d*n*k)) (4*(d*n)) := by
  constructor
  · intro i hi z hz
    obtain ⟨x,hx,rfl⟩ := cloud_inside hd hz
    exact patch_mem (patch_lift hx hi)
  · intro i u h z hz a ha
    obtain ⟨x,hx,rfl⟩ := cloud_inside hd hz
    obtain ⟨y,hy,rfl⟩ := cloud_inside hd ha
    exact within_cell hx hy h.2.2

theorem cloud_end (L : ℕ) (hd : 0 < d) (hn : 0 < n) (hx : Grid (d*n*k) x) :
    ∃ i, Inside k 0 i ∧ EndAt (cloud L d n) (patch L (d*n*k)) (4*(d*n)) i (atSite L x) := by
  obtain ⟨i,hi,hu⟩ := patch_inside hx (Nat.mul_pos hd hn)
  refine ⟨i,inside_zero.mpr hi,patch_mem hx,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := cloud_inside hd hz
  exact within_cell hu hy (Or.inl ⟨rfl,Or.inl rfl⟩)

theorem tap_apart (d n : ℕ) (i : Point) (hj : j ≠ k) :
    apartAt d (tap d n i j) (tap d n i k) := by
  have aux (a b : ℕ) (h : a < b) : d*a + d ≤ d*b := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d h
  simp only [apartAt,tap]
  rcases lt_or_gt_of_ne hj with he|he <;> have := aux _ _ he <;> omega

theorem cloud_card (hd : 0 < d) (hw : d*n*k ≤ L) (hi : Grid k i) :
    (cloud L d n i).card = n := by
  rw [cloud,card_image_of_injOn,card_range]
  intro a ha b hb he
  exact of_not_not fun h => different (tap_apart d n i h) hd
    (at_inj hw (patch_lift (tap_inside hd (mem_range.mp ha)) hi)
      (patch_lift (tap_inside hd (mem_range.mp hb)) hi) he)

end XY.Square.Tile
