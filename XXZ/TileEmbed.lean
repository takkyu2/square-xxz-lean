module

public import XXZ.TileTransfer

/-!
# Project rectangular samples and ordinary lattice walks to an unrestricted torus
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

def cell (x : Point) : Cell := (x.1,x.2)
def atSite (L : ℕ) (x : Point) := project L (cell x)
def patch (L w : ℕ) := (grid w).image (atSite L)
def apartAt (d : ℕ) (x y : Point) :=
  x.1+d ≤ y.1 ∨ y.1+d ≤ x.1 ∨ x.2+d ≤ y.2 ∨ y.2+d ≤ x.2

theorem different (h : apartAt d x y) (hd : 0 < d) : x ≠ y := by
  rintro rfl
  unfold apartAt at h
  omega

theorem at_inj (hw : w ≤ L) (hx : Grid w x) (hy : Grid w y)
    (he : atSite L x = atSite L y) : x = y := by
  have hc (a b : ℕ) (ha : a < w) (hb : b < w) (he : ((a:ℤ) : Coord L) = (b:ℤ)) :
      a = b := by
    have hz : ((a-b : ℤ) : Coord L) = 0 := by rw [Int.cast_sub,he,sub_self]
    have h₀ := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      (by rw [Int.natAbs_natCast]; omega)
    omega
  exact Prod.ext (hc _ _ hx.1 hy.1 (congrArg Prod.fst he))
    (hc _ _ hx.2 hy.2 (congrArg Prod.snd he))

theorem patch_card (L w : ℕ) : (patch L w).card ≤ w*w :=
  card_image_le.trans_eq (grid_card w)

theorem patch_mem (hx : Grid w x) : atSite L x ∈ patch L w :=
  mem_image.mpr ⟨x,mem_grid.mpr hx,rfl⟩

theorem within_cell (hx : Inside w (loc 0 w i) x) (hy : Inside w (loc 0 w u) y)
    (hi : Adj 1 i u) : Close (4*w) (atSite L x) (atSite L y) := by
  refine ⟨cell y - cell x,?_,by rw [atSite,← project_add,add_sub_cancel,atSite]⟩
  simp only [Inside,loc,Prod.fst_zero,Prod.snd_zero,zero_add] at hx hy
  simp only [count,cell,Prod.fst_sub,Prod.snd_sub]
  rcases hi with ⟨h,h'|h'|h'⟩|⟨h,h'|h'|h'⟩ <;>
    simp only [← h,← h',Nat.mul_add,Nat.mul_one] at hx hy <;> omega

theorem between (hx : Inside w (loc 0 w i) x) (hy : Inside w (loc 0 w u) y)
    (hi : Far d i u) : apartAt (w*d) x y := by
  have aux (a b : ℕ) (h : a+d < b) : w*a+w*d+w ≤ w*b := by
    simpa only [Nat.mul_succ,Nat.mul_add] using Nat.mul_le_mul_left w h
  simp only [Inside,loc,Prod.fst_zero,Prod.snd_zero,zero_add] at hx hy
  unfold apartAt
  rcases hi with h|h|h|h <;> have := aux _ _ h <;> omega

theorem patch_inside (h : Grid (w*k) x) (hw : 0 < w) :
    ∃ i, Grid k i ∧ Inside w (loc 0 w i) x :=
  (inside_zero.mpr h).sub hw

theorem patch_lift (h : Inside w (loc 0 w i) x) (hi : Grid k i) : Grid (w*k) x :=
  inside_zero.mp (h.lift hi)

end XY.Square.Tile
