module

public import XXZ.ThreePoint
public import XXZ.NearDecay

/-!
# Punctured dyadic windows and the physical distance between their sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

open XY.Square.Tile

def edge (n : ℕ) := 2^(32*n)
def pad (n : ℕ) := 2^(50*n)
def block (L n : ℕ) := (Tile.patch L (edge n)).erase 0

theorem edge_pos (n) : 0 < edge n := by unfold edge; positivity

theorem smaller (h : n ≤ m) : edge n ≤ edge m :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem fit (n : ℕ) : edge n ≤ pad n :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem pad_mono (h : n ≤ m) : pad n ≤ pad m :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem origin (L w : ℕ) (hw : 0 < w) : (0 : Site L) ∈ Tile.patch L w := by
  have hh : Tile.Grid w 0 := ⟨hw,hw⟩
  simpa only [atSite,show cell 0 = 0 by ext <;> simp [cell],project_zero] using patch_mem (L:=L) hh

theorem contained (L : ℕ) (h : n ≤ m) : block L n ⊆ Tile.patch L (edge m) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_erase.mp hz).2
  rw [mem_grid] at hx
  exact patch_mem ⟨hx.1.trans_le (smaller h),hx.2.trans_le (smaller h)⟩

theorem block_card (h : edge n ≤ L) :
    (block L n).card+1 = 2^(64*n) := by
  have he : (Tile.patch L (edge n)).card = edge n*edge n := by
    apply (card_image_of_injOn (s:=Tile.grid (edge n)) _).trans (grid_card _)
    exact fun _ hx _ hy he => at_inj h (mem_grid.mp hx) (mem_grid.mp hy) he
  rw [block,card_erase_add_one (origin L _ (edge_pos n)),he,edge,← pow_add]
  congr 1
  omega

theorem size (hn : 0 < n) (h : edge n ≤ L) :
    2^(63*n) ≤ (block L n).card := by
  have hh := block_card h
  have he : 2^(63*n+1) ≤ 2^(64*n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at he
  omega

theorem near (L : ℕ) (h : ¬apartAt n x y) :
    atSite L y ∈ SwapTail.around (2*n) (atSite L x) := by
  apply SwapTail.mem_around.mpr
  refine ⟨cell y-cell x,?_,by rw [atSite,← project_add,add_sub_cancel,atSite]⟩
  simp only [SwapTail.count,cell,Prod.fst_sub,Prod.snd_sub]
  unfold apartAt at h
  omega

theorem off_grid (hw : 2*n ≤ L) (hx : Tile.Grid n x) (hy : Tile.Grid n y)
    (ha : apartAt j x y) : Near.Far (atSite L y) j (atSite L x) := by
  intro z he
  by_contra! hz
  rw [Prod.norm_def,Int.norm_eq_abs,Int.norm_eq_abs] at hz
  have h₁ := abs_lt.mp (max_lt_iff.mp hz).1
  have h₂ := abs_lt.mp (max_lt_iff.mp hz).2
  norm_cast at h₁ h₂
  have aux (a b : ℕ) (hua : a < n) (hub : b < n) (v : ℤ)
      (hv : -(j:ℤ) < v ∧ v < j) (he : ((a:ℤ) : Coord L) + (v:Coord L) = (b:ℤ)) :
      (a:ℤ)+v=b := by
    have hj : j ≤ n := by unfold Tile.Grid at hx hy; unfold apartAt at ha; omega
    have hh : (((a:ℤ)+v-b:ℤ):Coord L) = 0 := by rw [Int.cast_sub,Int.cast_add,he,sub_self]
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh) (by rw [Int.natAbs_natCast]; omega))
  have h₃ := aux _ _ hx.1 hy.1 _ h₁ (congrArg Prod.fst he)
  have h₄ := aux _ _ hx.2 hy.2 _ h₂ (congrArg Prod.snd he)
  unfold apartAt at ha
  omega

end XY.Square.Bootstrap
