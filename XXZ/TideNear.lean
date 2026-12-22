module

public import XXZ.TideSlots

/-!
# Distance at most one cell width implies adjacent cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem positive_shift (p : Facet.Partition N) (x : Fin N) (a : ℤ)
    (ha : 0 ≤ a) (hh : a ≤ p.width) : Region.near (index p x) (index p (slide x a)) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (slot p.size).surjective x
  rw [index_eq,← slide_slot p i j,slide_add]
  by_cases he : (j.val:ℤ)+a < p.width
  · let k : Fin p.width := ⟨((j.val:ℤ)+a).toNat,by omega⟩
    have hx : (j.val:ℤ)+a = k.val := by unfold k; simp; omega
    left
    rw [hx,slide_slot,index_eq]
  let k : Fin p.width := ⟨((j.val:ℤ)+a-p.width).toNat,by omega⟩
  have hx : (j.val:ℤ)+a = (p.width:ℤ)+k.val := by unfold k; simp; omega
  right; left
  rw [hx,← slide_add,slide_pin,slide_slot,index_eq]

theorem near_shift (p : Facet.Partition N) {x y : Fin N} {a : ℤ}
    (h : slide x a = y) (ha : |a| ≤ p.width) : Region.near (index p x) (index p y) := by
  rw [abs_le] at ha
  rcases le_total 0 a with hh|hh
  · rw [← h]
    exact positive_shift p _ _ hh (by omega)
  have hx := positive_shift p y (-a) (by omega) (by omega)
  rw [slide_back h] at hx
  unfold Region.near at *
  tauto

end XY.Square.Tide
