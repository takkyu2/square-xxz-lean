module

public import XXZ.BrookCell

/-!
# Shifting a coordinate to a corner of its current block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def onEdge (i j : Fin N) := i = j ∨ i+1 = j

def residue (q : Facet.Partition N) (i : Fin N) := ((slot q.size).symm i).2.val

theorem before (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width)
    (k : ℕ) (h : j.val+k < q.width) :
    Region.index q (slot q.size (i,j) + k • (1:Fin N)) = i := by
  have hh : slot q.size (i,j) + k • (1:Fin N) = slot q.size (i,⟨j.val+k,h⟩) := by
    rw [← slot_offset q.size i j,add_assoc,← add_nsmul]
    exact slot_offset q.size i ⟨j.val+k,h⟩
  rw [hh,index_eq]

theorem beyond (q : Facet.Partition N) (i : Fin q.count) (j : Fin q.width)
    (k : ℕ) (h : q.width ≤ j.val+k) (hs : k ≤ q.width) :
    Region.index q (slot q.size (i,j) + k • (1:Fin N)) = i+1 := by
  have hh : slot q.size (i,j) + k • (1:Fin N) =
      slot q.size (i+1,⟨j.val+k-q.width,by omega⟩) := by
    rw [← slot_offset q.size i j,add_assoc,← add_nsmul,← slot_offset q.size (i+1) _,
      ← slot_add,pin_one,add_assoc,← add_nsmul,Nat.add_sub_of_le h]
  rw [hh,index_eq]

theorem corner (q : Facet.Partition N) (i : Fin N) (k : ℕ) (hk : k ≤ q.width) :
    onEdge (Region.index q i) (Region.index q (i + k • (1:Fin N))) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot q.size).surjective i
  rw [index_eq]
  rcases lt_or_ge (b.val+k) q.width with h|h
  · exact .inl (before q a b k h).symm
  exact .inr (beyond q a b k h hk).symm

end XY.Square.Dike
