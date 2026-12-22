module

public import XXZ.RegionPass

/-!
# All sites changing together have the same component indicator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Region

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p : Layout L N}

variable {D A : Finset p.Blocks}

theorem move_support (hv : Crown.Valid u v) (i : Fin N) :
    v i = v (i+1) ∨ ∃ e : Edge L, Quiet e (v i) (v (i+1)) := by
  have h := hv i
  cases he : u i with
  | none => rw [he,Paired] at h; exact Or.inl h
  | some m =>
    rcases m with ⟨e,b⟩
    rw [he,Paired] at h
    cases b
    · exact Or.inl h.2.2
    exact Or.inr ⟨e,h.2.2⟩

theorem support_same (ha : Tracks.Piece (move p) D A) (hs : StillOut p D v)
    (hv : Crown.Valid u v) (i : Fin N)
    {x y : Site L} (hx : v i x ≠ v (i+1) x) (hy : v i y ≠ v (i+1) y) :
    take A (zone p i x) = take A (zone p i y) := by
  have h₁ := not_not.mp (mt (hs i x) hx)
  have h₂ := not_not.mp (mt (hs i y) hy)
  rcases move_support hv i with h|⟨e,h⟩
  · exact (hx (congrFun h x)).elim
  rcases not_not.mp (mt (h x) hx) with rfl|rfl <;>
    rcases not_not.mp (mt (h y) hy) with rfl|rfl
  · rfl
  · exact fixed_take ha h₁ h₂ _ (zone_edge p i e)
  · exact (fixed_take ha h₂ h₁ _ (zone_edge p i e)).symm
  rfl

end XY.Square.Region
