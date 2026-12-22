module

public import XXZ.RegionErase

/-!
# Membership along a face of a connected exceptional component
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

def take (A : Finset p.Blocks) (z : p.Blocks) : ℝ := if z ∈ A then 1 else 0

theorem fixed_take (ha : Tracks.Piece (move p) D A) {x y : p.Blocks} (hx : x ∈ D) (hy : y ∈ D)
    (a : Dir) (he : y = x ∨ y = x + arrow p a) : take A x = take A y := by
  rcases he with he|he
  · rw [he]
  subst y
  have hxy : x ∈ A ↔ x+arrow p a ∈ A := by
    constructor
    · exact fun hv => ha.2.2 x hv (a,true) hy
    intro hv
    have h := ha.2.2 _ hv (a,false) (by simpa [move] using hx)
    simpa [move] using h
  simp only [take,hxy]

theorem fixed_time (ha : Tracks.Piece (move p) D A) (i : Fin N) (x : Site L)
    (hx : zone p i x ∈ D) (hy : zone p (i+1) x ∈ D) :
    take A (zone p i x) = take A (zone p (i+1) x) := fixed_take ha hx hy _ (zone_time p i x)

theorem both (ha : Tracks.Piece (move p) D A) (i : Fin N) (x : Site L)
    (hy : zone p (i+1) x ∈ D) :
    take A (zone p i x) = take A (zone p i x) * take A (zone p (i+1) x) := by
  by_cases hx : zone p i x ∈ D
  · rw [fixed_time ha i x hx hy]; unfold take; split <;> norm_num
  simp [take,mt (@ha.1 _) hx]

end XY.Square.Region
