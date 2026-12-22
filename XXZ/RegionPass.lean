module

public import XXZ.RegionPath

/-!
# A boundary identity that includes records at the time cut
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

theorem both_next (ha : Tracks.Piece (move p) D A) (i : Fin N) (x : Site L)
    (hx : zone p i x ∈ D) :
    take A (zone p (i+1) x) = take A (zone p i x) * take A (zone p (i+1) x) := by
  by_cases hy : zone p (i+1) x ∈ D
  · rw [fixed_time ha i x hx hy]; unfold take; split <;> norm_num
  simp [take,mt (@ha.1 _) hy]

def atTime (p : Layout L N) (i : Fin N) (b : p.Blocks) : p.Blocks :=
  (index p.t i,b.2)

theorem crossing (ha : Tracks.Piece (move p) D A) (h : UniformOut p D v)
    (hs : StillOut p D v) (he : Even p.x.width) (i : Fin N) :
    (∑ x, take A (zone p i x)*point ho v (i+1) x) = sector ho p v (i+1) (take A) := by
  have hh := h.remove (ho:=ho) he (i+1) (χ:=fun b => take A (atTime p i b))
    (ψ:=fun b => take A (atTime p i b)*take A b) (both ha i)
  have hq := h.advance (ho:=ho) hs he i (χ:=fun b => take A (atTime p (i+1) b))
    (ψ:=fun b => take A b*take A (atTime p (i+1) b)) (both_next ha i)
  exact hh.trans hq.symm

end XY.Square.Region
