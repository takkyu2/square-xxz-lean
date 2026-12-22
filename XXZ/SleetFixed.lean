module

public import XXZ.SleetZoom

/-!
# Comparison of a fixed tiling to all its translates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {D : ℕ} {o : I → Mark L N} {w : Film L N → ℝ} [NeZero D] [NeZero R]

theorem pin_cost (hw : ∀ v, 0 ≤ w v) (hz : 0 ≤ Z) (ha : 0 ≤ a)
    (h : Tiling D R o) (hd : Reach w Z c ho a D R) :
    Cost w Z (c + Fintype.card I)
      (fun v => a * (|pinSq ho D R o v - slideSq ho D R v| / 2)) := by
  have hs (j : Facet.Grid D R R) := throughout hw hz h
    (hd j.1.val j.2.1.val j.2.2.val j.1.isLt.le j.2.1.isLt.le j.2.2.isLt.le) 0
  refine mixture hw hs ha fun v => ?_
  rw [slideSq,h.mean]
  simp only [pinSq,spread,changeAt,add_zero]
  exact dist_target (fun i => mild_bound v (o i)) (fun _ _ => mild_bound v _)

end XY.Square.Sleet
