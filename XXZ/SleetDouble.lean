module

public import XXZ.SleetTwice

/-!
# Exponential comparison of two consecutive dyadic scales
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

theorem double_cost (hw : ∀ v, 0 ≤ w v) (hz : 0 ≤ Z) (ha : 0 ≤ a)
    (h : Tiling D R o) (hd : Reach w Z c ho a D R) :
    Cost w Z (c + Fintype.card I)
      (fun v => a * (|slideSq ho D R v - slideSq ho (2*D) (2*R) v| / 2)) := by
  have hm (x : ℕ) (i : Fin 2) : x*i.val ≤ x :=
    by fin_cases i <;> simp
  have hs (i : Facet.Grid 2 2 2) := slide_cost hw hz h
    (hd _ _ _ (hm D i.1) (hm R i.2.1) (hm R i.2.2))
  refine mixture hw hs ha fun v => ?_
  simp only [slideSq,twice_mild]
  exact dist_source (fun z => mild_bound v z) (fun _ _ => mild_bound v _)

end XY.Square.Sleet
