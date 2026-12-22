module

public import XXZ.SleetSnap

/-!
# The temporal path from a single layer to any other layer in a prism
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

variable {D : ℕ}

theorem prefix_diff (ho : 2 ∣ L+3) (v : Film L N) (z : Mark L N) (k : Fin D) :
    uniform (fun i : Fin D => if i.val < k.val then
        diff ho (tick L N) v (z+i.val • tick L N) else 0) =
      diff ho (k.val • tick L N) v z / D := by
  let f (i : ℕ) := diff ho (tick L N) v (z+i • tick L N)
  have hh : (range D).filter (fun i => i < k.val) = range k.val := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [uniform,Fintype.card_fin,← slide ho v _ z k.val,
    Fin.sum_univ_eq_sum_range (fun i => if i < k.val then f i else 0),
    Fin.sum_univ_eq_sum_range f,← sum_filter,hh]

theorem short_diff (ho : 2 ∣ L+3) (v : Film L N) (z : Mark L N) (R : ℕ) (k : Fin D) :
    uniform (fun j : Facet.Grid D R R => if j.1.val < k.val then
        diff ho (tick L N) v (z+span L N j) else 0) =
      (instant ho R v z - instant ho R v (z+k.val • tick L N)) / D := by
  rw [take_product,uniform_outer,instant,instant,← uniform_sub,div_mean]
  apply congrArg uniform
  funext j
  simp only [flat_time,← add_assoc,add_right_comm z (_ • tick L N) (flat L N j)]
  rw [prefix_diff]
  rfl

end XY.Square.Sleet
