module

public import XXZ.PinBoundary

/-!
# Total energy bound for a square replacement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {u w : Table (Site L)}

def part (p : Parameters) (u : Table (Site L)) (d : Bool) :=
  ∑ x, toll p u x (x + project L (step d))

theorem part_total (p : Parameters) (u : Table (Site L)) :
    ∑ d, part p u d = total p.1 p.2.1 p.2.2 L u := by
  unfold part toll total XY.total countPairs
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool]
  ring

theorem change_part (p : Parameters) (f : Site n ↪ Site L) (u w : Table (Site L)) (d : Bool) :
    part p (splice f u w) d - part p u d =
      ∑ i, delta p f u w i (i + project L (step d)) := by
  have he : ∑ i, credit p f (i + project L (step d)) = ∑ i, credit p f i :=
    Equiv.sum_comp (Equiv.addRight _) (credit p f)
  rw [part,part]
  simp only [delta,sum_sub_distrib,sum_add_distrib,he,add_sub_cancel_right]

theorem part_bound (p : Parameters) (hu : Valid u) (hw : Valid w) (hf : Pane f)
    (d : Bool) :
    part p (splice f u w) d - part p u d ≤
      part p (pull f w) d - part p (pull f u) d + (n+3:ℝ)*(6*size p) := by
  rw [change_part]
  refine (sum_le_sum_of_subset_of_nonpos (subset_univ (univ.map f)) ?_).trans ?_
  · intro i _ hi
    exact outside p hu hw (by simpa using hi)
  rw [sum_map]
  have h := sum_le_sum (s:=univ) (fun i _ => inside p hu hw hf i d)
  rw [sum_add_distrib,sum_sub_distrib,seam_sum] at h
  exact h

theorem splice_bound (p : Parameters) (hu : Valid u) (hw : Valid w) (hf : Pane f) :
    total p.1 p.2.1 p.2.2 L (splice f u w) - total p.1 p.2.1 p.2.2 L u ≤
      total p.1 p.2.1 p.2.2 n (pull f w) - total p.1 p.2.1 p.2.2 n (pull f u) +
        12 * size p * (n+3:ℝ) := by
  have he := sum_le_sum (s:=univ) (fun d _ => part_bound p hu hw hf d)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,part_total,part_total,part_total,
    part_total,Fintype.sum_bool] at he
  linarith

end XY.Square.Pin
