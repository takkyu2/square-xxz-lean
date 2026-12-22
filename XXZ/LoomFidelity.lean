module

public import XXZ.LoomPrecision

/-!
# Pointwise error for one matrix element in the window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

def grid (X Y : High → Rows) :=
  ∑ r, ∑ i, ∑ j, measure (X r) (Y r) i j

theorem sum_error {I : Type} [Fintype I] (X : I → ℝ) (Y : I → ℤ) (a : ℝ)
    (he : ∀ i, |X i - (Y i : ℝ) / 2^138| ≤ a) :
    |(∑ i, X i) - ((∑ i, Y i : ℤ) : ℝ)/2^138| ≤ Fintype.card I * a := by
  rw [Int.cast_sum,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => he i)).trans ?_)
  simp [sum_const,card_univ]

variable (h : ∀ i : Site, p.Suitable i)

theorem grid_error {u v : ℤ} {f : Chart} {x y : Visible} {X Y : High → Rows}
    (hx : ∀ r, Approx (X r)
      (leg (p.bundle h) p.display k f u (atLeft x) (atLeft y) r))
    (hy : ∀ r, Approx (Y r)
      (leg (p.bundle h) p.display k f v (atRight x) (atRight y) r)) :
    |paired (p.bundle h) p.display k f u v x y - (grid X Y : ℝ) / 2^138| ≤ 3/10^19 := by
  rw [paired_inner,grid]
  let δ : ℝ := 6/10^23
  have hb : (Fintype.card High : ℝ) * (Fintype.card V * (Fintype.card V * δ)) ≤ 3/10^19 := by
    norm_num [High,V,δ]
  refine le_trans ?_ hb
  refine sum_error _ _ _ fun r => sum_error _ _ _ fun i => sum_error _ _ _ fun j => ?_
  exact p.sample_error h (hx r) (hy r) i j

end Board

end XY.Square.Weld.Loom
