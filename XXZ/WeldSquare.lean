module

public import XXZ.WeldRows

/-!
# Variational criterion for the hard-square constant with the seam fully included
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Blocks

variable {w h : ℕ} {s t : Tape (Bar w)} {f : Trial (Bar w)}

def space (w h : ℕ) : ℝ := Fintype.card (Board w h)

theorem space_pos (w h : ℕ) : 0 < space w h := by unfold space; positivity

theorem sum_rowN (f : Trial (Bar w)) (h : ℕ) :
    ∑ j : Fin (h+2), rowN f j = rho (avg (state f h)) * space w h := by
  unfold space Board
  rw [avg_rho,div_mul_cancel₀ _ (by positivity),Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem sum_movement (f : Trial (Bar w)) (h : ℕ) :
    (∑ j : Fin (h+2), movement f false j) + ∑ j : Fin (h+2), movement f true j =
      kinetic (avg (state f h)) * space w h := by
  unfold space Board
  rw [avg_kinetic,div_mul_cancel₀ _ (by positivity),Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  simp only [Fintype.sum_bool,sum_add_distrib,movement]
  rw [add_comm]

theorem center_bound {c : ℝ} (hc : Csquare ≤ c) (hf : f.Fits h) (hl : f.Legal) :
    (menu w c).center f h ≤ (c * (w+1:ℝ) / 2) * (h+2) := by
  have hn := Csquare_range.1.trans hc
  have a := rows_subset (show h ≤ h+2 by omega) ((menu w c).line f)
    (fun j => c * rowN f j + movement f false j)
    (fun j => add_nonneg (mul_nonneg hn (rowN_nn _ _)) (move_nn _ _ _))
    (fun j _ => horizontal hf hl j c)
  have b := rows_subset (show h-1 ≤ h+2 by omega) (fun k => (menu w c).link f k (k+1))
    (movement f true) (move_nn _ _) (fun j hj => vertical hf hl j (by omega) c)
  have he := add_le_add a b
  rw [sum_add_distrib,← mul_sum,sum_rowN,add_assoc,sum_movement] at he
  refine he.trans ?_
  have hh := independent hf hl
  have hk := hh.upper.trans (mul_le_mul_of_nonneg_right hc hh.defect_nonneg)
  rw [defect] at hk
  have hv : space w h = (w+1:ℝ) * (h+2:ℝ) := by
    unfold space Board Blocks.Tile
    simp [Fintype.card_prod]
  rw [hv]
  nlinarith only [mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (w+1:ℝ)*(h+2:ℝ) by positivity)]

theorem joint_bound {c : ℝ} (hc : Csquare ≤ c) (hf : f.Fits h) (hl : f.Legal) (hh : 2 ≤ h) :
    (menu w c).score f h ≤ c * (w+1:ℝ) / 2 * h := by
  exact Menu.bulk hf (Trial.all_rows hl) hh (fun g _ => g.Legal) hl
    (fun hg hs _ => Trial.join_legal hs hg)
    (fun hg hs _ _ => center_bound hc hs hg)

theorem strict {c : ℝ} (hf : f.Fits h) (hl : f.Legal) (hh : 2 ≤ h)
    (hs : c * (w+1:ℝ) / 2 * h < (menu w c).score f h) : c < Csquare :=
  lt_of_not_ge fun hc => hs.not_ge (joint_bound hc hf hl hh)

end XY.Square.Weld
