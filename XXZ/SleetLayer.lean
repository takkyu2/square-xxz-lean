module

public import XXZ.SleetEdge

/-!
# A temporal test with no mesh dependence in the number of signs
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

variable {D : ℕ} {o : I → Mark L N} [NeZero D]

theorem layer_cost (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (hc : 128*t ≤ C) (hy : 0 < y) (he : 3*y * R ≤ 1/8)
    (hd : dt N*β*D ≤ 2*R) (h : Tiling D R o) (z : Mark L N) (k : Fin D) :
    Cost (Frost.law t K β N) (Crown.moment t K 0 β L) (price β L C (3*y*R) + Fintype.card I)
      (fun v => β*volume L*y * spread (shortChange ho R o z k v)) := by
  apply spread_bound (fun v => cycle_nn ht hk (dtpos hb N).le v) (normal ht hk hb N L)
  intro d
  have hp : 0 ≤ dt N*β*D*y := mul_nonneg
    (mul_nonneg (dtpos hb N).le (by positivity)) hy.le
  have hf (m : Mark L N) : |dt N*β*D*y * shortField h z k d m| ≤ 2*(3*y*R) := by
    have hs : |shortField h z k d m| ≤ 1 := by
      unfold shortField Facet.val
      split_ifs <;> norm_num
    rw [abs_mul,abs_of_nonneg hp]
    refine (mul_le_of_le_one_right hp hs).trans ?_
    have hr : 0 ≤ y*R := by positivity
    linear_combination y*hd + 4*hr
  have hu := time_cost ht hk hb hc he ho _ hf
  unfold Cost at hu
  simp only [short_flux] at hu
  exact hu

end XY.Square.Sleet
