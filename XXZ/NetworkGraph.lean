module

public import XXZ.NetworkKernel

/-!
# Exact graph representation of the penalized energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def weight (d : Regime U p) (J : Marks d κ) (ht : 0 < t) (i j : κ) :=
  t/2 * kernel d J ht i j

theorem weight_pos (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (i j : κ) : 0 ≤ weight d J ht i j :=
  mul_nonneg (by positivity) (kernel_pos h hm J ht i j)

theorem graph (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (ht : 0 < t) (V : κ → ℝ) :
    energy d J ht V = ∑ i, ∑ j, weight d J ht i j * (V i - V j)^2 := by
  let P := kernel d J ht
  let l := fun i j => t/2 * V i ^ 2 * P i j
  let r := fun i j => t/2 * V j ^ 2 * P i j
  let m := fun i j => t * V i * (P i j * V j)
  have hl : ∑ i, ∑ j, l i j = ∑ i, t/2 * V i ^ 2 := by
    simp only [l,P,← mul_sum,kernel_row h hm J ht,mul_one]
  have hr : ∑ i, ∑ j, r i j = ∑ i, t/2 * V i ^ 2 := by
    rw [sum_comm]
    simp only [r,P,← mul_sum,kernel_col h hm J ht,mul_one]
  have hj (i : κ) : ∑ j, m i j = t * V i * smooth d J ht V i := by
    rw [← kernel_apply,mul_sum]
  have he (i j : κ) : weight d J ht i j * (V i - V j)^2 =
      l i j + r i j - m i j := by unfold weight l r m P; ring
  simp only [he,sum_sub_distrib,sum_add_distrib,hl,hr,hj]
  rw [energy,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem Bounded.shift (hv : Bounded d J V C) (h : Prepared d) (hm : 0 < magnetization p)
    (x : ℝ) : Bounded d J (fun i => V i - x) C := by
  apply of_energy h hm
  intro t ht
  apply le_trans _ (hv.energy_le ht)
  rw [graph h hm,graph h hm]
  simp only [sub_sub_sub_cancel_right,le_refl]

end XY.Square.Network
